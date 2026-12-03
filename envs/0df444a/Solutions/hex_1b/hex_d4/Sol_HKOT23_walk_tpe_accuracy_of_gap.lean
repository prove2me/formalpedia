-- Prove2me | solution 1 for HKOT23.walk_tpe_accuracy_of_gap
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:07:16.259698+00:00
-- url     : https://prove2.me/submissions/259363ad-ea05-4ef0-a2f0-eb1f5eb1f70a

import Definitions.hex_40.hex_fc.Def_HKOT23Verified_HKOT23HaarMomentProjection
import Definitions.hex_29.hex_07.Def_HKOT23Verified_HKOT23MomentConvolution
import Definitions.hex_32.hex_ea.Def_HKOT23Verified_HKOT23MomentRepresentationAlgebra
import Definitions.hex_73.hex_7f.Def_HKOT23Verified_HKOT23TPEContraction
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_20.hex_ac.Thm_HKOT23_BHH_haar_representation_right_fixed
import Theorems.hex_d3.hex_01.Thm_HKOT23_averagedMoment_mconv
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
open MeasureTheory

namespace HKOT23

noncomputable local instance convolutionUnitarySecondCountable (d : ℕ) :
    SecondCountableTopology (Matrix.unitaryGroup (Fin d) ℂ) := by
  letI : SecondCountableTopology (Matrix (Fin d) (Fin d) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℂ))
  exact Topology.IsInducing.subtypeVal.secondCountableTopology

noncomputable local instance convolutionMomentComplete (d k : ℕ) :
    CompleteSpace (EuclideanSpace ℂ (MomentIndex d k) →L[ℂ]
      EuclideanSpace ℂ (MomentIndex d k)) := by
  letI : CompleteSpace (EuclideanSpace ℂ (MomentIndex d k)) :=
    inferInstanceAs (CompleteSpace (PiLp 2 (fun _ : MomentIndex d k => ℂ)))
  exact ContinuousLinearMap.instCompleteSpace (σ := RingHom.id ℂ)





theorem momentWalkLaw_probability {d : ℕ}
    (μ : Measure (Matrix.unitaryGroup (Fin d) ℂ)) [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (momentWalkLaw μ n) := by
  induction n with
  | zero => exact inferInstanceAs (IsProbabilityMeasure (Measure.dirac (1 : Matrix.unitaryGroup (Fin d) ℂ)))
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (IsProbabilityMeasure (μ.mconv (momentWalkLaw μ n)))

theorem averagedMoment_walk (d k : ℕ)
    (μ : Measure (Matrix.unitaryGroup (Fin d) ℂ)) [IsProbabilityMeasure μ] (n : ℕ) :
    averagedMoment d k (momentWalkLaw μ n)=(averagedMoment d k μ)^n := by
  induction n with
  | zero =>
    change (∫ U, unitaryMomentMap d k U ∂Measure.dirac 1)=_
    rw [integral_dirac,unitaryMomentMap_one,pow_zero]
  | succ n ih =>
    letI := momentWalkLaw_probability μ n
    rw [momentWalkLaw,averagedMoment_mconv,ih,pow_succ']



end HKOT23

end
section
set_option autoImplicit false

namespace HKOT23.BHH

/-- Haar projection is fixed by each positive power of a moment operator.
This is the algebra behind BHH16 Eq. (3). -/
theorem power_fixes_projection {R : Type*} [Ring R] (T P : R)
    (hTP : T*P=P) (n : ℕ) : T^(n+1)*P=P := by
  induction n with
  | zero => simpa only [zero_add,pow_one] using hTP
  | succ n ih => rw [pow_succ',mul_assoc,ih,hTP]

theorem moment_power_difference {R : Type*} [Ring R] (T P : R)
    (hTP : T*P=P) (hPT : P*T=P) (hPP : P*P=P) (n : ℕ) :
    (T-P)^(n+1)=T^(n+1)-P := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,ih,mul_sub,sub_mul,sub_mul,hPT,hPP,power_fixes_projection T P hTP]
    rw [pow_succ]
    noncomm_ring

/-- Amplification inequality for the TPE error. Equality additionally requires
normality of the initial moment operator; the bound suffices in BHH16's use. -/
theorem moment_power_norm_bound {R : Type*} [NormedRing R] (T P : R)
    (hTP : T*P=P) (hPT : P*T=P) (hPP : P*P=P) (n : ℕ) :
    ‖T^(n+1)-P‖ ≤ ‖T-P‖^(n+1) := by
  rw [← moment_power_difference T P hTP hPT hPP]
  exact norm_pow_le' _ (Nat.succ_pos n)

theorem moment_power_exponential_bound {R : Type*} [NormedRing R] (T P : R)
    (hTP : T*P=P) (hPT : P*T=P) (hPP : P*P=P)
    (gap : ℝ) (hgap : ‖T-P‖ ≤ 1-gap) (n : ℕ) :
    ‖T^(n+1)-P‖ ≤ Real.exp (-((n+1:ℕ):ℝ)*gap) := by
  have he : 1-gap ≤ Real.exp (-gap) := by
    have hh := Real.add_one_le_exp (-gap)
    linarith
  calc
    _ ≤ ‖T-P‖^(n+1) := moment_power_norm_bound T P hTP hPT hPP n
    _ ≤ (Real.exp (-gap))^(n+1) :=
      pow_le_pow_left₀ (norm_nonneg _) (hgap.trans he) _
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

/-- Logarithmically many repetitions suffice once the initial TPE gap is
known, as used in BHH16 Eq. (3) and HKOT23's final construction step. -/
theorem moment_power_accuracy {R : Type*} [NormedRing R] (T P : R)
    (hTP : T*P=P) (hPT : P*T=P) (hPP : P*P=P)
    (gap eps : ℝ) (hgap : ‖T-P‖ ≤ 1-gap) (heps : 0 < eps) (n : ℕ)
    (hrounds : Real.log (1/eps) ≤ ((n+1:ℕ):ℝ)*gap) : ‖T^(n+1)-P‖ ≤ eps := by
  apply (moment_power_exponential_bound T P hTP hPT hPP gap hgap n).trans
  rw [← Real.exp_log heps]
  apply Real.exp_le_exp.mpr
  rw [one_div,Real.log_inv] at hrounds
  linarith

end HKOT23.BHH

end
section
set_option autoImplicit false

namespace HKOT23















theorem unitaryMomentMap_integrable (d k : ℕ)
    (μ : MeasureTheory.Measure (Matrix.unitaryGroup (Fin d) ℂ))
    [MeasureTheory.IsFiniteMeasure μ] : MeasureTheory.Integrable (unitaryMomentMap d k) μ :=
  (unitaryMomentMap_continuous d k).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)



end HKOT23

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
open MeasureTheory
namespace HKOT23
end HKOT23
open HKOT23
attribute [local instance] HKOT23.convolutionUnitarySecondCountable
attribute [local instance] HKOT23.convolutionMomentComplete

theorem solution (d k : ℕ)
    (μ H : Measure (Matrix.unitaryGroup (Fin d) ℂ))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure H]
    [Measure.IsMulLeftInvariant H] [Measure.IsMulRightInvariant H]
    (gap eps : ℝ) (hgap : ‖averagedMoment d k μ-averagedMoment d k H‖ ≤ 1-gap)
    (heps : 0 < eps) (n : ℕ)
    (hn : Real.log (1/eps) ≤ ((n+1:ℕ):ℝ)*gap) :
    ‖averagedMoment d k (HKOT23.momentWalkLaw μ (n+1))-averagedMoment d k H‖ ≤ eps := by
  let T := HKOT23.BHH.unitaryMomentHom d k
  have hi : Integrable T H := HKOT23.unitaryMomentMap_integrable d k H
  have hfix (U : Matrix.unitaryGroup (Fin d) ℂ) :
      unitaryMomentMap d k U*averagedMoment d k H=averagedMoment d k H :=
    HKOT23.BHH.haar_representation_left_fixed H T hi U
  have hright (U : Matrix.unitaryGroup (Fin d) ℂ) :
      averagedMoment d k H*unitaryMomentMap d k U=averagedMoment d k H :=
    HKOT23.BHH.haar_representation_right_fixed H T hi U
  have hTP : averagedMoment d k μ*averagedMoment d k H=averagedMoment d k H := by
    unfold averagedMoment
    rw [← integral_mul_const_of_integrable (HKOT23.unitaryMomentMap_integrable d k μ)]
    change (∫ U, unitaryMomentMap d k U*averagedMoment d k H ∂μ)=averagedMoment d k H
    simp_rw [hfix]
    simp
  have hPT : averagedMoment d k H*averagedMoment d k μ=averagedMoment d k H := by
    unfold averagedMoment
    rw [← integral_const_mul_of_integrable (HKOT23.unitaryMomentMap_integrable d k μ)]
    change (∫ U, averagedMoment d k H*unitaryMomentMap d k U ∂μ)=averagedMoment d k H
    simp_rw [hright]
    simp
  have hPP : averagedMoment d k H*averagedMoment d k H=averagedMoment d k H :=
    HKOT23.BHH.haar_representation_idempotent H T hi
  rw [HKOT23.averagedMoment_walk]
  exact HKOT23.BHH.moment_power_accuracy _ _ hTP hPT hPP gap eps hgap heps n hn
