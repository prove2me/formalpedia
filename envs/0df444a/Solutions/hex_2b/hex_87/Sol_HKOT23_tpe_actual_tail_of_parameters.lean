-- Prove2me | solution 1 for HKOT23.tpe_actual_tail_of_parameters
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:29:46.589832+00:00
-- url     : https://prove2.me/submissions/27726611-4b35-4157-9e24-cd252f527ce9

import Definitions.hex_83.hex_a7.Def_HKOT23Verified_Def_HKOT23_MeasuredEnsembles
import Definitions.hex_e4.hex_b8.Def_HKOT23Verified_HKOT23HaarReference
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_e4.hex_b6.Thm_HKOT23_tpe_actual_operator_tail
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false

namespace HKOT23

/-- A logarithmic even-moment order suppresses the dimension prefactor. -/
theorem logarithmic_moment_budget (d : ℕ) (hd : 0 < d) (delta : ℝ) (hdelta : 0 < delta)
    (p : ℕ) (hp : Real.log (4*(d:ℝ)/delta) ≤ (p:ℝ)*Real.log 16) :
    4*(d:ℝ) ≤ delta*(16:ℝ)^p := by
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  have h := Real.exp_le_exp.mpr hp
  rw [Real.exp_log (by positivity : 0 < 4*(d:ℝ)/delta),Real.exp_nat_mul,
    Real.exp_log (by norm_num : (0:ℝ) < 16)] at h
  exact (div_le_iff₀ hdelta).mp h |>.trans_eq (mul_comm _ _)

/-- The reference half of the source's high-moment failure budget. -/
theorem reference_even_moment_budget (d : ℕ) (hd : 0 < d)
    (delta : ℝ) (hdelta : 0 < delta) (p : ℕ)
    (hlog : Real.log (4*(d:ℝ)/delta) ≤ (p:ℝ)*Real.log 16)
    (alpha r : ℝ) (halpha : 0 ≤ alpha) (hr : 0 < r) (hsmall : alpha ≤ r^2/16) :
    2*(d:ℝ)*alpha^p ≤ (delta/2)*r^(2*p) := by
  have hgeom := logarithmic_moment_budget d hd delta hdelta p hlog
  have hcoef : 2*(d:ℝ)/(16:ℝ)^p ≤ delta/2 := by
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 16^p)).mpr
    linarith
  calc
    _ ≤ 2*(d:ℝ)*(r^2/16)^p := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ halpha hsmall p) (by positivity)
    _ = (2*(d:ℝ)/(16:ℝ)^p)*r^(2*p) := by rw [div_pow,pow_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (pow_nonneg hr.le _)

end HKOT23

end
set_option autoImplicit false
open MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace HKOT23
end HKOT23
open HKOT23

theorem solution {d : ℕ} (hd : 0 < d)
    (H : IncoherentPurity.Adaptive.HaarBasis d)
    (μ : Measure (Matrix.unitaryGroup (Fin d) ℂ)) [IsProbabilityMeasure μ]
    (u : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1)
    (m N p : ℕ) (hm : d+1 ≤ m) (hN : d+1 ≤ N) (hp : p ≤ N) (hp0 : 0 < p)
    (hsamples : 145920*(N:ℝ) ≤ (m:ℝ))
    (delta r : ℝ) (hdelta : 0 < delta) (hr : 0 < r)
    (hlog : Real.log (4*(d:ℝ)/delta) ≤ (p:ℝ)*Real.log 16)
    (hscale : 145920*(N:ℝ)/(m:ℝ) ≤ r^2/16) (lam : ℝ)
    (hlam : lam ≤ ((delta/2)*r^(2*p))/
      (((d+1+m*d^2:ℕ):ℝ)^(2*p)*(m:ℝ)*Real.sqrt d))
    (hTPE : ∀ s : ℕ, s ≤ 2*p →
      ‖averagedMoment d s μ-averagedMoment d s (HKOT23.haarReferenceLaw H)‖ ≤ lam) :
    (HKOT23.measuredBatchLaw m μ u).real
      {x | r < ‖Matrix.vecMulVec u.ofLp (star u.ofLp)-
        linearEstimate (fun t => (x t).1.val) (fun t => (x t).2)‖} ≤ delta := by
  have hmR : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  have hbase : (0:ℝ) < ((d+1+m*d^2:ℕ):ℝ) := by positivity
  have hc : 0 < ((d+1+m*d^2:ℕ):ℝ)^(2*p)*(m:ℝ)*Real.sqrt d :=
    mul_pos (mul_pos (pow_pos hbase _) hmR) (Real.sqrt_pos.mpr hdR)
  have hdesign := (le_div_iff₀ hc).mp hlam
  have hdesign' : ((d+1+m*d^2:ℕ):ℝ)^(2*p)*(m:ℝ)*(Real.sqrt d*lam) ≤
      (delta/2)*r^(2*p) := by nlinarith [hdesign]
  have href := HKOT23.reference_even_moment_budget d hd delta hdelta p hlog
    (145920*(N:ℝ)/(m:ℝ)) r (by positivity) hr hscale
  apply (HKOT23.tpe_actual_operator_tail hd H μ u hu m N p hm hN hp hp0 hsamples lam hTPE r hr).trans
  apply (div_le_iff₀ (pow_pos hr _)).mpr
  linarith
