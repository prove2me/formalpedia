-- Prove2me | Definitions.hex_f5.hex_5c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OscillatoryIntegralBounds
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_OscillatoryIntegralBounds
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T08:06:50.191446+00:00
-- url     : https://prove2.me/theorems/f55cb37e-aacc-468d-89ac-2d986c684cdc
-- title:
--   Oscillatory Integral Bounds
-- statement:
--   Definitions and structural lemmas for Oscillatory Integral Bounds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/OscillatoryIntegralBounds.lean

import Definitions.hex_46.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialChainStatements
import Definitions.hex_26.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEstimateTheorem
import Definitions.hex_e1.hex_38.Def_Formalism_SharpRestriction_CuspSpanNormBounds_HereditaryPositivity
import Definitions.hex_93.hex_38.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialLemmaE
import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_60.hex_b2.Def_Formalism_YangianSpanCharacter_YangianRelationFirst
import Definitions.hex_6e.hex_32.Def_Formalism_FormalDegreeBessel_FinalWR
import Definitions.hex_18.hex_fd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BoxOne
import Definitions.hex_5b.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualVolumePowerIdentity
import Definitions.hex_a7.hex_e2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChebyshevExtremalPolynomials
import Definitions.hex_f3.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FacSuccOfNotMem
import Definitions.hex_cf.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdditiveCharacterPsi
import Definitions.hex_6e.hex_a0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AffineChangeOfVariables
import Definitions.hex_4a.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerBlockPoint
import Definitions.hex_d3.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousInvUpper
import Definitions.hex_a5.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralConvergesAbs
import Definitions.hex_dc.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Markov
import Definitions.hex_50.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OneLevelInequality
import Definitions.hex_4d.hex_e4.Def_Formalism_LatticeTheta_ThetaShiftInversion
import Mathlib
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_79.hex_ca.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalDataRealPlace
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_c7.hex_4e.Def_Formalism_LatticeRigidity_RecursionUnrestrictedFalse
import Definitions.hex_bd.hex_7a.Def_Formalism_HermitianCurvature_StatementTA
import Theorems.hex_e8.hex_8a.Thm_Formalism_BasicNotions_factEmb
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_0a.hex_5e.Thm_Formalism_FrobeniusOrbits_Final_cmType
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_7b.hex_62.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sum
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_59.hex_11.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_mul
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
section PartA3c
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.TopsChoicePartA
namespace Formalism.MainNotions.InterlacingSignCuts
section Cut
variable {k0 : ℕ}
noncomputable def sgnCut (k0 : ℕ) (l : Fin (k0 + 1)) : ℝ := ∏ j : Fin k0, (if j.val < l.val then 1 else -1)
end Cut
end Formalism.MainNotions.InterlacingSignCuts
end PartA3c
section PartA4
open Matrix
open scoped ContDiff
noncomputable section
namespace Formalism.MainNotions.InterlacingSignCuts
open Formalism.QuantumDeterminants Formalism.YangianSpanCharacter.T
variable {m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
def Rep (M : Op m E) (M' : Module.End ℂ (WSm m E)) : Prop :=
  ∀ f : WSm m E, M (f : (Fin m → ℂ) → E) = ((M' f : WSm m E) : (Fin m → ℂ) → E)
section PlaneWaves
open Formalism.QuantumDeterminants.WirtingerDerivatives
variable {m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
end PlaneWaves
end Formalism.MainNotions.InterlacingSignCuts
end
end PartA4
section PartA9
open Formalism.QuantumDeterminants Matrix
open scoped ContDiff
noncomputable section
namespace Formalism.MainNotions.InterlacingSignCuts
variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
end Formalism.MainNotions.InterlacingSignCuts
end
end PartA9
section PartA14
open Polynomial Finset
noncomputable section
namespace Formalism.MainNotions.InterlacingSignCuts
def supN (p : ℝ[X]) : ℝ := sSup ((fun y => |p.eval y|) '' Set.Icc (-1 : ℝ) 1)
def vmC (n k : ℕ) : ℝ := ∏ j ∈ Finset.range k, (((n : ℝ) ^ 2 - (j : ℝ) ^ 2) / (2 * (j : ℝ) + 1))
def VMarkovAt (n k : ℕ) : Prop :=
  ∀ p : ℝ[X], p.natDegree ≤ n → ∀ x ∈ Set.Icc (-1 : ℝ) 1,
    |(derivative^[k] p).eval x| ≤ vmC n k * supN p
end Formalism.MainNotions.InterlacingSignCuts
end
end PartA14
section PartA14v
open Polynomial Finset
noncomputable section
namespace Formalism.MainNotions.InterlacingSignCuts
end Formalism.MainNotions.InterlacingSignCuts
end
end PartA14v
section PartA15
open MeasureTheory Filter Topology
open scoped ComplexConjugate BoundedContinuousFunction NNReal ENNReal
noncomputable section
namespace Formalism.MainNotions.InterlacingSignCuts
namespace Hz
abbrev Tor (d : ℕ) := Fin d → UnitAddCircle
def ch {d : ℕ} (n : Fin d → ℤ) (x : Tor d) : ℂ := ∏ j, fourier (n j) (x j)
theorem ch_cont {d : ℕ} (n : Fin d → ℤ) : Continuous (ch n) := by
  unfold ch
  exact continuous_finset_prod _ fun j _ => (fourier (n j)).continuous.comp (continuous_apply j)
def box (d N : ℕ) : Finset (Fin d → ℤ) := Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(N : ℤ)) N)
def fw {d : ℕ} (N : ℕ) (σ : Fin d → ℤ) : ℝ := ∏ j, (1 - |((σ j : ℤ) : ℝ)| / ((N : ℝ) + 1))
def fej {d : ℕ} (φ : (Fin d → ℤ) → ℂ) (N : ℕ) (x : Tor d) : ℂ :=
  ∑ σ ∈ box d N, ((fw N σ : ℝ) : ℂ) * φ (-σ) * ch σ x
theorem fej_cont {d : ℕ} (φ : (Fin d → ℤ) → ℂ) (N : ℕ) : Continuous (fej φ N) := by
  unfold fej
  exact continuous_finset_sum _ fun σ _ => continuous_const.mul (ch_cont σ)
def fmu {d : ℕ} (φ : (Fin d → ℤ) → ℂ) (N : ℕ) : Measure (Tor d) :=
  volume.withDensity (fun x => ((Real.toNNReal (fej φ N x).re : ℝ≥0) : ℝ≥0∞))
theorem fre_cont {d : ℕ} (φ : (Fin d → ℤ) → ℂ) (N : ℕ) : Continuous (fun x => (fej φ N x).re) := by
  exact Complex.continuous_re.comp (fej_cont φ N)
instance {d : ℕ} (φ : (Fin d → ℤ) → ℂ) (N : ℕ) : IsFiniteMeasure (fmu φ N) := by
  apply isFiniteMeasure_withDensity
  have hi : Integrable (fun x : Tor d => (fej φ N x).re) volume :=
    (fre_cont φ N).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact hi.lintegral_lt_top.ne
end Hz
end Formalism.MainNotions.InterlacingSignCuts
end
end PartA15
section PartA16
open Complex Real MeasureTheory
open scoped SchwartzMap FourierTransform RealInnerProductSpace
noncomputable section
namespace Formalism.MainNotions.InterlacingSignCuts
section Std
variable (d : ℕ)
abbrev stB : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
abbrev stL : Submodule ℤ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℤ (Set.range (stB d))
variable {d}
def zp (n : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) := (WithLp.equiv 2 _).symm (fun j => (n j : ℝ))
lemma zp_apply (n : Fin d → ℤ) (j : Fin d) : (zp n).ofLp j = (n j : ℝ) := rfl
lemma stB_eq (i : Fin d) : stB d i = EuclideanSpace.single i (1 : ℝ) := by
  simp [stB]
lemma stB_apply (i j : Fin d) : (stB d i).ofLp j = if j = i then (1 : ℝ) else 0 := by
  rw [stB_eq]; simp [PiLp.single_apply]
lemma stB_sum (m : Fin d → ℤ) : ∑ i, m i • stB d i = zp m := by
  ext j
  simp only [WithLp.ofLp_sum, zp_apply]
  rw [Finset.sum_apply]
  simp only [PiLp.smul_apply, stB_apply, smul_ite, smul_zero]
  simp [zsmul_eq_mul]
lemma zp_injective : Function.Injective (zp (d := d)) := by
  intro x y h
  funext i
  have := congrArg (fun v : EuclideanSpace ℝ (Fin d) => v.ofLp i) h
  simp only [zp_apply] at this
  exact_mod_cast this
variable (d) in

def latE : (Fin d → ℤ) ≃ stL d :=
  Equiv.ofBijective (fun m => ⟨zp m, by
      rw [← stB_sum]
      exact (Submodule.mem_span_range_iff_exists_fun ℤ).2 ⟨m, rfl⟩⟩)
    ⟨fun m m' h => zp_injective (congrArg Subtype.val h),
     fun v => by
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 v.2
      exact ⟨c, Subtype.ext (by simp only; rw [← stB_sum, hc])⟩⟩
end Std
end Formalism.MainNotions.InterlacingSignCuts
end
end PartA16
section PartA17m
open MeasureTheory Complex Filter
open scoped FourierTransform ContDiff SchwartzMap Real
noncomputable section
namespace Formalism.MainNotions.InterlacingSignCuts.SP
end Formalism.MainNotions.InterlacingSignCuts.SP
end
end PartA17m
section PartA17d
open MeasureTheory Filter Topology Set
open scoped ContDiff
noncomputable section
namespace Formalism.MainNotions.InterlacingSignCuts.SP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
def Hd (g : ℝ → E) (x₀ : ℝ) (k : ℕ) (x : ℝ) : E := ∫ t in (0 : ℝ)..1, t ^ k • g (x₀ + t * (x - x₀))
end Formalism.MainNotions.InterlacingSignCuts.SP
end
end PartA17d
section PartA17a
open MeasureTheory Complex Filter Set
open scoped ContDiff Real
noncomputable section
namespace Formalism.MainNotions.InterlacingSignCuts.SP
def Iph (φ : ℝ → ℝ) (l : ℝ) (f : ℝ → ℂ) : ℂ := ∫ x : ℝ, cexp (I * ((l : ℂ) * (φ x : ℂ))) * f x
end Formalism.MainNotions.InterlacingSignCuts.SP
end
end PartA17a
section PartA17p
open MeasureTheory Complex Filter Set Topology
open scoped ContDiff Real
noncomputable section
namespace Formalism.MainNotions.InterlacingSignCuts.SP
end Formalism.MainNotions.InterlacingSignCuts.SP
end
end PartA17p
section PartA17s
open MeasureTheory Complex Filter Set Topology
open scoped ContDiff Real
noncomputable section
namespace Formalism.MainNotions.InterlacingSignCuts
open SP
end Formalism.MainNotions.InterlacingSignCuts
end
end PartA17s
section PartAOm
open Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.LevR
namespace Formalism.MainNotions.InterlacingSignCuts
def IsPolyG {n : ℕ} (a : Matrix (Fin n) (Fin n) ℂ → ℂ) : Prop :=
  ∃ P : MvPolynomial ((Fin n × Fin n) ⊕ (Fin n × Fin n)) ℂ, ∀ g, evG g P = a g
namespace IsPolyG
variable {n : ℕ}
theorem const (c : ℂ) : IsPolyG (n := n) (fun _ => c) := ⟨MvPolynomial.C c, fun g => by simp [evG]⟩
theorem mul {a b : Matrix (Fin n) (Fin n) ℂ → ℂ} (ha : IsPolyG a) (hb : IsPolyG b) :
    IsPolyG (fun g => a g * b g) := by
  obtain ⟨P, hP⟩ := ha
  obtain ⟨Q, hQ⟩ := hb
  exact ⟨P * Q, fun g => by show evG g (P * Q) = a g * b g; rw [← hP, ← hQ]; simp [evG]⟩
theorem sum {ι : Type*} (s : Finset ι) {a : ι → Matrix (Fin n) (Fin n) ℂ → ℂ} (h : ∀ i, IsPolyG (a i)) :
    IsPolyG (fun g => ∑ i ∈ s, a i g) := by
  choose P hP using h
  exact ⟨∑ i ∈ s, P i, fun g => by simp only [← hP]; simp [evG]⟩
theorem prod {ι : Type*} (s : Finset ι) {a : ι → Matrix (Fin n) (Fin n) ℂ → ℂ} (h : ∀ i, IsPolyG (a i)) :
    IsPolyG (fun g => ∏ i ∈ s, a i g) := by
  choose P hP using h
  exact ⟨∏ i ∈ s, P i, fun g => by simp only [← hP]; simp [evG]⟩
theorem star {a : Matrix (Fin n) (Fin n) ℂ → ℂ} (ha : IsPolyG a) : IsPolyG (fun g => starRingEnd ℂ (a g)) := by
  obtain ⟨P, hP⟩ := ha
  refine ⟨MvPolynomial.rename Sum.swap (MvPolynomial.map (starRingEnd ℂ) P), fun g => ?_⟩
  show evG g _ = starRingEnd ℂ (a g)
  rw [← hP]
  have key : ((MvPolynomial.eval (Sum.elim (fun ij : Fin n × Fin n => g ij.1 ij.2)
        (fun ij => Star.star (g ij.1 ij.2)))).comp
      ((MvPolynomial.rename (Sum.swap : (Fin n × Fin n) ⊕ (Fin n × Fin n) → _)).toRingHom.comp
        (MvPolynomial.map (starRingEnd ℂ)))) =
      (starRingEnd ℂ).comp (MvPolynomial.eval (Sum.elim (fun ij : Fin n × Fin n => g ij.1 ij.2)
        (fun ij => Star.star (g ij.1 ij.2)))) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp
    · rintro (ij | ij) <;> simp
  exact congrArg (fun f : MvPolynomial ((Fin n × Fin n) ⊕ (Fin n × Fin n)) ℂ →+* ℂ => f P) key
theorem det {m : ℕ} {M : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin m) (Fin m) ℂ} (h : ∀ a b, IsPolyG (fun g => M g a b)) :
    IsPolyG (fun g => (M g).det) := by
  simp only [Matrix.det_apply']
  exact sum _ fun σ => mul (const _) (prod _ fun i => h (σ i) i)
end IsPolyG
end Formalism.MainNotions.InterlacingSignCuts
end PartAOm
section PartAImg
open Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.TopsChoicePartA Topology Filter
open scoped ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.MainNotions.InterlacingSignCuts
end Formalism.MainNotions.InterlacingSignCuts
end PartAImg
section PartAGb
open MeasureTheory Matrix
open scoped ContDiff
noncomputable section
namespace Formalism.MainNotions.InterlacingSignCuts.Gm
open Formalism.MainNotions.S.UnitaryLevelOperators Formalism.FourierDecayAlt.G
def GermHyp (C₁ : ℝ) (s : ℕ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (Φ : Msq s → E) (A : ℝ) : Prop :=
  ContDiffOn ℝ ∞ Φ {Z | mdet Z ≠ 0} ∧
    ∀ K : Set ℂ, IsCompact K → (0 : ℂ) ∉ K → ∃ CK : ℝ, ∀ (j : ℕ), (j : ℝ) ≤ C₁ * (s : ℝ) ^ 2 →
      ∀ Z : Msq s, mdet Z ∈ K → ‖iteratedFDeriv ℝ j Φ Z‖ ≤ CK * fNorm Z ^ (-A)
end Formalism.MainNotions.InterlacingSignCuts.Gm
end
end PartAGb
section PartAGw
open MeasureTheory
noncomputable section
namespace Formalism.MainNotions.InterlacingSignCuts.Gm
section Abstract
variable {X Y K Q : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace K] [MeasurableSpace Q]
structure WeilData (M ν : Measure X) (Sm : Measure Y) (act : X → Y → X) (LUs : Set X)
    (μK : Measure K) (μQ : Measure Q) (κ : K → Y) (Ψ : K × Q → X) (kc : X → K) (γ : K → ℝ) : Prop where
  weil : ∀ F : X → ℂ, Integrable F M → ∫ p, F p ∂M = ∫ p, (∫ u', F (act p u') ∂Sm) ∂ν
  conc : ν LUsᶜ = 0
  emb : MeasurableEmbedding κ
  stab : Sm = Measure.map κ μK
  mp : MeasurePreserving Ψ (μK.prod μQ) M
  kc_meas : Measurable kc
  kc_Ψ : ∀ k q, kc (Ψ (k, q)) = k
  trans : ∀ p ∈ LUs, MeasurePreserving (fun k => kc (act p (κ k))) μK μK
  γ_meas : Measurable γ
  γ_int : Integrable γ μK
  γ_one : ∫ k, γ k ∂μK = 1
variable {M ν : Measure X} {Sm : Measure Y} {act : X → Y → X} {LUs : Set X}
  {μK : Measure K} {μQ : Measure Q} [SFinite μK] [SFinite μQ] {κ : K → Y} {Ψ : K × Q → X} {kc : X → K} {γ : K → ℝ}
end Abstract
end Formalism.MainNotions.InterlacingSignCuts.Gm
end
end PartAGw
section PartAGj
open MeasureTheory Matrix
noncomputable section
namespace Formalism.MainNotions.InterlacingSignCuts.Gm
open Formalism.MainNotions.S.UnitaryLevelOperators
end Formalism.MainNotions.InterlacingSignCuts.Gm
end
end PartAGj
section PartAGo1
open MeasureTheory Matrix
open scoped ContDiff
noncomputable section
namespace Formalism.MainNotions.InterlacingSignCuts.Gm
open Formalism.MainNotions.S.UnitaryLevelOperators Formalism.FourierDecayAlt.G Formalism.FourierDecayAlt.P
def toM {s : ℕ} (A : Matrix (Fin s) (Fin s) ℂ) : Msq s := fun i j => A i j
def actG {s : ℕ} (g : Msq s) (p : Msq s × Msq s) (u' : Msq s) : Msq s × Msq s :=
  (mm p.1 (mm g (mm (minv u') (minv g))), mm u' p.2)
def hfun {s : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (c : ℂ) (g : Msq s) (Φ : Msq s → E)
    (p : Msq s × Msq s) : E := (psiLow c p.1 * psiUp c p.2) • Φ (mm (mm p.1 g) p.2)
def LUs (s : ℕ) : Set (Msq s × Msq s) := {p | IsLowerUni (Matrix.of p.1) ∧ IsUpperUni (Matrix.of p.2)}
def iU {s : ℕ} (v : UT s → ℂ) : Msq s := toM (upper v)
def iL {s : ℕ} (v : UT s → ℂ) : Msq s := toM (upper v)ᵀ
def swapE (s : ℕ) : UT s ≃ {p : Fin s × Fin s // p.2 < p.1} where
  toFun p := ⟨(p.1.2, p.1.1), p.2⟩
  invFun p := ⟨(p.1.2, p.1.1), p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
end Formalism.MainNotions.InterlacingSignCuts.Gm
end
end PartAGo1
section PartAGo2
open MeasureTheory Matrix
open scoped ContDiff
noncomputable section
namespace Formalism.MainNotions.InterlacingSignCuts.Gm
open Formalism.MainNotions.S.UnitaryLevelOperators Formalism.FourierDecayAlt.G Formalism.FourierDecayAlt.P
end Formalism.MainNotions.InterlacingSignCuts.Gm
end
end PartAGo2
section PartAGo3
open MeasureTheory Matrix
open scoped ContDiff
noncomputable section
namespace Formalism.MainNotions.InterlacingSignCuts.Gm
open Formalism.MainNotions.S.UnitaryLevelOperators Formalism.FourierDecayAlt.G Formalism.FourierDecayAlt.P
def kapB {n : ℕ} (k : UT n → ℂ) : Msq (n + 1) := toM (blk (upper k) 0 0 1)
def PsiB (n : ℕ) : (UT n → ℂ) × BlockCoord n → Msq (n + 1) × Msq (n + 1) :=
  Prod.map iL iU ∘ quotMap n
def TL {n : ℕ} (a : Msq (n + 1)) : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => a i.castSucc j.castSucc
def kcB {n : ℕ} (p : Msq (n + 1) × Msq (n + 1)) : UT n → ℂ := coordU (wMat n * TL p.1 * wMat n).adjugate
def secB {n : ℕ} (q : BlockCoord n) : Msq (n + 1) × Msq (n + 1) := (toM (lowRow q.1), toM (blk (upper q.2.1) q.2.2 0 1))
def StabMeasBlock : Prop :=
  ∀ (n : ℕ) (β t c : ℂ), β ≠ 0 → t ≠ 0 → c ≠ 0 →
    muStab β (gTC (n + 1) t c) = Measure.map (kapB (n := n)) (muPi β (UT n))
end Formalism.MainNotions.InterlacingSignCuts.Gm
end
end PartAGo3
section PartAGo4
open MeasureTheory Matrix
open scoped ContDiff
noncomputable section
namespace Formalism.MainNotions.InterlacingSignCuts.Gm
open Formalism.MainNotions.S.UnitaryLevelOperators Formalism.FourierDecayAlt.G Formalism.FourierDecayAlt.P
def qL (d : ℕ) (x : (UT d → ℂ) × (UT d → ℂ)) : (UT d → ℂ) × (UT d → ℂ) :=
  (coordU (wMat d * (upper x.1)⁻¹ * wMat d)ᵀ, coordU (upper x.1 * upper x.2))
def PsiL (d : ℕ) : (UT d → ℂ) × (UT d → ℂ) → Msq d × Msq d := Prod.map iL iU ∘ qL d
def kcL {d : ℕ} (p : Msq d × Msq d) : UT d → ℂ := coordU (wMat d * Matrix.of p.1 * wMat d).adjugate
def secL {d : ℕ} (q : UT d → ℂ) : Msq d × Msq d := (toM 1, toM (upper q))
def StabMeasLong : Prop :=
  ∀ (d : ℕ) (β z : ℂ), β ≠ 0 → z ≠ 0 → muStab β (gZW d z) = Measure.map (iU (s := d)) (muPi β (UT d))
end Formalism.MainNotions.InterlacingSignCuts.Gm
end
end PartAGo4
section PartAGo
open MeasureTheory Matrix
open scoped ContDiff
noncomputable section
namespace Formalism.MainNotions.InterlacingSignCuts.Gm
open Formalism.MainNotions.S.UnitaryLevelOperators Formalism.FourierDecayAlt.G Formalism.FourierDecayAlt.P
def OrbCoordC (C₁ C₂ : ℝ) : Prop :=
  ∀ (m : ℕ) (β : ℂ), β ≠ 0 → ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (Φ : Msq (m + 1 + 1) → E) (A : ℝ), C₂ * ((m + 1 + 1 : ℕ) : ℝ) ^ 3 ≤ A → GermHyp C₁ (m + 1 + 1) Φ A →
    ∀ (ν : Msq (m + 1 + 1) → Measure (Msq (m + 1 + 1) × Msq (m + 1 + 1))),
      (∀ g, mdet g ≠ 0 → IsOrbMeasLU β g (ν g)) →
      (∀ t c : ℂ, t ≠ 0 → c ≠ 0 →
        OmG β (ν (gTC (m + 1 + 1) t c)) Φ (gTC (m + 1 + 1) t c) = OmBlock β (m + 1) Φ t c) ∧
      (∀ z : ℂ, z ≠ 0 → OmG β (ν (gZW (m + 1 + 1) z)) Φ (gZW (m + 1 + 1) z) = OmLong β (m + 1) Φ z)
def normAbv : AbsoluteValue ℂ ℝ where
  toFun := norm
  map_mul' := norm_mul
  nonneg' := norm_nonneg
  eq_zero' := fun _ => norm_eq_zero
  add_le' := norm_add_le
end Formalism.MainNotions.InterlacingSignCuts.Gm
end
end PartAGo
section PartAGk
open MeasureTheory Matrix
open scoped ContDiff
noncomputable section
namespace Formalism.MainNotions.InterlacingSignCuts.Gm
open Formalism.MainNotions.S.UnitaryLevelOperators Formalism.FourierDecayAlt.G Formalism.FourierDecayAlt.P Formalism.MainNotions.S
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
def bivariateExponentMonomial (n : ℕ) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ := Matrix.single 0 1 1
end Formalism.MainNotions.InterlacingSignCuts.Gm
end
end PartAGk
section PartAGs1
open Matrix MeasureTheory
noncomputable section
namespace Formalism.MainNotions.InterlacingSignCuts.Gm
open Formalism.FourierDecayAlt.G Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.G5
def SUk {d : ℕ} (k : ℕ) (X : Matrix (Fin d) (Fin d) ℂ) : Prop := ∀ i j : Fin d, (j : ℕ) < i + k → X i j = 0
def phiS {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  ∑ k ∈ Finset.range (d + 1), (((k + 1).factorial : ℂ)⁻¹) • X ^ k
def expU (d : ℕ) (v : UT d → ℂ) : UT d → ℂ := coordU (NormedSpace.exp (strictUpper v))
end Formalism.MainNotions.InterlacingSignCuts.Gm
end
end PartAGs1
section PartAGs2
open MeasureTheory Matrix
noncomputable section
namespace Formalism.MainNotions.InterlacingSignCuts.Gm
open Formalism.MainNotions.S
variable {s : ℕ} {ι : Type} [Fintype ι]
def emb (e : ι → Fin s × Fin s) (v : ι → ℂ) : Matrix (Fin s) (Fin s) ℂ :=
  fun i j => ∑ k, if e k = (i, j) then v k else 0
def phiR (e : ι → Fin s × Fin s) : ι ⊕ ι → Fin s × Fin s × Bool
  | Sum.inl k => ((e k).1, (e k).2, false)
  | Sum.inr k => ((e k).1, (e k).2, true)
theorem phiR_injective {e : ι → Fin s × Fin s} (he : Function.Injective e) : Function.Injective (phiR e) := by
  intro a b h
  rcases a with a | a <;> rcases b with b | b <;> simp only [phiR, Prod.mk.injEq] at h <;>
    first
    | exact congrArg Sum.inl (he (Prod.ext h.1 h.2.1))
    | exact congrArg Sum.inr (he (Prod.ext h.1 h.2.1))
    | exact congrArg Sum.inl (he (Prod.ext h.1 h.2))
    | exact congrArg Sum.inr (he (Prod.ext h.1 h.2))
    | exact absurd h.2.2 (by decide)
    | simp at h
def JLin (e : ι → Fin s × Fin s) :
    EuclideanSpace ℝ (ι ⊕ ι) →ₗ[ℝ] EuclideanSpace ℝ (Fin s × Fin s × Bool) :=
  (EuclideanSpace.basisFun (ι ⊕ ι) ℝ).toBasis.constr ℝ (fun k => EuclideanSpace.single (phiR e k) (1 : ℝ))
theorem JLin_apply (e : ι → Fin s × Fin s) (y : EuclideanSpace ℝ (ι ⊕ ι)) (p : Fin s × Fin s × Bool) :
    JLin e y p = ∑ k, if phiR e k = p then y k else 0 := by
  classical
  rw [JLin, Module.Basis.constr_apply_fintype]
  simp [Pi.single_apply, eq_comm (a := p)]
def JIso {e : ι → Fin s × Fin s} (he : Function.Injective e) :
    EuclideanSpace ℝ (ι ⊕ ι) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin s × Fin s × Bool) :=
  (JLin e).isometryOfOrthonormal (v := (EuclideanSpace.basisFun (ι ⊕ ι) ℝ).toBasis)
    (by rw [OrthonormalBasis.coe_toBasis]; exact (EuclideanSpace.basisFun (ι ⊕ ι) ℝ).orthonormal)
    (by
      have h : (JLin e) ∘ (EuclideanSpace.basisFun (ι ⊕ ι) ℝ).toBasis =
          (EuclideanSpace.basisFun (Fin s × Fin s × Bool) ℝ) ∘ phiR e := by
        funext k
        simp only [Function.comp, JLin]
        rw [Module.Basis.constr_basis]
        simp
      rw [h]
      exact (EuclideanSpace.basisFun (Fin s × Fin s × Bool) ℝ).orthonormal.comp _ (phiR_injective he))
def reals (v : ι → ℂ) : EuclideanSpace ℝ (ι ⊕ ι) :=
  WithLp.toLp 2 (Sum.elim (fun k => (v k).re) (fun k => (v k).im))
theorem reals_surjective : Function.Surjective (reals : (ι → ℂ) → EuclideanSpace ℝ (ι ⊕ ι)) := by
  intro y
  refine ⟨fun k => ⟨y (Sum.inl k), y (Sum.inr k)⟩, ?_⟩
  ext k
  rcases k with k | k <;> simp [reals]
theorem realify_emb (e : ι → Fin s × Fin s) (v : ι → ℂ) :
    (WithLp.equiv 2 _).symm (realifyFun (emb e v)) = JLin e (reals v) := by
  ext p
  obtain ⟨i, j, b⟩ := p
  rw [JLin_apply]
  cases b
  · simp only [Fintype.sum_sum_type, phiR, reals]
    simp [realifyFun, emb, Complex.re_sum, apply_ite Complex.re, Prod.ext_iff, and_assoc]
  · simp only [Fintype.sum_sum_type, phiR, reals]
    simp [realifyFun, emb, Complex.im_sum, apply_ite Complex.im, Prod.ext_iff, and_assoc]
theorem lieE_eq_range {e : ι → Fin s × Fin s} (he : Function.Injective e) {S : Set (Matrix (Fin s) (Fin s) ℂ)}
    (hS : lieOf S = Set.range (emb e)) : lieE S = LinearMap.range (JIso he).toLinearMap := by
  have h : (fun X => (WithLp.equiv 2 _).symm (realifyFun X)) '' lieOf S =
      (LinearMap.range (JIso he).toLinearMap : Set (EuclideanSpace ℝ (Fin s × Fin s × Bool))) := by
    rw [hS]
    ext x
    constructor
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
      exact ⟨reals v, (realify_emb e v).symm⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨v, rfl⟩ := reals_surjective y
      exact ⟨_, ⟨v, rfl⟩, realify_emb e v⟩
  rw [lieE, h, Submodule.span_eq]
def lieIso {e : ι → Fin s × Fin s} (he : Function.Injective e) {S : Set (Matrix (Fin s) (Fin s) ℂ)}
    (hS : lieOf S = Set.range (emb e)) : EuclideanSpace ℝ (ι ⊕ ι) ≃ₗᵢ[ℝ] lieE S :=
  (JIso he).equivRange.trans (LinearIsometryEquiv.ofEq _ _ (lieE_eq_range he hS).symm)
end Formalism.MainNotions.InterlacingSignCuts.Gm
end
end PartAGs2
section PartAGs3
open MeasureTheory Matrix
noncomputable section
namespace Formalism.MainNotions.InterlacingSignCuts.Gm
open Formalism.MainNotions.S Formalism.MainNotions.S.UnitaryLevelOperators Formalism.FourierDecayAlt.G Formalism.FourierDecayAlt.P
section ExpCont
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
end ExpCont
def eL (d : ℕ) : UT d → Fin d × Fin d := Subtype.val
def eB (n : ℕ) : UT n → Fin (n + 1) × Fin (n + 1) := fun p => (p.1.1.castSucc, p.1.2.castSucc)
end Formalism.MainNotions.InterlacingSignCuts.Gm
end
end PartAGs3
section PartAGs
namespace Formalism.MainNotions.InterlacingSignCuts.Gm
open Formalism.FourierDecayAlt.G Formalism.MainNotions.S.UnitaryLevelOperators
end Formalism.MainNotions.InterlacingSignCuts.Gm
end PartAGs
section PartAPk
open Polynomial
namespace Formalism.MainNotions.InterlacingSignCuts
def VMarkovMid : Prop :=
  ∀ n k : ℕ, 2 ≤ k → k + 2 ≤ n → ∀ p : ℝ[X], p.natDegree ≤ n → ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
    |(derivative^[k] p).eval x| ≤ vmC n k * supN p
end Formalism.MainNotions.InterlacingSignCuts
end PartAPk
section PartALev
open Matrix MeasureTheory TensorProduct
open scoped ContDiff
open Formalism.QuantumDeterminants Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.LevR Formalism.MainNotions.S.UnitaryLevelOperators
namespace Formalism.MainNotions.InterlacingSignCuts
def stLevelOpen (C Cv C1 C2 : ℝ) : Prop :=
  ∀ (Lt : Lev) (u u' : Fin (Lt.k0 + 1) → ℝ) (I : Set ℝ) (hr : Lt.r + 0 = Lt.r),
    HypC Lt u u' I → HypC (Lt.down Lt.r 0 hr) u u' I →
    ∀ R : ℂ → Matrix (Fin 2) (Fin 2) (Lt.down Lt.r 0 hr).POp, (Lt.down Lt.r 0 hr).IsRadQQ R →
    ∃ (h : (Fin 1 → ℂ) → Lt.Hom →L[ℂ] Lt.Hom) (SS : Fin Lt.k0 → (Fin 1 → ℂ) → Lt.Hom →L[ℂ] Lt.Hom),
      (∀ (hh : (Lt.down Lt.r 0 hr).Haar) (A : ℝ) (mm : ℕ), hh.Ok → Big C Lt 0 A mm →
        stLevR (ctxR Lt u u' I hr R ((Lt.down Lt.r 0 hr).ImgK hh A mm)) h SS) ∧
      stLev0 (ctx0 Lt u u' I hr R) (gctxOf Lt) (pullZ h) (fun l => pullZ (SS l)) ∧
      stRules (ctx0 Lt u u' I hr R) (pullZ h) (fun l => pullZ (SS l)) ∧
      stProd (ctx0 Lt u u' I hr R) Cv (pullZ h) (fun l => pullZ (SS l)) ∧
      (∀ (hh : (Lt.down Lt.r 0 hr).Haar) (A : ℝ) (mm : ℕ), hh.Ok →
        stFrameR (ctxR Lt u u' I hr R ((Lt.down Lt.r 0 hr).ImgK hh A mm)) (fun N => Big C Lt N A mm) h SS) ∧
      stFrameG (ctxR Lt u u' I hr R (Lt.down Lt.r 0 hr).Img) (ctx0 Lt u u' I hr R) (Lt.liftDown Lt.r 0 hr)
        pullZ h SS ∧
      stRes (ctxR Lt u u' I hr R (Lt.down Lt.r 0 hr).Img) C1 C2 SS
end Formalism.MainNotions.InterlacingSignCuts
end PartALev
section PartAOpen
open Polynomial
namespace Formalism.MainNotions.InterlacingSignCuts
def twoBoundHypotheses (D : Formalism.BasicNotions.D7) (CB Co Cd Cv C1 C2 Cs c C₁ : ℝ) : Prop :=
  RadialRuleConsequences.adm1 D CB ∧ RadialRuleConsequences.adm2 D CB ∧ (RadialRuleConsequences.adm3a D ∧ RadialRuleConsequences.adm3b D) ∧ RadialRuleConsequences.RTTRelation D ∧ RadialRuleConsequences.adm5 D ∧ RadialRuleConsequences.adm6 D CB ∧
    RadialRuleConsequences.adm7 D ∧ RadialRuleConsequences.adm8 D CB Co Cd ∧ RadialRuleConsequences.PlaneWaveIsometry D ∧ RadialRuleConsequences.adm11 D CB Cv C1 C2 ∧ RadialRuleConsequences.adm12 D CB Cs ∧
    RadialRuleConsequences.adm13 D c C₁ ∧ VMarkovMid ∧ RadialRuleConsequences.adm18 D
def valuationHypotheses (D : Formalism.BasicNotions.D7) (CB Co Cd Cv C1 C2 Cs c C₁ Cg₁ Cg₂ : ℝ) : Prop :=
  RadialChainStatements.adm1 D CB ∧ RadialChainStatements.adm2 D CB ∧ (RadialChainStatements.adm3a D ∧ RadialChainStatements.adm3b D) ∧ RadialChainStatements.RTTRelation D ∧ RadialChainStatements.adm5 D ∧ RadialChainStatements.adm6 D CB ∧
    RadialChainStatements.adm7 D ∧ RadialChainStatements.adm8 D CB Co Cd ∧ RadialChainStatements.PlaneWaveIsometry D ∧ RadialChainStatements.adm11 D CB Cv C1 C2 ∧ (RadialChainStatements.adm12 D CB Cs ∧ RadialChainStatements.SliceBoundE D Cs) ∧
    RadialChainStatements.adm13 D c C₁ ∧ VMarkovMid ∧ RadialChainStatements.adm17 D Cg₁ Cg₂ ∧ RadialChainStatements.adm18 D
def germValuationHypotheses (D : Formalism.BasicNotions.D7) (CB Co Cd Cv C1 C2 Cs c C₁ Cg₁ Cg₂ : ℝ) : Prop :=
  BlockEstimateTheorem.adm1 D CB ∧ BlockEstimateTheorem.adm2 D CB ∧ (BlockEstimateTheorem.adm3a D ∧ BlockEstimateTheorem.adm3b D) ∧ BlockEstimateTheorem.RTTRelation D ∧ BlockEstimateTheorem.adm5 D ∧ BlockEstimateTheorem.adm6 D CB ∧
    BlockEstimateTheorem.adm7 D ∧ BlockEstimateTheorem.adm8 D CB Co Cd ∧ BlockEstimateTheorem.PlaneWaveIsometry D ∧ BlockEstimateTheorem.adm11 D CB Cv C1 C2 ∧ BlockEstimateTheorem.adm12 D CB Cs ∧
    BlockEstimateTheorem.adm13 D c C₁ ∧ VMarkovMid ∧ BlockEstimateTheorem.adm17 D Cg₁ Cg₂ ∧ BlockEstimateTheorem.adm18 D
def germModelHypotheses (D : Formalism.BasicNotions.D7) (Gm : HereditaryPositivity.GM) (CB Co Cd Cv C1 C2 Cs c C₁ : ℝ) (Ks : ℕ) (C₀ Cg : ℝ) : Prop :=
  HereditaryPositivity.adm1 D CB ∧ HereditaryPositivity.adm2 D CB ∧ (HereditaryPositivity.adm3a D ∧ HereditaryPositivity.adm3b D) ∧ HereditaryPositivity.RTTRelation D ∧ HereditaryPositivity.adm5 D ∧ HereditaryPositivity.adm6 D CB ∧
    HereditaryPositivity.adm7 D ∧ HereditaryPositivity.adm8 D CB Co Cd ∧ HereditaryPositivity.PlaneWaveIsometry D ∧ HereditaryPositivity.adm11 D CB Cv C1 C2 ∧ HereditaryPositivity.adm12 D CB Cs ∧
    HereditaryPositivity.SliceBoundE D Gm Ks C₀ Cg ∧ HereditaryPositivity.TopLevelPlaneWave D Gm Ks C₀ Cg ∧ HereditaryPositivity.LowerLevelPositivity D Ks C₀ Cg ∧ HereditaryPositivity.adm13 D c C₁ ∧ VMarkovMid ∧ HereditaryPositivity.adm18 D
end Formalism.MainNotions.InterlacingSignCuts
end PartAOpen
section PartALat
open NumberField
open scoped nonZeroDivisors
noncomputable section
namespace Formalism.MainNotions.InterlacingSignCuts
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.FrobeniusOrbits
variable (D : D7)
def plOf (v : D.what₂.Tau) : InfinitePlace D.host.E := InfinitePlace.mk (plEmb D v)
theorem plEmb_mem (v : D.what₂.Tau) : plEmb D v ∈ D.host.cmType :=
  ((factEmb D.R D.host).2 _).2 (D.eTau v).2
theorem plEmb_injective : Function.Injective (plEmb D) := by
  intro v w h
  have h1 := (factEmb D.R D.host).1.1 h
  exact D.eTau.injective (Subtype.ext h1)
theorem plOf_bijective : Function.Bijective (plOf D) := by
  have hcm := D.host.der.cmType.1
  constructor
  · intro v w h
    rcases InfinitePlace.mk_eq_iff.1 h with h | h
    · exact plEmb_injective D h
    · exfalso
      have h1 := (hcm (plEmb D v)).1 (plEmb_mem D v)
      apply h1
      have : (starRingEnd ℂ).comp (plEmb D v) = plEmb D w := h
      rw [this]
      exact plEmb_mem D w
  · intro w
    by_cases hw : w.embedding ∈ D.host.cmType
    · obtain ⟨g, hg⟩ := (factEmb D.R D.host).1.2 w.embedding
      have hgP : g ∈ D.R.Psi := ((factEmb D.R D.host).2 g).1 (hg ▸ hw)
      refine ⟨D.eTau.symm ⟨g, hgP⟩, ?_⟩
      have : plEmb D (D.eTau.symm ⟨g, hgP⟩) = w.embedding := by
        unfold plEmb
        rw [Equiv.apply_symm_apply]
        exact hg
      unfold plOf
      rw [this, InfinitePlace.mk_embedding]
    · have hw' : (starRingEnd ℂ).comp w.embedding ∈ D.host.cmType := by
        by_contra hc
        exact hw ((hcm w.embedding).2 hc)
      obtain ⟨g, hg⟩ := (factEmb D.R D.host).1.2 ((starRingEnd ℂ).comp w.embedding)
      have hgP : g ∈ D.R.Psi := ((factEmb D.R D.host).2 g).1 (hg ▸ hw')
      refine ⟨D.eTau.symm ⟨g, hgP⟩, ?_⟩
      have : plEmb D (D.eTau.symm ⟨g, hgP⟩) = ComplexEmbedding.conjugate w.embedding := by
        unfold plEmb
        rw [Equiv.apply_symm_apply]
        exact hg
      unfold plOf
      rw [this, InfinitePlace.mk_conjugate_eq, InfinitePlace.mk_embedding]
def plInv : InfinitePlace D.host.E → D.what₂.Tau := (Equiv.ofBijective _ (plOf_bijective D)).symm
end Formalism.MainNotions.InterlacingSignCuts
namespace Formalism.MainNotions.InterlacingSignCuts
open Formalism.BasicNotions Formalism.MainNotions.S
end Formalism.MainNotions.InterlacingSignCuts
end
end PartALat
section PartALat2
open NumberField
open scoped nonZeroDivisors
noncomputable section
namespace Formalism.MainNotions.InterlacingSignCuts
open Formalism.BasicNotions Formalism.MainNotions.S
section Theta
variable (D : D7) (C1 C2 N T T' : ℝ) (δ : D.host.E) (x : D.what₂.Tau → LocalDataRealPlace D) (L : LatticeDataWithDual D)
end Theta
end Formalism.MainNotions.InterlacingSignCuts
end
end PartALat2
section PartAAx
open scoped ComplexConjugate ComplexOrder
noncomputable section
namespace Formalism.MainNotions.InterlacingSignCuts
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.FourierDecayAlt.TA
attribute [local instance] Classical.propDecidable
section Points
variable {E : Type} [Field E]
def sw (p : Pt E) : List (E × ℕ) := p.map Prod.swap
theorem sw_ok {i : ℕ} {p : Pt E} (h : IsPt i p) :
    (∀ b ∈ sw p, b.1 ≠ 0 ∧ 1 ≤ b.2) ∧ ((sw p).map Prod.snd).sum = i := by
  refine ⟨fun b hb => ?_, ?_⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
    exact ⟨(h.2 c hc).2, (h.2 c hc).1⟩
  · have : (sw p).map Prod.snd = p.map Prod.fst := by
      simp [sw, List.map_map, Function.comp_def]
    rw [this]; exact h.1
def dflt (i : ℕ) : Point E i :=
  if h : i = 0 then ⟨[], by simp [h]⟩ else ⟨[((1 : E), i)], by
    refine ⟨fun b hb => ?_, by simp⟩
    rw [List.mem_singleton.1 hb]; exact ⟨one_ne_zero, by simp only; omega⟩⟩
def ph (i : ℕ) (p : Pt E) : Point E i := if h : IsPt i p then ⟨sw p, sw_ok h⟩ else dflt i
def unsw {i : ℕ} (q : Point E i) : Pt E := q.1.map Prod.swap
theorem ph_val {i : ℕ} {p : Pt E} (h : IsPt i p) : (ph i p).1 = sw p := by
  simp [ph, h]
theorem unsw_ph {i : ℕ} {p : Pt E} (h : IsPt i p) : unsw (ph i p) = p := by
  simp [unsw, ph, h, sw, List.map_map]
end Points
section Data
variable (D : D7) (L : LatticeDataWithDual D) (Kd : KernelData D) (Lv : ℕ → AddSubgroup D.host.E)
def taData : Formalism.FourierDecayAlt.TA.Data D.host.E where
  r := D.R.rS
  K := fun i p p' => Kd.K i (ph i p') (ph i p)
  Th := fun i s t h h' => Kd.Th (i - s) s t (ph (i - s) h') (ph (i - s) h)
  e := Kd.e
  La := fun i s => (L.La (i - s + 1) s).toAddSubgroup
  Lf := fun i s => if i = D.R.rS + 1 ∧ s = 1 then ⊤ else (L.La' (i - s + 1) s).toAddSubgroup
  Lv := Lv
variable {D L Kd}
end Data
end Formalism.MainNotions.InterlacingSignCuts
end
end PartAAx
section PartASz
open NumberField Finset
open scoped nonZeroDivisors
noncomputable section
namespace Formalism.MainNotions.InterlacingSignCuts
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.FourierDecayAlt.TA
attribute [local instance] Classical.propDecidable
section Sizes
variable (D : D7) (C1 C2 N T T' : ℝ) (δ : D.host.E) (x : D.what₂.Tau → LocalDataRealPlace D) (L : LatticeDataWithDual D) (K : ℕ)
def szX (i : ℕ) (v : D.what₂.Tau) : ℝ := xSz D C1 C2 N (kaV D δ v) T T' (x v) i
def szL (b s : ℕ) (v : D.what₂.Tau) : ℝ := LamSz D C1 C2 N (kaV D δ v) T T' (x v) b s
def szP (b : ℕ) (v : D.what₂.Tau) : ℝ := LamPSz D C1 C2 N (kaV D δ v) T T' (x v) b
def szG (b s' : ℕ) (v : D.what₂.Tau) : ℝ := if s' = 1 then szX D C1 C2 N T T' δ x b v else szL D C1 C2 N T T' δ x b s' v
def thr3 (i s : ℕ) (v : D.what₂.Tau) : ℝ :=
  if i ≤ D.R.rS then szL D C1 C2 N T T' δ x (i - s + 1) (s + 1) v else 2 * szP D C1 C2 N T T' δ x (i - s + 1) v
def prof1 (i : ℕ) (l : D.host.E) : ℝ := ∏ v, minFac (szX D C1 C2 N T T' δ x i v) ‖plEmb D v l‖ K
def prof3 (i s : ℕ) (l : D.host.E) : ℝ := ∏ v, minFac (thr3 D C1 C2 N T T' δ x i s v) ‖plEmb D v l‖ K
def volB (b s' : ℕ) : ℝ := (∏ v, szG D C1 C2 N T T' δ x b s' v) ^ 2 / nrmHalf D (L.aaV b s') ^ 2
def bdB (C4 : ℝ) (i s : ℕ) : ℝ :=
  C4 ^ (D.R.f * s) * ∏ s' ∈ Ico 1 s, (Real.pi ^ D.R.f * volB D C1 C2 N T T' δ x L (i - s + 1) s')
structure SzOK (Lv : ℕ → AddSubgroup D.host.E) : Prop where
  x_pos : ∀ i v, 0 < szX D C1 C2 N T T' δ x i v
  l_pos : ∀ b s v, 0 < szL D C1 C2 N T T' δ x b s v
  p_pos : ∀ b v, 0 < szP D C1 C2 N T T' δ x b v
  aaV_ne : ∀ b s, IsBlockSL2Embedding D b s → L.aaV b s ≠ 0
  aaP_ne : ∀ b s, IsBlockSL2Embedding D b s → L.aaP b s ≠ 0
  lift_mem : ∀ b s, IsBlockSL2Embedding D b s → ∀ l ∈ L.La' b s, l ∈ L.aaP b s
  dual_mem : ∀ i, 1 ≤ i → i ≤ D.R.rS + 1 → ∀ l ∈ Lv i, l ∈ L.aaV i 1
variable {D C1 C2 N T T' δ x L}
end Sizes
end Formalism.MainNotions.InterlacingSignCuts
end
end PartASz
section PartAKol
open scoped ComplexConjugate ComplexOrder InnerProductSpace
noncomputable section
namespace Formalism.MainNotions.InterlacingSignCuts
open Formalism.MainNotions.S
def opKer {α : Type} (K : α → α → ℂ) : Matrix α α (ℂ →L[ℂ] ℂ) :=
  Matrix.of fun x y => K x y • (1 : ℂ →L[ℂ] ℂ)
end Formalism.MainNotions.InterlacingSignCuts
end
end PartAKol
section PartAPsd
open scoped ComplexConjugate ComplexOrder
noncomputable section
namespace Formalism.MainNotions.InterlacingSignCuts
open Formalism.MainNotions.S
attribute [local instance] Classical.propDecidable
end Formalism.MainNotions.InterlacingSignCuts
end
end PartAPsd
section PartARow
open scoped ComplexConjugate ComplexOrder InnerProductSpace ENNReal
noncomputable section
namespace Formalism.MainNotions.InterlacingSignCuts
open Formalism.MainNotions.S
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
end Formalism.MainNotions.InterlacingSignCuts
end
end PartARow
section PartATop
open NumberField Finset Filter Topology
open scoped nonZeroDivisors ComplexConjugate ComplexOrder InnerProductSpace
noncomputable section
namespace Formalism.MainNotions.InterlacingSignCuts
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.FourierDecayAlt.TA
attribute [local instance] Classical.propDecidable
section Points
variable {E : Type} [Field E]
theorem isPt_unsw {i : ℕ} (q : Point E i) : IsPt i (unsw q) := by
  refine ⟨?_, fun b hb => ?_⟩
  · have : (unsw q).map Prod.fst = q.1.map Prod.snd := by
      simp [unsw, List.map_map, Function.comp_def]
    rw [lvl, this]; exact q.2.2
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
    exact ⟨(q.2.1 c hc).2, (q.2.1 c hc).1⟩
theorem ph_unsw {i : ℕ} (q : Point E i) : ph i (unsw q) = q := by
  apply Subtype.ext
  rw [ph_val (isPt_unsw q)]
  simp [sw, unsw, List.map_map]
def ptEquiv (i : ℕ) : {p : Pt E // IsPt i p} ≃ Point E i where
  toFun p := ph i p.1
  invFun q := ⟨unsw q, isPt_unsw q⟩
  left_inv p := Subtype.ext (unsw_ph p.2)
  right_inv q := ph_unsw q
end Points
end Formalism.MainNotions.InterlacingSignCuts
end
end PartATop


