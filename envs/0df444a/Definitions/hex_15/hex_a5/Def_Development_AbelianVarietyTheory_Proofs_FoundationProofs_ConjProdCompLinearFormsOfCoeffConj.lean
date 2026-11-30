-- Prove2me | Definitions.hex_15.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConjProdCompLinearFormsOfCoeffConj
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConjProdCompLinearFormsOfCoeffConj
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T15:16:27.711348+00:00
-- url     : https://prove2.me/theorems/15a5075f-1de0-412b-9e90-bab2fa9fa5b9
-- title:
--   Conj Prod Comp Linear Forms Of Coeff Conj
-- statement:
--   Definitions and structural lemmas for Conj Prod Comp Linear Forms Of Coeff Conj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ConjProdCompLinearFormsOfCoeffConj.lean

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_18.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_PderivIterEqPderivListOfDifferentiableOn
import Definitions.hex_b2.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsTraceCompatibleTorusEmbeddingStandardTorus
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_9a.hex_a2.Thm_GlobalTheory_ThetaConj_CjF_add
import Theorems.hex_18.hex_3c.Thm_GlobalTheory_ThetaConj_CjF_mul
import Theorems.hex_89.hex_d2.Thm_GlobalTheory_ThetaConj_Comm_mul
import Theorems.hex_62.hex_bf.Thm_GlobalTheory_ThetaConj_cj_add
import Theorems.hex_20.hex_b2.Thm_GlobalTheory_ThetaConj_cj_mem
import Theorems.hex_e7.hex_93.Thm_GlobalTheory_ThetaConj_cj_mul
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_3e.hex_e3.Thm_GlobalTheory_polyDerivLinear_apply
import Theorems.hex_95.hex_87.Thm_GlobalTheory_polyDeriv_C
import Theorems.hex_c7.hex_2e.Thm_GlobalTheory_polyDeriv_monomial
import Theorems.hex_6e.hex_33.Thm_GlobalTheory_polyDeriv_one
import Theorems.hex_5a.hex_23.Thm_GlobalTheory_polyDeriv_zero
import Theorems.hex_ab.hex_26.Thm_GlobalTheory_polyDeriv_zero_fun
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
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
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.polyDerivLinear_apply
attribute [local simp] GlobalTheory.polyDeriv_C
attribute [local simp] GlobalTheory.polyDeriv_monomial
attribute [local simp] GlobalTheory.polyDeriv_one
attribute [local simp] GlobalTheory.polyDeriv_zero
attribute [local simp] GlobalTheory.polyDeriv_zero_fun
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
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.ThetaConj
open scoped BigOperators
noncomputable section
namespace GlobalTheory.ThetaConj.ProdLin
def CjN (M : IntermediateField ℚ ℂ) (ρ : M →ₐ[ℚ] ℂ) (x y : ℂ) : Prop := x ∈ M ∧ y = cj M ρ x
theorem CjN.add {M : IntermediateField ℚ ℂ} {ρ : M →ₐ[ℚ] ℂ} {x y x' y' : ℂ} (h : CjN M ρ x x')
    (h' : CjN M ρ y y') : CjN M ρ (x + y) (x' + y') :=
  ⟨add_mem h.1 h'.1, by rw [cj_add ρ h.1 h'.1, h.2, h'.2]⟩
theorem CjN.mul {M : IntermediateField ℚ ℂ} {ρ : M →ₐ[ℚ] ℂ} {x y x' y' : ℂ} (h : CjN M ρ x x')
    (h' : CjN M ρ y y') : CjN M ρ (x * y) (x' * y') :=
  ⟨mul_mem h.1 h'.1, by rw [cj_mul ρ h.1 h'.1, h.2, h'.2]⟩
theorem CjN.rat (M : IntermediateField ℚ ℂ) (ρ : M →ₐ[ℚ] ℂ) (q : ℚ) : CjN M ρ (q : ℂ) (q : ℂ) := by
  have h : (q : ℂ) ∈ M := SubfieldClass.ratCast_mem M q
  refine ⟨h, ?_⟩
  rw [cj_mem ρ h]
  have : (⟨(q : ℂ), h⟩ : M) = (q : M) := by apply Subtype.ext; simp
  rw [this, map_ratCast]
inductive Rel {E I : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (v : I → E)
    (M : IntermediateField ℚ ℂ) (ρ : M →ₐ[ℚ] ℂ) : (E → ℂ) → (E → ℂ) → Prop
  | const (c c' : ℂ) : CjN M ρ c c' → Rel v M ρ (fun _ => c) (fun _ => c')
  | base (g g' : ℂ → ℂ) (L L' : E →L[ℂ] ℂ) : Differentiable ℂ g → Differentiable ℂ g' →
      (∀ n, CjN M ρ (iteratedDeriv n g 0) (iteratedDeriv n g' 0)) →
      (∀ k, CjN M ρ (L (v k)) (L' (v k))) → Rel v M ρ (fun z => g (L z)) (fun z => g' (L' z))
  | add (F F' G G' : E → ℂ) : Rel v M ρ F F' → Rel v M ρ G G' →
      Rel v M ρ (fun z => F z + G z) (fun z => F' z + G' z)
  | mul (F F' G G' : E → ℂ) : Rel v M ρ F F' → Rel v M ρ G G' →
      Rel v M ρ (fun z => F z * G z) (fun z => F' z * G' z)
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {v : I → E}
  {M : IntermediateField ℚ ℂ} {ρ : M →ₐ[ℚ] ℂ}
theorem Rel.contDiff {F F' : E → ℂ} (h : Rel v M ρ F F') :
    ContDiff ℂ ⊤ F ∧ ContDiff ℂ ⊤ F' := by
  induction h with
  | const c c' _ => exact ⟨contDiff_const, contDiff_const⟩
  | base g g' L L' hg hg' _ _ => exact ⟨hg.contDiff.comp L.contDiff, hg'.contDiff.comp L'.contDiff⟩
  | add F F' G G' _ _ h1 h2 => exact ⟨h1.1.add h2.1, h1.2.add h2.2⟩
  | mul F F' G G' _ _ h1 h2 => exact ⟨h1.1.mul h2.1, h1.2.mul h2.2⟩
theorem Rel.diff {F F' : E → ℂ} (h : Rel v M ρ F F') :
    Differentiable ℂ F ∧ Differentiable ℂ F' :=
  ⟨h.contDiff.1.differentiable (by simp), h.contDiff.2.differentiable (by simp)⟩
theorem fderiv_base {g : ℂ → ℂ} (hg : Differentiable ℂ g) (L : E →L[ℂ] ℂ) (w : E) :
    (fun z => fderiv ℂ (fun z => g (L z)) z w) = fun z => L w * deriv g (L z) := by
  funext z
  have := ((hg (L z)).hasDerivAt.comp_hasFDerivAt z L.hasFDerivAt).fderiv
  change fderiv ℂ (g ∘ L) z w = _
  rw [this]; simp [mul_comm]
theorem fderiv_add' {F G : E → ℂ} (hF : Differentiable ℂ F) (hG : Differentiable ℂ G) (w : E) :
    (fun z => fderiv ℂ (fun z => F z + G z) z w) = fun z => fderiv ℂ F z w + fderiv ℂ G z w := by
  funext z
  rw [fderiv_fun_add (hF z) (hG z)]; simp
theorem fderiv_mul' {F G : E → ℂ} (hF : Differentiable ℂ F) (hG : Differentiable ℂ G) (w : E) :
    (fun z => fderiv ℂ (fun z => F z * G z) z w) =
      fun z => F z * fderiv ℂ G z w + G z * fderiv ℂ F z w := by
  funext z
  rw [fderiv_fun_mul (hF z) (hG z)]; simp
theorem Rel.fderiv {F F' : E → ℂ} (h : Rel v M ρ F F') (k : I) :
    Rel v M ρ (fun z => fderiv ℂ F z (v k)) (fun z => fderiv ℂ F' z (v k)) := by
  induction h with
  | const c c' h =>
    have := Rel.const (v := v) _ _ (CjN.rat M ρ 0)
    simpa using this
  | base g g' L L' hg hg' h hL =>
    rw [fderiv_base hg, fderiv_base hg']
    refine Rel.mul _ _ _ _ (Rel.const _ _ (hL k))
      (Rel.base (deriv g) (deriv g') L L' hg.deriv hg'.deriv (fun n => ?_) hL)
    rw [← iteratedDeriv_succ', ← iteratedDeriv_succ']
    exact h (n + 1)
  | add F F' G G' hF hG h1 h2 =>
    rw [fderiv_add' hF.diff.1 hG.diff.1, fderiv_add' hF.diff.2 hG.diff.2]
    exact Rel.add _ _ _ _ h1 h2
  | mul F F' G G' hF hG h1 h2 =>
    rw [fderiv_mul' hF.diff.1 hG.diff.1, fderiv_mul' hF.diff.2 hG.diff.2]
    exact Rel.add _ _ _ _ (Rel.mul _ _ _ _ hF h2) (Rel.mul _ _ _ _ hG h1)
def linF (D : D7) {N N' : ℕ} (l : VC D N N') : VC D N N' →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => ∑ τ, ∑ a, ∑ c, z τ a c * l τ a c
      map_add' := fun x y => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x => by simp [Finset.mul_sum, mul_assoc] }
end GlobalTheory.ThetaConj.ProdLin


