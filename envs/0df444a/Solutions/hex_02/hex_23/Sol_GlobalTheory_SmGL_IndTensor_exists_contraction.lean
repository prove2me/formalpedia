-- Prove2me | solution 1 for GlobalTheory.SmGL.IndTensor.exists_contraction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:20:48.040843+00:00
-- url     : https://prove2.me/submissions/585ad84e-5f4f-42dd-942d-88ccfa577385

import Mathlib
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_e2.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmRep
import Definitions.hex_33.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InductionContragredient
import Definitions.hex_a5.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormalisedInductionProductParabolicPiTensor
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SmGL.IndDual
open scoped TensorProduct
open GlobalTheory GlobalTheory.SmGL GlobalTheory.SmGL.IndTensor
variable {α : Type} [Fintype α] {W V : α → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
namespace GlobalTheory.SmGL.IndTensor
theorem _root_.solution [DecidableEq α] (l : ∀ i, Module.Dual ℂ (W i)) (i : α)
    (t : ⨂[ℂ] i, W i) : ∃ u : W i, ∀ μ, prodForm (Function.update l i μ) t = μ u := by
  induction t using PiTensorProduct.induction_on with
  | add x y hx hy =>
    obtain ⟨u, hu⟩ := hx
    obtain ⟨v, hv⟩ := hy
    exact ⟨u + v, fun μ => by rw [map_add, map_add, hu, hv]⟩
  | smul_tprod c v =>
    refine ⟨c • (∏ j ∈ Finset.univ.erase i, l j (v j)) • v i, fun μ => ?_⟩
    rw [map_smul, map_smul, map_smul, prodForm_tprod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      Function.update_self, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_comm (μ _)]
    congr 2
    exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
end GlobalTheory.SmGL.IndTensor
