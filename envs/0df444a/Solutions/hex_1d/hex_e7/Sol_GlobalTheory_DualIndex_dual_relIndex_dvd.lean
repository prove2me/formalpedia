-- Prove2me | solution 1 for GlobalTheory.DualIndex.dual_relIndex_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T18:34:09.318034+00:00
-- url     : https://prove2.me/submissions/85886d63-6d54-408a-a111-86c24147d012

import Mathlib
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_5e.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormGramDetEqIndex
import Theorems.hex_95.hex_eb.Thm_GlobalTheory_DualIndex_dual_anti
import Theorems.hex_a7.hex_b6.Thm_GlobalTheory_DualIndex_dual_step

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.DualIndex
variable {F : Type} [Field F] [NumberField F] {V : Type} [AddCommGroup V] [Module F V]
  [Module (𝓞 F) V] [IsScalarTower (𝓞 F) F V] (B : LinearMap.BilinForm F V)
namespace GlobalTheory.DualIndex
theorem _root_.solution (M : Submodule (𝓞 F) V) (s : Finset V) :
    (B.dualSubmodule (M ⊔ Submodule.span (𝓞 F) (s : Set V))).toAddSubgroup.relIndex
      (B.dualSubmodule M).toAddSubgroup ∣
    M.toAddSubgroup.relIndex (M ⊔ Submodule.span (𝓞 F) (s : Set V)).toAddSubgroup := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s _ ih =>
    have e : M ⊔ Submodule.span (𝓞 F) ((insert x s : Finset V) : Set V) =
        (M ⊔ Submodule.span (𝓞 F) (s : Set V)) ⊔ Submodule.span (𝓞 F) {x} := by
      rw [Finset.coe_insert, Submodule.span_insert, sup_assoc, sup_comm (Submodule.span _ {x})]
    rw [e]
    set N := M ⊔ Submodule.span (𝓞 F) (s : Set V) with hN
    have hMN : M ≤ N := le_sup_left
    rw [← AddSubgroup.relIndex_mul_relIndex M.toAddSubgroup N.toAddSubgroup
      (N ⊔ Submodule.span (𝓞 F) {x}).toAddSubgroup hMN (le_sup_left (a := N)),
      ← AddSubgroup.relIndex_mul_relIndex _ (B.dualSubmodule N).toAddSubgroup
      (B.dualSubmodule M).toAddSubgroup (dual_anti B (le_sup_left (a := N))) (dual_anti B hMN),
      mul_comm]
    exact mul_dvd_mul ih (dual_step B N x)
end GlobalTheory.DualIndex
