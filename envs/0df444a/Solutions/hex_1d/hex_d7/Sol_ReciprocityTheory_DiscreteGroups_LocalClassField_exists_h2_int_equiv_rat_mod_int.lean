-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.exists_h2_int_equiv_rat_mod_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:39:43.678541+00:00
-- url     : https://prove2.me/submissions/63397cc8-b462-4058-ac26-82542157a024

import Mathlib
import Definitions.hex_85.hex_fe.Def_ReciprocityTheory_NeutralLocalFields_Duality
import Definitions.hex_a6.hex_42.Def_ReciprocityTheory_GroupCohomology_ImportsAlt
import Definitions.hex_5f.hex_8a.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_QZDefs
import Definitions.hex_1c.hex_fb.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_MemZmultiplesOfAddOrderOf
import Definitions.hex_c7.hex_ab.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_HSubsingletonOfUniquelyDivisible
import Theorems.hex_85.hex_80.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_h2_int_equiv_characters
import Theorems.hex_e3.hex_64.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_charGrp_eval_bijective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ReciprocityTheory.Coh ReciprocityTheory.Gal Function
noncomputable section
variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
theorem _root_.solution [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (s : G)
    (hs : IsZHat G s) : ∃ e : (trivRep G ℤ).H 2 ≃+ QZ, ∀ δ, Cx.IsConn (trivMap G (Int.castAddHom ℚ)).hom
      (trivMap G (QuotientAddGroup.mk' (Int.castAddHom ℚ).range)).hom δ →
      ∀ x hx, e (δ 1 ((trivRep G QZ).coch.cls 1 x hx)) = x.1 ![s] := by
  obtain ⟨e, he⟩ := exists_h2_int_equiv_characters G
  let ev : charGrp G →+ QZ :=
    { toFun := fun χ => χ.1 (Additive.ofMul s), map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact ⟨e.trans (AddEquiv.ofBijective ev (charGrp_eval_bijective G s hs)),
    fun δ hδ x hx => he δ hδ x hx s⟩
end ReciprocityTheory.DiscreteGroups.LocalClassField
