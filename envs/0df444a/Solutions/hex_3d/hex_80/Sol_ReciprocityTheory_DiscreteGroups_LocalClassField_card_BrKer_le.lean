-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.card_BrKer_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T11:59:15.736478+00:00
-- url     : https://prove2.me/submissions/77a15ab9-0bfd-4e7a-a117-dc3a1f4ac342

import Mathlib
import Definitions.hex_ad.hex_83.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsIntEKMulVbar
import Definitions.hex_29.hex_fb.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GalBasic
import Definitions.hex_c5.hex_fc.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_CyclicBr
import Definitions.hex_9b.hex_76.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_EqZeroOfMemBrKerOfCoprime
import Definitions.hex_ff.hex_81.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_EqZeroOfResEqZeroOfCoprime
import Definitions.hex_51.hex_0a.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_BrBound
import Theorems.hex_45.hex_6f.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_card_BrKer_le_of_prime_pow
import Theorems.hex_89.hex_6a.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_card_le_of_primary
import Theorems.hex_de.hex_8b.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_sylow_field
import Theorems.hex_c1.hex_0c.Thm_P2M_ReciprocityTheory_DiscreteGroups_LocalClassField_finiteDimensional_of_le__e4888ec2b7ee
import Theorems.hex_ea.hex_0e.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_eq_of_resPair_eq_of_coprime
import Theorems.hex_b5.hex_a7.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_degLK_pos
import Theorems.hex_c3.hex_9a.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_degLK_smul_eq_zero
import Theorems.hex_2f.hex_cd.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_resPair_trans
import Theorems.hex_7b.hex_db.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_subG_normal_of_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ReciprocityTheory.Coh Function
variable (p : ℕ) [Fact p.Prime] (K L : IntermediateField ℚ_[p] (PadicAlgCl p))
variable {p K L}
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
theorem _root_.solution (hK : FiniteDimensional ℚ_[p] K) (hL : FiniteDimensional ℚ_[p] L) (h : K ≤ L)
    [(subG p K L).Normal] : Finite (BrKer h) ∧ Nat.card (BrKer h) ≤ degLK p K L := by
  refine card_le_of_primary (degLK p K L) (degLK_pos hL)
    (fun a => Subtype.ext (degLK_smul_eq_zero hL h a.1 a.2)) fun l hl => ?_
  obtain ⟨K', h1, h2, h3, h4⟩ := exists_sylow_field hK hL h l hl
  have hK' := finiteDimensional_of_le' h2 hL
  obtain ⟨hf, hc⟩ := card_BrKer_le_of_prime_pow l hl _ K' L hK' hL h2 (subG_normal_of_le h1 h inferInstance) h3
  let F : {a : BrKer h // ∃ k : ℕ, l ^ k • a = 0} → BrKer h2 := fun a => ⟨(resPair h1).hom.H 2 a.1.1, by
    show (resPair h2).hom.H 2 _ = 0
    rw [← resPair_trans h1 h2]; exact a.1.2⟩
  have hinj : Injective F := fun a b hab => by
    obtain ⟨ka, hka⟩ := a.2
    obtain ⟨kb, hkb⟩ := b.2
    exact Subtype.ext (Subtype.ext (eq_of_resPair_eq_of_coprime hK' h1 l hl h4 a.1.1 b.1.1 ka kb
      (congrArg Subtype.val hka) (congrArg Subtype.val hkb) (congrArg Subtype.val hab)))
  exact ⟨Finite.of_injective F hinj, (Nat.card_le_card_of_injective F hinj).trans hc⟩
end ReciprocityTheory.DiscreteGroups.LocalClassField
