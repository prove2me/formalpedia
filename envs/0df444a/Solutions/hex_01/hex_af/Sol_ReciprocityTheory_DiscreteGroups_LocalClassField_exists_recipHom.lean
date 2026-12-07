-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.exists_recipHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:29:58.857474+00:00
-- url     : https://prove2.me/submissions/8f01015f-e0aa-44be-aab1-07e23cc61921

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_65.hex_06.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPair
import Definitions.hex_a6.hex_6f.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecUnr
import Definitions.hex_3c.hex_e8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecCyclic
import Definitions.hex_dc.hex_b6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecFunct
import Definitions.hex_02.hex_a8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GabLim
import Definitions.hex_81.hex_ee.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormOpen
import Definitions.hex_68.hex_bc.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecAbC
import Definitions.hex_96.hex_81.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecAbA
import Definitions.hex_07.hex_57.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_PairKEqZeroOfMemNormGrp
import Theorems.hex_0e.hex_7f.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_IsRecip_congr
import Theorems.hex_fc.hex_73.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_IsRecip_unique
import Theorems.hex_a9.hex_5d.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_isRecip
import Theorems.hex_68.hex_47.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_isRecip_of_gal
import Theorems.hex_20.hex_e4.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_IsInv_unique
import Theorems.hex_0d.hex_6d.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_IsPairClass_unique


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
theorem _root_.solution (hK : FiniteDimensional ℚ_[p] K) (hL : IsAbLK p K L) [(subG p K L).Normal] :
    ∃ φ : Kˣ →* GalLK p K L, Surjective φ ∧ ∀ a g, IsRecip p K L a g ↔ φ a = QuotientGroup.mk g := by
  choose γ hγ using fun a => exists_isRecip hL a
  refine ⟨MonoidHom.mk' (fun a => QuotientGroup.mk (γ a)) (fun a b => ?_), ?_, ?_⟩
  · rw [← QuotientGroup.mk_mul]
    exact QuotientGroup.eq.2 (IsRecip.unique hL (hγ _) ((hγ a).mul (hγ b)))
  · intro x
    induction x using QuotientGroup.induction_on with
    | H g =>
      obtain ⟨a, ha⟩ := exists_isRecip_of_gal hK hL g
      exact ⟨a, QuotientGroup.eq.2 (IsRecip.unique hL (hγ a) ha)⟩
  · intro a g
    constructor
    · intro h
      exact QuotientGroup.eq.2 (IsRecip.unique hL (hγ a) h)
    · intro h
      exact (hγ a).congr (QuotientGroup.eq.1 h)
end ReciprocityTheory.DiscreteGroups.LocalClassField
