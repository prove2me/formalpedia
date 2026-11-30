-- Prove2me | Definitions.hex_c5.hex_fc.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_CyclicBr
-- name    : ReciprocityTheory_ClassFieldTheory_LocalClassField_CyclicBr
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T15:07:02.967769+00:00
-- url     : https://prove2.me/theorems/c5fc5789-8c57-4ae2-8738-b7b74435d50d
-- title:
--   Cyclic Br
-- statement:
--   Definitions and structural lemmas for Cyclic Br, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/CyclicBr.lean

import Mathlib
import Definitions.hex_ad.hex_83.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsIntEKMulVbar
import Definitions.hex_29.hex_fb.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GalBasic
import Definitions.hex_16.hex_27.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_Herbrand
import Definitions.hex_fe.hex_05.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnitsHerbrand
import Definitions.hex_1e.hex_90.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsG
import Definitions.hex_37.hex_5e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RestrictedMultiplicativeH1Subsingleton
import Definitions.hex_a9.hex_b3.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_FinCoh
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ReciprocityTheory.Coh Function
variable (p : ℕ) [Fact p.Prime] (K L : IntermediateField ℚ_[p] (PadicAlgCl p))
variable {p K L}
@[reducible] def commGroupOfZpowers {G : Type*} [inst : Group G] (g₀ : G) (hg : ∀ g, g ∈ Subgroup.zpowers g₀) :
    CommGroup G :=
  { inst with
    mul_comm := fun a b => by
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hg a)
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hg b)
      rw [← zpow_add, ← zpow_add, add_comm] }
end ReciprocityTheory.DiscreteGroups.LocalClassField


