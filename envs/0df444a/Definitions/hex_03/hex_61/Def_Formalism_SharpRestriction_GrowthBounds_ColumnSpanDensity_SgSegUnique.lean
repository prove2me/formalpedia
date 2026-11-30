-- Prove2me | Definitions.hex_03.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_SgSegUnique
-- name    : Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_SgSegUnique
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T11:08:15.261714+00:00
-- url     : https://prove2.me/theorems/03612a47-09b6-4eca-88d4-54d5b4a5e65d
-- title:
--   Sg Seg Unique
-- statement:
--   Definitions and structural lemmas for Sg Seg Unique, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/SgSegUnique.lean

import Definitions.hex_46.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MeanDefs
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Theorems.hex_e5.hex_ef.Thm_Formalism_MainNotions_G_TopChoiceBounds_bs_mem
import Theorems.hex_7e.hex_88.Thm_Formalism_MainNotions_G_TopChoiceBounds_bs_start_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.TopChoiceBounds
variable {n' : ℕ}
lemma posAdd_cdist_eq_self (x y : Fin n') : posAdd x (cdist x y) = y := by
  have hx := x.isLt
  have hy := y.isLt
  apply Fin.ext
  show (x.val + (y.val + n' - x.val) % n') % n' = y.val
  rw [Nat.add_mod_mod, show x.val + (y.val + n' - x.val) = y.val + n' by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt hy]
theorem sg_pos_spec (TT : Finset (Fin n')) (j : Fin (numSeg TT)) (i : Fin (segS TT j)) :
    segPos TT j i ∈ TT ∧ ¬ Even (segPos TT j i).val ∧
      cdist (segStart TT j) (segPos TT j i) = (segDists TT j).get i ∧
      0 < cdist (segStart TT j) (segPos TT j i) ∧ cdist (segStart TT j) (segPos TT j i) < segG TT j := by
  obtain ⟨s, hs, hsd⟩ := Finset.mem_image.1 ((Finset.mem_sort _).1 (List.get_mem (segDists TT j) i))
  obtain ⟨hsT, hodd, hpos, hlt⟩ := Finset.mem_filter.1 hs
  have hp : segPos TT j i = s := by
    unfold segPos
    rw [← hsd]
    exact posAdd_cdist_eq_self _ _
  rw [hp]
  exact ⟨hsT, hodd, hsd, hpos, hlt⟩
theorem sg_next_mem (TT : Finset (Fin n')) (j : Fin (numSeg TT)) :
    segNext TT j ∈ TT ∧ Even (segNext TT j).val :=
  (bs_mem TT (segNext TT j)).1 (List.get_mem _ _)
def sgTop (TT : Finset (Fin n')) (j : Fin (numSeg TT)) : Option (Fin (segS TT j)) → TT
  | none => ⟨segNext TT j, (sg_next_mem TT j).1⟩
  | some i => ⟨segPos TT j i, (sg_pos_spec TT j i).1⟩
def sgAll (TT : Finset (Fin n')) : (Σ j : Fin (numSeg TT), Option (Fin (segS TT j))) → TT
  | ⟨j, none⟩ => ⟨segStart TT j, (bs_start_mem TT j).1⟩
  | ⟨j, some i⟩ => ⟨segPos TT j i, (sg_pos_spec TT j i).1⟩
end Formalism.MainNotions.flipOneThree.Pf
end


