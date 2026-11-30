-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.next_min
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:01:28.070371+00:00
-- url     : https://prove2.me/submissions/42432ebc-95d1-40ee-9838-dc4bb7c77cdf

import Definitions.hex_d3.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_Transported
import Definitions.hex_4b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds
import Theorems.hex_1e.hex_7f.Thm_Formalism_MainNotions_ColumnSystems_Pf_cd_cases
import Theorems.hex_cf.hex_2b.Thm_Formalism_MainNotions_ColumnSystems_Pf_ev_mono
import Theorems.hex_58.hex_90.Thm_Formalism_MainNotions_ColumnSystems_Pf_ev_mem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
variable {n' : ℕ}
private lemma cdist_next_pos_and_le_of_strictMono (L : List (Fin n')) (hL : StrictMono L.get) (j i' m : Fin L.length)
    (hi : i'.val = (j.val + 1) % L.length) (hmj : m.val ≠ j.val) :
    0 < cdist (L.get j) (L.get i') ∧ cdist (L.get j) (L.get i') ≤ cdist (L.get j) (L.get m) := by

  have lt_iff : ∀ a b : Fin L.length, (L.get a).val < (L.get b).val ↔ a.val < b.val := fun a b =>
    (Fin.lt_def.symm.trans hL.lt_iff_lt).trans Fin.lt_def
  have hj := j.isLt
  have hm := m.isLt
  have hs := (L.get j).isLt
  have hnx := (L.get i').isLt
  have he := (L.get m).isLt
  rcases Nat.lt_or_ge (j.val + 1) L.length with hk | hk
  · rw [Nat.mod_eq_of_lt hk] at hi
    have a1 : (L.get j).val < (L.get i').val := (lt_iff j i').2 (by omega)
    rcases Nat.lt_or_gt_of_ne hmj with hmj' | hmj'
    · have a2 : (L.get m).val < (L.get j).val := (lt_iff m j).2 hmj'
      rcases cd_cases (L.get j) (L.get i') with ⟨_, e1⟩ | ⟨_, e1⟩ <;>
      rcases cd_cases (L.get j) (L.get m) with ⟨_, e2⟩ | ⟨_, e2⟩ <;> omega
    · have a2 : ¬ (L.get m).val < (L.get i').val := fun h => by have := (lt_iff m i').1 h; omega
      rcases cd_cases (L.get j) (L.get i') with ⟨_, e1⟩ | ⟨_, e1⟩ <;>
      rcases cd_cases (L.get j) (L.get m) with ⟨_, e2⟩ | ⟨_, e2⟩ <;> omega
  · have hk' : j.val + 1 = L.length := by omega
    rw [hk', Nat.mod_self] at hi
    have hmj' : m.val < j.val := by omega
    have a1 : (L.get i').val < (L.get j).val := (lt_iff i' j).2 (by omega)
    have a2 : (L.get m).val < (L.get j).val := (lt_iff m j).2 hmj'
    have a3 : ¬ (L.get m).val < (L.get i').val := fun h => by have := (lt_iff m i').1 h; omega
    rcases cd_cases (L.get j) (L.get i') with ⟨_, e1⟩ | ⟨_, e1⟩ <;>
    rcases cd_cases (L.get j) (L.get m) with ⟨_, e2⟩ | ⟨_, e2⟩ <;> omega
end Formalism.MainNotions.ColumnSystems.Pf
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
variable {n' : ℕ}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (TT : Finset (Fin n')) (j : Fin (numSeg TT)) (e : Fin n') (he : e ∈ TT)
    (hev : Even e.val) (hne : e ≠ segStart TT j) :
    0 < cdist (segStart TT j) (segNext TT j) ∧
      cdist (segStart TT j) (segNext TT j) ≤ cdist (segStart TT j) e := by
  obtain ⟨m, hm⟩ := List.mem_iff_get.1 ((ev_mem TT e).2 ⟨he, hev⟩)
  subst hm
  have hmj : m.val ≠ j.val := fun h => hne (congrArg (evenTops TT).get (Fin.ext h))
  exact cdist_next_pos_and_le_of_strictMono (evenTops TT) (ev_mono TT) j _ m rfl hmj
end Formalism.MainNotions.ColumnSystems.Pf
