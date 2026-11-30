-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.sum_segS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:09:16.243504+00:00
-- url     : https://prove2.me/submissions/0e1cb2e3-083b-41c7-ae83-5d4316d48c6a

import Definitions.hex_d3.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_Transported
import Definitions.hex_4b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds
import Theorems.hex_00.hex_ee.Thm_Formalism_MainNotions_ColumnSystems_Pf_numSeg_eq
import Theorems.hex_73.hex_92.Thm_Formalism_MainNotions_ColumnSystems_Pf_segS_le
import Theorems.hex_f6.hex_9a.Thm_Formalism_MainNotions_ColumnSystems_Pf_oddSet_disj
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
variable {n' : ℕ}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (TT : Finset (Fin n')) (_h2 : 2 ≤ numSeg TT) :
    (∑ j, segS TT j) + numSeg TT ≤ TT.card := by
  have hdisj : Disjoint (Finset.univ.biUnion (oddSet TT)) (TT.filter (fun s => Even s.val)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 hx
    exact (Finset.mem_filter.1 hj).2.1 (Finset.mem_filter.1 hx').2
  calc (∑ j, segS TT j) + numSeg TT
      ≤ (∑ j, (oddSet TT j).card) + (TT.filter (fun s => Even s.val)).card :=
        add_le_add (Finset.sum_le_sum fun j _ => segS_le TT j) (numSeg_eq TT).le
    _ = (Finset.univ.biUnion (oddSet TT)).card + (TT.filter (fun s => Even s.val)).card := by
        rw [Finset.card_biUnion]
        intro j _ j' _ h
        exact oddSet_disj TT j j' h
    _ = (Finset.univ.biUnion (oddSet TT) ∪ TT.filter (fun s => Even s.val)).card :=
        (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ TT.card := by
        apply Finset.card_le_card
        apply Finset.union_subset
        · intro x hx
          obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 hx
          exact (Finset.mem_filter.1 hj).1
        · exact Finset.filter_subset _ _
end Formalism.MainNotions.ColumnSystems.Pf
