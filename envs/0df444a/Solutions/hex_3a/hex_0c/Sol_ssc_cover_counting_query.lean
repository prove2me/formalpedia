-- Prove2me | solution 1 for ssc_cover_counting_query
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:14.282504+00:00
-- url     : https://prove2.me/submissions/4acd53a7-fa1e-40a1-937b-884f0e63dd35

import Definitions.hex_ed.hex_ef.Def_SscCoverOracle
import Theorems.hex_33.hex_77.Thm_ssc_query_inclusion_exclusion
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
private theorem folded {n : ℕ} (term : Finset (Fin n)→ℤ) (xs : List (Fin n)) (distinct : xs.Nodup)
    (D : Finset (Fin n)) (acc : ℤ) :
    Ssc.CoverOracle.foldTerms term xs D acc=acc+xs.toFinset.powerset.sum (fun Z=>term (D∪Z)) := by
  induction xs generalizing D acc with
  | nil => simp [Ssc.CoverOracle.foldTerms]
  | cons i xs ih =>
    have fresh : i∉xs.toFinset := by simpa using (List.nodup_cons.mp distinct).1
    have nd := (List.nodup_cons.mp distinct).2
    simp only [Ssc.CoverOracle.foldTerms,ih nd,List.toFinset_cons,Finset.sum_powerset_insert fresh,
      Finset.insert_union,Finset.union_insert,add_assoc]

theorem solution {n m : ℕ} (sets : Fin m→Finset (Fin n)) (W : Finset (Fin n)) (J : Finset (Fin m)) (r : ℕ) :
    0 < Ssc.CoverOracle.count sets W J r ↔ ∃ T⊆J, T.card=r ∧ W⊆Ssc.covered sets T := by
  unfold Ssc.CoverOracle.count
  rw [folded _ _ (W.sort_nodup _)]
  simp only [Finset.sort_toFinset,Finset.empty_union,zero_add,ssc_query_inclusion_exclusion,Int.natCast_pos,
    Finset.card_pos,Finset.Nonempty,Finset.mem_filter,Finset.mem_powersetCard]
  constructor
  · rintro ⟨T,⟨subset,card⟩,cover⟩
    exact ⟨T,subset,card,cover⟩
  · rintro ⟨T,subset,card,cover⟩
    exact ⟨T,⟨subset,card⟩,cover⟩
