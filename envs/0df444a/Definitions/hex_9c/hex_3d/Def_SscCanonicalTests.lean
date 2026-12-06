-- Prove2me | Definitions.hex_9c.hex_3d.Def_SscCanonicalTests
-- name    : SscCanonicalTests
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:27:15.187004+00:00
-- url     : https://prove2.me/theorems/9c3d3d22-cc2d-583d-b6a3-2d1e950c3c8c
-- title:
--   Comparison against the canonical representative
-- statement:
--   Relate the accumulated Boolean answer to minimality and the first differing index of a competitor.

import Definitions.hex_48.hex_e3.Def_SscCanonicalTask

namespace Ssc.CanonicalTask

open WordCode WordFunction CoverTests CoverQueryTask

abbrev TestsAgree {n m : ℕ} (sets : Fin m→Finset (Fin n)) :=
  ∀ (W : Finset (Fin n)) (J : Finset (Fin m)) (r : ℕ),
    decide (0<(solutions sets W J r).card)=decide (0<CoverOracle.count sets W J r)

theorem noChoice {n m : ℕ} (sets : Fin m→Finset (Fin n)) :
    decide (0<(solutions sets ∅ ∅ 1).card)=false := by simp [solutions]

theorem cheap {n m : ℕ} (sets : Fin m→Finset (Fin n)) (agree : TestsAgree sets) (S : Finset (Fin m)) {z : ℕ} (hz : z<S.card) :
    yes sets S z=decide (0<CoverOracle.count sets (covered sets S) (CoverOracle.eligible sets (covered sets S)) z) := by
  simpa only [yes,atNumber,if_pos hz] using agree (covered sets S) (CoverOracle.eligible sets (covered sets S)) z

theorem peer {n m : ℕ} (sets : Fin m→Finset (Fin n)) (agree : TestsAgree sets) (S : Finset (Fin m)) (i : Fin m) :
    yes sets S (S.card+i.val)=CoverOracle.prefixTest sets (covered sets S) S i := by
  have large : ¬S.card+i.val<S.card := by omega
  have id : (⟨i.val,i.isLt⟩:Fin m)=i := rfl
  simp only [yes,atNumber,if_neg large,Nat.add_sub_cancel_left,dif_pos i.isLt,id,CoverOracle.prefixTest]
  by_cases ok : i∉S ∧ sets i⊆covered sets S ∧ (CoverOracle.fixedPrefix S i).card≤S.card
  · simp only [if_pos ok,decide_eq_true ok,Bool.true_and]; exact agree _ _ _
  · simp only [if_neg ok,emptyTest,noChoice,decide_eq_false ok,Bool.false_and]

theorem beyond {n m : ℕ} (sets : Fin m→Finset (Fin n)) (S : Finset (Fin m)) {z : ℕ} (hz : m+S.card≤z) :
    yes sets S z=false := by
  simp only [yes,atNumber,if_neg (by omega : ¬z<S.card),dif_neg (by omega : ¬z-S.card<m),emptyTest,noChoice]

theorem memberBool {n m : ℕ} (sets : Fin m→Finset (Fin n)) (agree : TestsAgree sets) (S : Finset (Fin m)) :
    (!(bad sets S (count S sets)))=CoverOracle.member sets S := by
  unfold CoverOracle.member
  apply congrArg Bool.not
  apply Bool.eq_iff_iff.mpr
  simp only [bad,List.any_eq_true,List.mem_range,Bool.or_eq_true,List.mem_finRange,true_and]
  constructor
  · rintro ⟨z,hz,ok⟩
    by_cases low : z<S.card
    · exact Or.inl ⟨z,low,(cheap sets agree S low).symm.trans ok⟩
    by_cases inRange : z-S.card<m
    · let i : Fin m := ⟨z-S.card,inRange⟩
      have split : z=S.card+i.val := by dsimp [i]; omega
      rw [split,peer sets agree S i] at ok
      exact Or.inr ⟨i,ok⟩
    · rw [beyond sets S (by omega)] at ok; contradiction
  · rintro (⟨r,small,positive⟩|⟨i,allowed⟩)
    · exact ⟨r,by unfold count; omega,(cheap sets agree S small).trans positive⟩
    · exact ⟨S.card+i.val,by unfold count; have := i.isLt; omega,(peer sets agree S i).trans allowed⟩

theorem within {n m : ℕ} (sets : Fin m→Finset (Fin n)) (S : Finset (Fin m)) (z : ℕ) :
    (atNumber sets S z).window⊆covered sets S ∧ (atNumber sets S z).quota≤m+1 := by
  have count := card_finset_fin_le S
  by_cases low : z<S.card
  · simp [atNumber,low]; omega
  by_cases good : z-S.card<m
  · simp only [atNumber,if_neg low,dif_pos good]
    split
    · exact ⟨Finset.sdiff_subset,Nat.le_trans (Nat.sub_le ..) (by omega)⟩
    · simp [emptyTest]
  · simp [atNumber,low,good,emptyTest]

end Ssc.CanonicalTask


