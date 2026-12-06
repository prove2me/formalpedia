-- Prove2me | Definitions.hex_58.hex_8f.Def_SscShrinkReplay
-- name    : SscShrinkReplay
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:35.398168+00:00
-- url     : https://prove2.me/theorems/588f0908-4190-5d18-b4cc-0815e4ed203a
-- title:
--   Reconstructing a sparse instance
-- statement:
--   Replay the deterministic steps from the fingerprint and retain the original member.

import Definitions.hex_59.hex_ba.Def_SscShrink

namespace Ssc.Shrink

theorem branchAccepts {m : ℕ} (w : Window m) (i : Fin m) (yes : Bool) (T : Finset (Fin m))
    (apart : Disjoint w.1 w.2) (live : i∈w.2) :
    accepts (branch w i yes) T ↔ accepts w T ∧ decide (i∈T)=yes := by
  have fresh : i∉w.1 := fun h=>Finset.disjoint_left.mp apart h live
  cases yes with
  | false =>
    have upper : w.1∪w.2.erase i=(w.1∪w.2).erase i := by
      ext j
      simp only [Finset.mem_union,Finset.mem_erase]
      by_cases e : j=i <;> simp_all
    simp only [branch,Bool.false_eq_true,if_false,accepts,upper,Finset.subset_erase,decide_eq_false_iff_not]
    tauto
  | true =>
    have upper : insert i w.1∪w.2.erase i=w.1∪w.2 := by
      ext j
      simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_erase]
      by_cases e : j=i <;> simp_all
    simp only [branch,if_true,accepts,upper,Finset.insert_subset_iff,decide_eq_true_eq]
    tauto

theorem branchApart {m : ℕ} (w : Window m) (i : Fin m) (b : Bool) (apart : Disjoint w.1 w.2) :
    Disjoint (branch w i b).1 (branch w i b).2 := by
  apply Finset.disjoint_left.mpr
  intro j hj ja
  change j∈w.2.erase i at ja
  obtain ⟨ne,mem⟩ := Finset.mem_erase.mp ja
  cases b with
  | false => exact Finset.disjoint_left.mp apart hj mem
  | true =>
    rcases Finset.mem_insert.mp hj with eq|h
    · exact ne eq
    · exact Finset.disjoint_left.mp apart h mem

theorem stepFacts {m : ℕ} (G : Family m) (q : ℕ) (X : Finset (Fin m)) (w : Window m) (apart : Disjoint w.1 w.2) :
    Disjoint (step G q X w).1 (step G q X w).2 ∧
    (accepts w X → accepts (step G q X w) X) ∧
    ∀Y,accepts (step G q X w) Y → accepts w Y ∧ step G q Y w=step G q X w := by
  by_cases done_ : w.2.card≤q
  · simp only [step,if_pos done_]; exact ⟨apart,id,fun _ h=>⟨h,True.intro⟩⟩
  obtain ⟨i,inside,_,choose⟩ := branching (G:=G) (Nat.lt_of_not_ge done_)
  rw [choose X]
  refine ⟨branchApart w i _ apart,fun h=>(branchAccepts w i _ X apart inside).2 ⟨h,rfl⟩,?_⟩
  intro Y hy
  obtain ⟨old,same⟩ := (branchAccepts w i _ Y apart inside).1 hy
  exact ⟨old,by rw [choose Y,same]⟩

theorem roundFacts {m : ℕ} (G : Family m) (q : ℕ) (X : Finset (Fin m)) (t : ℕ) :
    let w := atRound G q X t
    Disjoint w.1 w.2 ∧ accepts w X ∧ ∀Y,accepts w Y → atRound G q Y t=w := by
  induction t with
  | zero => simp [atRound,start,accepts]
  | succ t ih =>
    obtain ⟨apart,old,replay⟩ := ih
    obtain ⟨separate,stays,agree⟩ := stepFacts G q X (atRound G q X t) apart
    refine ⟨separate,stays old,?_⟩
    intro Y hy
    obtain ⟨prev,same⟩ := agree Y hy
    change step G q Y (atRound G q Y t)=_
    rw [replay Y prev]; exact same

theorem remaining {m : ℕ} (G : Family m) (q : ℕ) (X : Finset (Fin m)) (t : ℕ) :
    (atRound G q X t).2.card≤max q (m-t) := by
  induction t with
  | zero => simp [atRound,start]
  | succ t ih =>
    let w := atRound G q X t
    change (step G q X w).2.card≤_
    change w.2.card≤max q (m-t) at ih
    by_cases closed : w.2.card≤q
    · rw [step,if_pos closed]; exact closed.trans (le_max_left ..)
    obtain ⟨i,inside,_,eq⟩ := branching (G:=G) (Nat.lt_of_not_ge closed)
    rw [eq X]
    change (w.2.erase i).card≤_
    rw [Finset.card_erase_of_mem inside]; omega

theorem stopped {m : ℕ} (G : Family m) (q : ℕ) (X : Finset (Fin m)) : (atRound G q X m).2.card≤q := by
  simpa using remaining G q X m

theorem splitPool {m : ℕ} (G : Family m) (w : Window m) (i : Fin m) (yes : Bool) (apart : Disjoint w.1 w.2)
    (inside : i∈w.2) : pool G (branch w i yes)=(pool G w).filter (fun T=>decide (i∈T)=yes) := by
  ext T; simp only [pool,Finset.mem_filter,branchAccepts w i yes T apart inside,and_assoc]

end Ssc.Shrink


