-- Prove2me | Definitions.hex_84.hex_00.Def_SscShrinkBudget
-- name    : SscShrinkBudget
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:49.802794+00:00
-- url     : https://prove2.me/theorems/840095f0-5777-51c5-8515-cf016345ef86
-- title:
--   Cardinality bounds for fingerprints
-- statement:
--   Bound the fingerprint length and output size using the surviving candidates.

import Definitions.hex_58.hex_8f.Def_SscShrinkReplay

namespace Ssc.Shrink

theorem witness {m ell : ℕ} (F : Family m) (down : Downward F) (X : Finset (Fin m)) (member : X∈F)
    (w : Window m) (window : accepts w X) (smallF : w.1.card≤ell) : w.1∈pool (small F ell) w :=
  Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨down X member w.1 window.1,smallF⟩,
    Finset.Subset.refl _,Finset.subset_union_left⟩

theorem strictSize {m ell d : ℕ} (B : Family m) (f : Finset (Fin m))
    (member : f∈B) (smallF : f.card≤ell) (budget : B.card*d^f.card<d^ell) : f.card<ell := by
  by_contra! h
  have eq := smallF.antisymm h
  rw [eq] at budget
  exact (not_lt_of_ge (Nat.le_mul_of_pos_left _ (Finset.card_pos.mpr ⟨_,member⟩))) budget

theorem budget {m ell d : ℕ} (F : Family m) (down : Downward F) (X : Finset (Fin m)) (member : X∈F)
    (few : (small F ell).card<d^ell) (t : ℕ) :
    let G := small F ell
    let w := atRound G (min m (ell*d)) X t
    w.1.card≤ell ∧ (pool G w).card*d^w.1.card<d^ell := by
  let G := small F ell
  let q := min m (ell*d)
  change (atRound G q X t).1.card≤ell ∧ _ 
  induction t with
  | zero =>
    have full : pool G (start m)=G := by
      ext T
      rw [pool,Finset.mem_filter]
      simp [accepts,start]
    change (start m).1.card≤ell ∧ (pool G (start m)).card*d^(start m).1.card<d^ell
    rw [full]
    simpa [start,G] using few
  | succ t ih =>
    let w := atRound G q X t
    change (step G q X w).1.card≤ell ∧ (pool G (step G q X w)).card*d^(step G q X w).1.card<d^ell
    change w.1.card≤ell ∧ (pool G w).card*d^w.1.card<d^ell at ih
    by_cases closed : w.2.card≤q
    · simpa only [step,if_pos closed] using ih
    obtain ⟨apart,window,_⟩ := roundFacts G q X t
    have mem := witness F down X member w window ih.1
    have strictly := strictSize (pool G w) w.1 mem ih.1 ih.2
    obtain ⟨i,live,least,apply_⟩ := branching (G:=G) (w:=w) (Nat.lt_of_not_ge closed)
    have large : ell*d<w.2.card := by
      have ht := card_finset_fin_le w.2
      change ¬w.2.card≤min m (ell*d) at closed
      omega
    have uncommon := scarce least (fun T h=> (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2)
      (show (pool G w).Nonempty from ⟨_,mem⟩) large
    rw [apply_ X]
    by_cases yes : i∈X
    · rw [decide_eq_true yes]
      have fresh : i∉w.1 := fun x=>Finset.disjoint_left.mp apart x live
      have inc : (branch w i true).1.card=w.1.card+1 := Finset.card_insert_of_notMem fresh
      have selected : pool G (branch w i true)=(pool G w).filter (fun T=>i∈T) := by
        rw [splitPool G w i true apart live]; simp
      rw [inc,selected]
      refine ⟨by omega,?_⟩
      change degree (pool G w) i*d^(w.1.card+1)<_
      calc
        _ = (degree (pool G w) i*d)*d^w.1.card := by rw [pow_succ]; ac_rfl
        _ ≤ (pool G w).card*d^w.1.card := Nat.mul_le_mul_right _ uncommon.le
        _ < d^ell := ih.2
    · rw [decide_eq_false yes]
      have count : (pool G (branch w i false)).card≤(pool G w).card := by
        rw [splitPool G w i false apart live]; exact Finset.card_filter_le ..
      exact ⟨ih.1,(Nat.mul_le_mul_right (d^w.1.card) count).trans_lt ih.2⟩

def output {m : ℕ} (G : Family m) (q : ℕ) (X : Finset (Fin m)) :=
  let w := atRound G q X m
  w.1∪w.2

theorem fingerprint {m ell d : ℕ} (F : Family m) (down : Downward F) (X : Finset (Fin m)) (member : X∈F)
    (positive : 0<d) (few : (small F ell).card<d^ell) :
    let G := small F ell
    let q := min m (ell*d)
    let w := atRound G q X m
    w.1∈G ∧ X⊆output G q w.1 ∧ (output G q X).card<2*ell*d := by
  intro G q w
  obtain ⟨_,window,history⟩ := roundFacts G q X m
  obtain ⟨count,price⟩ := budget F down X member few m
  have live := witness F down X member w window count
  have strictly := strictSize (pool G w) w.1 live count price
  have seen : atRound G q w.1 m=w := history _ ⟨Finset.Subset.refl _,Finset.subset_union_left⟩
  have bound : w.2.card≤ell*d := (stopped G q X).trans (min_le_right ..)
  have size := Finset.card_union_le w.1 w.2
  have factor := Nat.le_mul_of_pos_right ell positive
  refine ⟨(Finset.mem_filter.mp live).1,?_,?_⟩
  · unfold output; rw [seen]; exact window.2
  · change (w.1∪w.2).card<2*ell*d
    rw [Nat.mul_assoc]; omega

end Ssc.Shrink


