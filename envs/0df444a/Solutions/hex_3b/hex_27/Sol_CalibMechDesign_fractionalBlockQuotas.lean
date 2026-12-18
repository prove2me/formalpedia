-- Prove2me | solution 1 for CalibMechDesign.fractionalBlockQuotas
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:48:20.664517+00:00
-- url     : https://prove2.me/submissions/ad56d23a-f198-4098-bb7b-1b6a6a81eb01

import Mathlib

open Finset

theorem solution {Θ : Type*} [Fintype Θ] [DecidableEq Θ] (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (n : ℕ) :
    ∃ D : (t : ℕ) → (Fin t → Θ) → Θ → Θ → ℝ,
      (∀ t h m, D t h m ∈ stdSimplex ℝ Θ) ∧
      (∀ (h : Fin n → Θ) j, ∑ i : Fin n, D i.val (fun k => h (k.castLT (by omega))) (h i) j = n * f j) ∧
      (∀ (t : ℕ) (h : Fin t → Θ) (m : Θ), t < n →
        (∀ j, (∑ i, if h i = j then (1:ℝ) else 0) + (if m = j then 1 else 0) ≤ n * f j) →
        ∀ j, D t h m j = if m = j then 1 else 0) := by
  classical
  let δ (m j : Θ) : ℝ := if m = j then 1 else 0
  let Q (r : Θ → ℝ) (m : Θ) (j : Θ) :=
    if 1 ≤ r m then δ m j else if 0 < ∑ k, r k then r j / ∑ k, r k else f j
  let R : (t : ℕ) → (Fin t → Θ) → Θ → ℝ := fun t => Nat.rec
    (motive := fun k => (Fin k → Θ) → Θ → ℝ) (fun _ j => n * f j)
    (fun k R h j => R (Fin.init h) j - Q (R (Fin.init h)) (h (Fin.last k)) j) t
  let D t h := Q (R t h)
  have hbase (h j) : R 0 h j = n * f j := rfl
  have hstep (t) (h : Fin (t+1) → Θ) (j) :
      R (t+1) h j = R t (Fin.init h) j - D t (Fin.init h) (h (Fin.last t)) j := rfl
  have hQ (r : Θ → ℝ) (hr : ∀ j, 0 ≤ r j) (m) : Q r m ∈ stdSimplex ℝ Θ := by
    dsimp only [Q]
    split_ifs with h h'
    · exact ⟨fun j => by dsimp [δ]; positivity,by simp [δ]⟩
    · exact ⟨fun j => div_nonneg (hr j) h'.le,by rw [← sum_div,div_self h'.ne']⟩
    · exact hf
  have hcap (r : Θ → ℝ) (hr : ∀ j, 0 ≤ r j) (hs : 1 ≤ ∑ j, r j) (m j) : Q r m j ≤ r j := by
    by_cases hm : 1 ≤ r m
    · by_cases he : m = j
      · subst j; simpa [Q,hm,δ] using hm
      · simpa [Q,hm,δ,he] using hr j
    · simp only [Q,if_neg hm,if_pos (zero_lt_one.trans_le hs)]
      exact div_le_self (hr j) hs
  have hbudget (t) (h : Fin t → Θ) (ht : t ≤ n) :
      (∀ j, 0 ≤ R t h j) ∧ (∑ j, R t h j) = (n:ℝ) - t := by
    induction t with
    | zero => exact ⟨fun j => mul_nonneg (Nat.cast_nonneg _) (hf.1 _),by simp [hbase,← mul_sum,hf.2]⟩
    | succ k ih =>
      obtain ⟨hn,hs⟩ := ih (Fin.init h) (by omega)
      have hone : 1 ≤ ∑ j, R k (Fin.init h) j := by rw [hs]; exact_mod_cast (show (1:ℤ) ≤ (n:ℤ) - k by omega)
      refine ⟨fun j => sub_nonneg.mpr (hcap _ hn hone _ _),?_⟩
      simp only [hstep,sum_sub_distrib,hs,D,(hQ _ hn _).2,Nat.cast_succ]; ring
  let D' t h m := if t < n then D t h m else f
  refine ⟨D',fun t h m => ?_,?_,?_⟩
  · by_cases ht : t < n
    · simpa only [D',if_pos ht] using hQ (R t h) (hbudget t h ht.le).1 m
    · simpa only [D',if_neg ht] using hf
  · have htel (t) (h : Fin t → Θ) (j) :
        (∑ i : Fin t, D i.val (fun k => h (k.castLT (by omega))) (h i) j) = n * f j - R t h j := by
      induction t with
      | zero => simp [hbase]
      | succ k ih =>
        rw [Fin.sum_univ_castSucc,hstep]
        have htel' := ih (Fin.init h)
        change (∑ i : Fin k, D i.val (fun l => (Fin.init h) (l.castLT (by omega))) ((Fin.init h) i) j) + _ = _
        rw [htel']; have e : (fun i : Fin k => h (i.castLT (by omega))) = Fin.init h := by funext i; rfl
        simp only [Fin.val_last,e]; ring
    intro h j
    have he := (sum_eq_zero_iff_of_nonneg (fun j _ => (hbudget n h le_rfl).1 j)).mp (by simpa using (hbudget n h le_rfl).2) j (mem_univ _)
    calc
      _ = ∑ i : Fin n, D i.val (fun k => h (k.castLT (by omega))) (h i) j := sum_congr rfl (fun i _ => by simp only [D',if_pos i.isLt])
      _ = _ := by rw [htel,he,sub_zero]
  · have hraw (t) (h : Fin t → Θ) (ht : t ≤ n) (hr : ∀ j, ∑ i, δ (h i) j ≤ n * f j) :
        ∀ j, R t h j = n * f j - ∑ i, δ (h i) j := by
      induction t with
      | zero => simp [hbase]
      | succ k ih =>
        have hh (j) := hr j
        simp only [Fin.sum_univ_castSucc] at hh
        have hpre (j) : ∑ i, δ (Fin.init h i) j ≤ n * f j := by
          have he : 0 ≤ δ (h (Fin.last k)) j := by dsimp [δ]; positivity
          exact (le_add_of_nonneg_right he).trans (hh j)
        have he := ih (Fin.init h) (by omega) hpre
        have h1 : 1 ≤ R k (Fin.init h) (h (Fin.last k)) := by
          rw [he]; have h' := hh (h (Fin.last k)); rw [show δ (h (Fin.last k)) (h (Fin.last k)) = 1 by simp [δ]] at h'; simp only [Fin.init]; linarith
        intro j; rw [hstep,Fin.sum_univ_castSucc]; simp only [D,Q,if_pos h1,he,Fin.init]; ring
    intro t h m ht hraw' j
    have hpre (j) : ∑ i, δ (h i) j ≤ n * f j := by
      exact (le_add_of_nonneg_right (by positivity : 0 ≤ (if m = j then (1:ℝ) else 0))).trans (hraw' j)
    have he := hraw t h ht.le hpre
    have h1 : 1 ≤ R t h m := by
      rw [he]; have h' := hraw' m; simp only [ite_true,if_pos rfl] at h'; change 1 ≤ _ - ∑ i, (if h i = m then (1:ℝ) else 0); linarith
    simp [D',ht,D,Q,h1,δ]
