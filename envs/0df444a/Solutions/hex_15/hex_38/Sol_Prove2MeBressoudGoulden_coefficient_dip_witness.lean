-- Prove2me | solution 1 for Prove2MeBressoudGoulden.coefficient_dip_witness
-- status  : ACCEPTED   (prove)
-- author  : @tbxy09
-- created : 2026-12-09T14:26:58.464093+00:00
-- url     : https://prove2.me/submissions/1f7524a6-cd75-44a6-a121-2a1a55f906f5

/-
Adapted from Yassine Smara's BressoudGoulden formalization, Apache-2.0.
https://github.com/Krabs-dev/bressoud-goulden-lean
Pinned source copied by the mission:
https://github.com/1337isnot1337/solved-conjectures/tree/3dea54fb7c73a22ef50892cfe9905f10eac717c4/lean/Conjectures/BressoudGoulden
Changes use the platform definitions and expose the coefficient witness.
-/
import Definitions.hex_b3.hex_27.Def_Prove2MeBressoudGoulden

namespace Prove2MeBressoudGoulden.Certificate

open Polynomial

/-- The words of length `k` with `c i` letters `i`, listed by first letter. -/
def gen {n : ℕ} : ℕ → (Fin n → ℕ) → List (List (Fin n))
  | 0, c => if ∀ i, c i = 0 then [[]] else []
  | k + 1, c => (List.finRange n).flatMap fun i =>
      if 0 < c i then (gen k (Function.update c i (c i - 1))).map (i :: ·) else []

theorem mem_gen {n : ℕ} (k : ℕ) (c : Fin n → ℕ) (w : List (Fin n)) :
    w ∈ gen k c ↔ w.length = k ∧ ∀ i, w.count i = c i := by
  induction k generalizing c w with
  | zero =>
    simp only [gen]
    split_ifs with h
    · simp only [List.mem_singleton]
      constructor
      · rintro rfl; simp [h]
      · rintro ⟨hl, -⟩; exact List.eq_nil_of_length_eq_zero hl
    · simp only [List.not_mem_nil, false_iff, not_and]
      intro hl hc
      obtain rfl := List.eq_nil_of_length_eq_zero hl
      exact h fun i => by simpa using (hc i).symm
  | succ k ih =>
    simp only [gen, List.mem_flatMap, List.mem_finRange, true_and]
    constructor
    · rintro ⟨i, hi⟩
      split_ifs at hi with hpos
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hi
        obtain ⟨hl, hc⟩ := (ih _ t).1 ht
        refine ⟨by simp [hl], fun j => ?_⟩
        rw [List.count_cons, hc j]
        by_cases hji : j = i
        · subst hji; simp; omega
        · simp [Function.update_of_ne hji, Ne.symm hji]
      · simp at hi
    · rintro ⟨hl, hc⟩
      cases w with
      | nil => simp at hl
      | cons i t =>
        have hci := hc i
        simp only [List.count_cons_self] at hci
        refine ⟨i, ?_⟩
        simp only [show 0 < c i by omega, ↓reduceIte]
        refine List.mem_map.2 ⟨t, (ih _ t).2 ⟨by simpa using hl, fun j => ?_⟩, rfl⟩
        by_cases hji : j = i
        · subst hji; simp; omega
        · have := hc j
          rw [List.count_cons] at this
          simp [Function.update_of_ne hji, Ne.symm hji] at this ⊢
          exact this

theorem nodup_gen {n : ℕ} (k : ℕ) (c : Fin n → ℕ) : (gen k c).Nodup := by
  induction k generalizing c with
  | zero => simp only [gen]; split_ifs <;> simp
  | succ k ih =>
    simp only [gen]
    refine List.nodup_flatMap.2 ⟨fun i _ => ?_, ?_⟩
    · split_ifs
      · exact (ih _).map List.cons_injective
      · exact List.nodup_nil
    · refine (List.nodup_finRange n).pairwise_of_forall_ne fun i _ j _ hij w hi hj => hij ?_
      beta_reduce at hi hj
      split_ifs at hi hj <;> simp only [List.mem_map, List.not_mem_nil] at hi hj
      obtain ⟨t, -, rfl⟩ := hi
      obtain ⟨u, -, hu⟩ := hj
      exact (List.cons_eq_cons.1 hu).1.symm

/-- The `k`-th coefficient of `genPoly a stat`, computed on a duplicate-free list
enumerating `words a`. -/
theorem coeff_genPoly {n : ℕ} (a : Fin n → ℕ) (stat : List (Fin n) → ℕ)
    (L : List (List (Fin n))) (hL : L.Nodup) (hw : words a = L.toFinset) (k : ℕ) :
    (genPoly a stat).coeff k = (L.filter (fun w => stat w = k)).length := by
  rw [genPoly, hw, Polynomial.finsetSum_coeff]
  simp only [coeff_X_pow]
  rw [Finset.sum_boole, Nat.cast_id, ← List.toFinset_card_of_nodup (hL.filter _),
    List.toFinset_filter]
  congr 1
  ext w
  simp [eq_comm]

/-- `beatsTable x y = true` iff letter `x+1` beats letter `y+1`. -/
def beatsTable : Fin 5 → Fin 5 → Bool :=
  ![![false, true,  true,  false, true ],   -- 1 beats 2, 3, 5
    ![false, false, false, false, true ],   -- 2 beats 5
    ![false, true,  false, false, false],   -- 3 beats 2
    ![true,  true,  true,  false, false],   -- 4 beats 1, 2, 3
    ![false, false, true,  true,  false]]   -- 5 beats 3, 4

/-- The tournament of the counterexample. -/
def T5 : Tournament 5 where
  beats := beatsTable
  irrefl := by decide
  total := by decide

/-- The multiplicities `a = (1,1,1,1,4)`. -/
def a5 : Fin 5 → ℕ := ![1, 1, 1, 1, 4]

theorem words_a5 : words a5 = (gen 8 a5).toFinset := by
  have hbase : ∀ i, ((List.finRange 5).flatMap (fun i => List.replicate (a5 i) i)).count i
      = a5 i := by decide
  have hlen : ((List.finRange 5).flatMap (fun i => List.replicate (a5 i) i)).length = 8 := by
    decide
  ext w
  rw [words, List.mem_toFinset, List.mem_toFinset, List.mem_permutations, mem_gen]
  constructor
  · intro h
    exact ⟨h.length_eq.trans hlen, fun i => (List.perm_iff_count.1 h i).trans (hbase i)⟩
  · rintro ⟨-, hc⟩
    exact List.perm_iff_count.2 fun i => (hc i).trans (hbase i).symm

theorem card_words_a5 : (words a5).card = 1680 := by
  rw [words_a5, List.toFinset_card_of_nodup (nodup_gen _ _)]
  decide +kernel

theorem count_inv_10 : ((gen 8 a5).filter (fun w => inv T5 w = 10)).length = 234 := by
  decide +kernel

theorem count_inv_11 : ((gen 8 a5).filter (fun w => inv T5 w = 11)).length = 232 := by
  decide +kernel

theorem count_inv_12 : ((gen 8 a5).filter (fun w => inv T5 w = 12)).length = 234 := by
  decide +kernel

theorem coeff_inv (k : ℕ) :
    (genPoly a5 (inv T5)).coeff k = ((gen 8 a5).filter (fun w => inv T5 w = k)).length :=
  coeff_genPoly a5 (inv T5) _ (nodup_gen _ _) words_a5 k


end Prove2MeBressoudGoulden.Certificate

open Prove2MeBressoudGoulden

theorem solution :
    ∃ (T : Tournament 5) (a : Fin 5 → ℕ),
      (genPoly a (inv T)).coeff 10 = 234 ∧
      (genPoly a (inv T)).coeff 11 = 232 ∧
      (genPoly a (inv T)).coeff 12 = 234 := by
  refine ⟨Certificate.T5, Certificate.a5, ?_, ?_, ?_⟩
  · rw [Certificate.coeff_inv, Certificate.count_inv_10]
  · rw [Certificate.coeff_inv, Certificate.count_inv_11]
  · rw [Certificate.coeff_inv, Certificate.count_inv_12]

#print axioms solution
