-- Prove2me | solution 1 for Cycbp.stepL
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:17:25.475101+00:00
-- url     : https://prove2.me/submissions/bfee9adc-ae90-4e36-8556-74092ce9c596

import Definitions.hex_f1.hex_36.Def_Cycbp_ChordA
import Theorems.hex_11.hex_c0.Thm_Cycbp_JJ_blocks

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem proc_succ (k : ℕ) (G : SimpleGraph V) (i : ℕ) :
    proc k G (i + 1) = step k (proc k G i) :=
  Function.iterate_succ_apply' _ _ _

theorem le_step (k : ℕ) (G : SimpleGraph V) : G ≤ step k G :=
  fun _ _ h => Or.inl h

theorem proc_mono (k : ℕ) (G : SimpleGraph V) : Monotone (proc k G) :=
  monotone_nat_of_le_succ fun i => by rw [proc_succ]; exact le_step k _

end Cycbp

namespace Cycbp

set_option linter.unusedSimpArgs false

open SimpleGraph

universe u

section Mono

variable {V : Type u}

theorem le_proc (k : ℕ) (G : SimpleGraph V) (i : ℕ) : G ≤ proc k G i :=
  proc_mono k G (Nat.zero_le i)

end Mono

section Coord

variable {k : ℕ}

theorem cv_eq_iff (hk : 0 < k) {x y : ℤ} : cv hk x = cv hk y ↔ x % k = y % k := by
  rw [Fin.ext_iff, ← cv_val hk x, ← cv_val hk y]
  omega

theorem cv_add_k (hk : 0 < k) (x : ℤ) : cv hk (x + k) = cv hk x := by
  rw [cv_eq_iff, Int.add_emod_right]

/-- Every vertex has a representative in every window. -/
theorem exists_cv (hk : 0 < k) (u : Fin k) (lo : ℤ) : ∃ x, lo ≤ x ∧ x < lo + k ∧ cv hk x = u := by
  have h1 := Int.emod_nonneg ((u.val : ℤ) - lo) (show (k : ℤ) ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos ((u.val : ℤ) - lo) (show (0 : ℤ) < k by omega)
  refine ⟨lo + ((u.val : ℤ) - lo) % k, by omega, by omega, ?_⟩
  apply Fin.ext
  have : ((cv hk (lo + ((u.val : ℤ) - lo) % k)).val : ℤ) = u.val := by
    rw [cv_val, Int.add_emod, Int.emod_emod_of_dvd _ (dvd_refl _), ← Int.add_emod,
      show lo + ((u.val : ℤ) - lo) = u.val by ring]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  exact_mod_cast this

end Coord

namespace Blk

end Blk

section J

variable {k : ℕ}

theorem cv_ne_succ (hk2 : 2 ≤ k) (x : ℤ) : cv (k := k) (by omega) x ≠ cv (k := k) (by omega) (x + 1) := by
  intro h
  have h' := (cv_eq_iff (by omega)).mp h
  have := Int.emod_emod_of_dvd x (dvd_refl (k : ℤ))
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, show x - (x + 1) = -1 by ring] at h'
  have h2 : (-1 : ℤ) % k = k - 1 := by
    rw [show (-1 : ℤ) = (k - 1) + k * (-1) by ring, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  rw [h2] at h'
  omega

theorem Jg_cyc (hk2 : 2 ≤ k) (j : ℕ) (x : ℤ) :
    (Jg k j).Adj (cv (by omega) x) (cv (by omega) (x + 1)) := by
  refine ⟨cv_ne_succ hk2 x, Or.inl ?_⟩
  rw [cv_val, cv_val, ← Int.sub_emod, show x + 1 - x = 1 by ring]
  exact Int.emod_eq_of_lt (by omega) (by omega)

theorem JJ_cyc (hk2 : 2 ≤ k) (j i : ℕ) (x : ℤ) :
    (JJ k j i).Adj (cv (by omega) x) (cv (by omega) (x + 1)) :=
  le_proc k _ i (Jg_cyc hk2 j x)

/-- Cycle edges in any orientation and through the wrap, by representatives. -/
theorem JJ_cyc' (hk2 : 2 ≤ k) (j i : ℕ) {x y : ℤ}
    (h : y = x + 1 ∨ x = y + 1 ∨ y = x + 1 - k ∨ x = y + 1 - k) :
    (JJ k j i).Adj (cv (by omega) x) (cv (by omega) y) := by
  have hk : 0 < k := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact JJ_cyc hk2 j i x
  · exact (JJ_cyc hk2 j i y).symm
  · rw [← cv_add_k hk (x + 1 - k), show x + 1 - k + k = x + 1 by ring]
    exact JJ_cyc hk2 j i x
  · rw [← cv_add_k hk (y + 1 - k), show y + 1 - k + k = y + 1 by ring]
    exact (JJ_cyc hk2 j i y).symm

theorem JJ_mono {j i : ℕ} {a b : Fin k} (h : (JJ k j i).Adj a b) : (JJ k j (i + 1)).Adj a b :=
  proc_mono k _ (Nat.le_succ i) h

end J

end Cycbp

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

variable {k : ℕ}

theorem adjLast (hk2 : 2 ≤ k) {j i r : ℕ} (H : HoldsLast k j i r (by omega))
    {x y : ℤ} (h : LastP j i x y ∨ y = x + 1 ∨ x = y + 1) :
    (JJ k j r).Adj (cv (by omega) x) (cv (by omega) y) := by
  rcases h with h | h | h
  · exact H x y h
  · exact JJ_cyc' hk2 j r (Or.inl h)
  · exact JJ_cyc' hk2 j r (Or.inr (Or.inl h))

end Cycbp

open Cycbp
open SimpleGraph
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
variable {k : ℕ}

/-- **Step L.** From `Last` (`j + 2i + 2 = k`) in `J_r`, `J_{r+1}` is complete. Here `y_t = c_{t-i}`,
`2N - 1 = j + 2i`, `u = c_{j+i+1}`. -/
theorem solution (hk5 : 5 ≤ k) {j i r : ℕ} (hjo : j % 2 = 1) (hY : j + 2 * i + 2 = k)
    (H : HoldsLast k j i r (by omega)) : JJ k j (r + 1) = ⊤ := by
  have hk2 : 2 ≤ k := by omega
  have hk : 0 < k := by omega
  -- y_0 y_{2N-1}: 0, u, ↑[1, 2N-1]
  have L0 : (JJ k j (r + 1)).Adj (cv hk (-(i : ℤ))) (cv hk ((j : ℤ) + i)) := by
    refine JJ_blocks hk2 (i := r) ⟨-(i : ℤ), true, 1⟩
      [⟨(j : ℤ) + i + 1, true, 1⟩, ⟨1 - (i : ℤ), true, j + 2 * i⟩]
      (-(i : ℤ)) (-(i : ℤ)) ((j : ℤ) + i) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega))) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega))) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega))) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega))) ?_
      (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega))) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega)))
    ((simp only [List.isChain_cons_cons, List.isChain_singleton,
  and_true, Blk.last, Blk.val, Bool.false_eq_true, ↓reduceIte]; try constructorm* _ ∧ _)) <;> exact adjLast hk2 H (by unfold LastP; omega)
  -- p < q both even (t-indices): ↓[p, 0], ↑[p+1, q-1], u, ↓[2N-1, q]
  have Le : ∀ p q : ℕ, p % 2 = 0 → q % 2 = 0 → p < q → q ≤ j + 2 * i →
      (JJ k j (r + 1)).Adj (cv hk ((p : ℤ) - i)) (cv hk ((q : ℤ) - i)) := by
    intro p q hp hq hpq hqN
    refine JJ_blocks hk2 (i := r) ⟨(p : ℤ) - i, false, p + 1⟩
      [⟨(p : ℤ) + 1 - i, true, q - p - 1⟩, ⟨(j : ℤ) + i + 1, true, 1⟩,
        ⟨(j : ℤ) + i, false, j + 2 * i + 1 - q⟩]
      (-(i : ℤ)) ((p : ℤ) - i) ((q : ℤ) - i) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega))) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega))) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega))) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega))) ?_
      (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega))) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega)))
    ((simp only [List.isChain_cons_cons, List.isChain_singleton,
  and_true, Blk.last, Blk.val, Bool.false_eq_true, ↓reduceIte]; try constructorm* _ ∧ _)) <;> exact adjLast hk2 H (by unfold LastP; omega)
  -- p < q both odd: ↑[q, 2N-1], ↓[q-1, p+1], u, ↑[0, p]
  have Lo : ∀ p q : ℕ, p % 2 = 1 → q % 2 = 1 → p < q → q ≤ j + 2 * i →
      (JJ k j (r + 1)).Adj (cv hk ((q : ℤ) - i)) (cv hk ((p : ℤ) - i)) := by
    intro p q hp hq hpq hqN
    refine JJ_blocks hk2 (i := r) ⟨(q : ℤ) - i, true, j + 2 * i + 1 - q⟩
      [⟨(q : ℤ) - 1 - i, false, q - p - 1⟩, ⟨(j : ℤ) + i + 1, true, 1⟩, ⟨-(i : ℤ), true, p + 1⟩]
      (-(i : ℤ)) ((q : ℤ) - i) ((p : ℤ) - i) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega))) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega))) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega))) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega))) ?_
      (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega))) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega)))
    ((simp only [List.isChain_cons_cons, List.isChain_singleton,
  and_true, Blk.last, Blk.val, Bool.false_eq_true, ↓reduceIte]; try constructorm* _ ∧ _)) <;> exact adjLast hk2 H (by unfold LastP; omega)
  ext u v
  simp only [top_adj]
  refine ⟨fun h => (JJ k j (r + 1)).ne_of_adj h, fun huv => ?_⟩
  obtain ⟨x, hx0, hx1, rfl⟩ := exists_cv hk u (-(i : ℤ))
  obtain ⟨y, hy0, hy1, rfl⟩ := exists_cv hk v (-(i : ℤ))
  have hxy : x ≠ y := fun e => huv (by rw [e])
  by_cases hl : LastP j i x y
  · exact JJ_mono (H x y hl)
  unfold LastP at hl
  by_cases hp : (x + y) % 2 = 1
  · rcases (by omega : (x = -(i : ℤ) ∧ y = (j : ℤ) + i) ∨ (y = -(i : ℤ) ∧ x = (j : ℤ) + i)) with h | h
    · rw [h.1, h.2]; exact L0
    · rw [h.1, h.2]; exact L0.symm
  have ex : ((x + i).toNat : ℤ) - i = x := by omega
  have ey : ((y + i).toNat : ℤ) - i = y := by omega
  rcases Int.emod_two_eq_zero_or_one (x + i) with hxe | hxo <;>
  rcases (by omega : x < y ∨ y < x) with hlt | hlt
  · have := Le (x + i).toNat (y + i).toNat (by omega) (by omega) (by omega) (by omega)
    rwa [ex, ey] at this
  · have := Le (y + i).toNat (x + i).toNat (by omega) (by omega) (by omega) (by omega)
    rw [ex, ey] at this
    exact this.symm
  · have := Lo (x + i).toNat (y + i).toNat (by omega) (by omega) (by omega) (by omega)
    rw [ex, ey] at this
    exact this.symm
  · have := Lo (y + i).toNat (x + i).toNat (by omega) (by omega) (by omega) (by omega)
    rwa [ex, ey] at this
