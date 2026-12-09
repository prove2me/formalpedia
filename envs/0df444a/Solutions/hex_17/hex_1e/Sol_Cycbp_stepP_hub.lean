-- Prove2me | solution 1 for Cycbp.stepP_hub
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:21:13.404625+00:00
-- url     : https://prove2.me/submissions/c7e9c75c-a3e5-4b97-bcd3-67e298580868

import Definitions.hex_dc.hex_40.Def_Cycbp_ChordP
import Theorems.hex_69.hex_e3.Thm_Cycbp_step_map
import Theorems.hex_94.hex_19.Thm_Cycbp_Jg_sig_adj
import Theorems.hex_11.hex_c0.Thm_Cycbp_JJ_blocks
import Theorems.hex_c6.hex_49.Thm_Cycbp_P_inner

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

open SimpleGraph

universe u v

variable {V : Type u} {W : Type v}

theorem proc_map (f : V ↪ W) (G : SimpleGraph V) (k i : ℕ) :
    proc k (G.map f) i = (proc k G i).map f := by
  induction i with
  | zero => rfl
  | succ i ih => rw [proc_succ, proc_succ, ih, step_map]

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

theorem cv_of_lt (hk : 0 < k) {x : ℤ} (h0 : 0 ≤ x) (h1 : x < k) : ((cv hk x).val : ℤ) = x := by
  rw [cv_val, Int.emod_eq_of_lt h0 h1]

theorem cv_add_k (hk : 0 < k) (x : ℤ) : cv hk (x + k) = cv hk x := by
  rw [cv_eq_iff, Int.add_emod_right]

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

theorem Jg_chord (hk2 : 2 ≤ k) {j : ℕ} (hj0 : 0 < j) (hjk : j < k) :
    (Jg k j).Adj (cv (by omega) 0) (cv (by omega) j) := by
  have hk : 0 < k := by omega
  have e0 : (cv hk 0).val = 0 := by have := cv_of_lt hk (x := 0) le_rfl (by omega); omega
  have ej : (cv hk j).val = j := by have := cv_of_lt hk (x := j) (by omega) (by omega); omega
  refine ⟨fun h => ?_, Or.inr (Or.inr (Or.inl ⟨e0, ej⟩))⟩
  rw [h] at e0
  omega

theorem JJ_cyc (hk2 : 2 ≤ k) (j i : ℕ) (x : ℤ) :
    (JJ k j i).Adj (cv (by omega) x) (cv (by omega) (x + 1)) :=
  le_proc k _ i (Jg_cyc hk2 j x)

theorem JJ_chord (hk2 : 2 ≤ k) {j : ℕ} (hj0 : 0 < j) (hjk : j < k) (i : ℕ) :
    (JJ k j i).Adj (cv (by omega) 0) (cv (by omega) j) :=
  le_proc k _ i (Jg_chord hk2 hj0 hjk)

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

theorem sigF_cv (hk : 0 < k) (j : ℕ) (x : ℤ) : sigF hk j (cv hk x) = cv hk ((j : ℤ) - x) := by
  unfold sigF
  rw [cv_eq_iff, Int.sub_emod, cv_val, Int.emod_emod_of_dvd _ (dvd_refl _), ← Int.sub_emod]

theorem Jg_map_sig (hk2 : 2 ≤ k) {j : ℕ} (hjk : j < k) :
    (Jg k j).map (sig (by omega) j) = Jg k j := by
  have hk : 0 < k := by omega
  ext u v
  rw [SimpleGraph.map_adj]
  constructor
  · rintro ⟨a, b, h, rfl, rfl⟩
    exact (Jg_sig_adj hk2 hjk a b).mpr h
  · intro h
    refine ⟨sigF hk j u, sigF hk j v, ?_, sigF_sigF hk j u, sigF_sigF hk j v⟩
    rw [← Jg_sig_adj hk2 hjk, sigF_sigF, sigF_sigF]
    exact h

/-- **By σ.** The image under `σ : c_x ↦ c_{j-x}` of an edge of `J_i` is an edge of `J_i`. -/
theorem JJ_sig (hk2 : 2 ≤ k) {j : ℕ} (hjk : j < k) (i : ℕ) {x y : ℤ}
    (h : (JJ k j i).Adj (cv (by omega) x) (cv (by omega) y)) :
    (JJ k j i).Adj (cv (by omega) ((j : ℤ) - x)) (cv (by omega) ((j : ℤ) - y)) := by
  have hk : 0 < k := by omega
  have e := proc_map (sig hk j) (Jg k j) k i
  rw [Jg_map_sig hk2 hjk] at e
  rw [← sigF_cv hk j x, ← sigF_cv hk j y]
  change (proc k (Jg k j) i).Adj _ _
  rw [e, SimpleGraph.map_adj]
  exact ⟨_, _, h, rfl, rfl⟩

end J

section Use

variable {k : ℕ}

/-- `JJ_sig` with the images named. -/
theorem JJ_sig' (hk2 : 2 ≤ k) {j : ℕ} (hjk : j < k) (i : ℕ) {x y x' y' : ℤ}
    (h : (JJ k j i).Adj (cv (by omega) x) (cv (by omega) y)) (ex : x' = j - x) (ey : y' = j - y) :
    (JJ k j i).Adj (cv (by omega) x') (cv (by omega) y') := by
  rw [ex, ey]; exact JJ_sig hk2 hjk i h

end Use

end Cycbp

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

variable {k : ℕ}

theorem adjBip (hk2 : 2 ≤ k) {j i : ℕ} (hj : 0 < j) (hjk : j < k) (H : HoldsBip k j i (by omega))
    {x y : ℤ} (h : Bip j i x y ∨ y = x + 1 ∨ x = y + 1 ∨ y = x + 1 - k ∨ x = y + 1 - k ∨
      (x = 0 ∧ y = j) ∨ (x = j ∧ y = 0)) :
    (JJ k j i).Adj (cv (by omega) x) (cv (by omega) y) := by
  rcases h with h | h | h | h | h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact H x y h
  · exact JJ_cyc' hk2 j i (Or.inl h)
  · exact JJ_cyc' hk2 j i (Or.inr (Or.inl h))
  · exact JJ_cyc' hk2 j i (Or.inr (Or.inr (Or.inl h)))
  · exact JJ_cyc' hk2 j i (Or.inr (Or.inr (Or.inr h)))
  · exact JJ_chord hk2 hj hjk i
  · exact (JJ_chord hk2 hj hjk i).symm

section StepP

variable (hk5 : 5 ≤ k) {j i : ℕ} (hi : 1 ≤ i) (hX : 2 * i + 2 ≤ j) (hjh : 2 * j + 1 ≤ k)
  (H : HoldsBip k j i (by omega))

include hk5 hi hX hjh H

/-- (P1), `α z_0`: `X, ↑[N, 2N-2], ↓[N-2, 1], N-1, 2N-1, Y, 0`. -/
theorem P1_zero :
    (JJ k j (i + 1)).Adj (cv (by omega) ((i : ℤ) + 1)) (cv (by omega) (-(i : ℤ))) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := i) ⟨(i : ℤ) + 1, true, j - 2 * i - 1⟩
    [⟨(j : ℤ) - i, true, 2 * i⟩, ⟨(i : ℤ) - 1, false, 2 * i - 1⟩, ⟨(i : ℤ), true, 1⟩,
      ⟨(j : ℤ) + i, true, k - j - 2 * i⟩, ⟨-(i : ℤ), true, 1⟩]
    (-(i : ℤ)) ((i : ℤ) + 1) (-(i : ℤ)) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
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
  and_true, Blk.last, Blk.val, Bool.false_eq_true, ↓reduceIte]; try constructorm* _ ∧ _)) <;> exact adjBip hk2 (by omega) (by omega) H (by unfold Bip Wm BicP Gap; omega)

/-- (P1), `α z_q`, `2 ≤ q ≤ N-3` (`y = q - i`): `X, ↑[N, 2N-1], Y, ↑[0, q-1], ↓[N-1, q]`. -/
theorem P1_low {y : ℤ} (h0 : 2 - (i : ℤ) ≤ y) (h1 : y ≤ (i : ℤ) - 2) (hp : (y + i) % 2 = 0) :
    (JJ k j (i + 1)).Adj (cv (by omega) ((i : ℤ) + 1)) (cv (by omega) y) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := i) ⟨(i : ℤ) + 1, true, j - 2 * i - 1⟩
    [⟨(j : ℤ) - i, true, k - j⟩, ⟨-(i : ℤ), true, (y + i).toNat⟩,
      ⟨(i : ℤ), false, (2 * i + 1 - (y + i)).toNat⟩]
    (-(i : ℤ)) ((i : ℤ) + 1) y (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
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
  and_true, Blk.last, Blk.val, Bool.false_eq_true, ↓reduceIte]; try constructorm* _ ∧ _)) <;> exact adjBip hk2 (by omega) (by omega) H (by unfold Bip Wm BicP Gap; omega)

/-- (P1), `α z_{N+1}`: `X, N, 0, Y⁻, ↓[2N-1, N+2], ↓[N-1, 1], N+1`. -/
theorem P1_N1 :
    (JJ k j (i + 1)).Adj (cv (by omega) ((i : ℤ) + 1)) (cv (by omega) ((j : ℤ) - i + 1)) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := i) ⟨(i : ℤ) + 1, true, j - 2 * i - 1⟩
    [⟨(j : ℤ) - i, true, 1⟩, ⟨-(i : ℤ), true, 1⟩, ⟨(k : ℤ) - i - 1, false, k - j - 2 * i - 1⟩,
      ⟨(j : ℤ) + i, false, 2 * i - 1⟩, ⟨(i : ℤ), false, 2 * i⟩, ⟨(j : ℤ) - i + 1, true, 1⟩]
    (-(i : ℤ)) ((i : ℤ) + 1) ((j : ℤ) - i + 1) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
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
  and_true, Blk.last, Blk.val, Bool.false_eq_true, ↓reduceIte]; try constructorm* _ ∧ _)) <;> exact adjBip hk2 (by omega) (by omega) H (by unfold Bip Wm BicP Gap; omega)

/-- (P1), `α z_q`, `N+3 ≤ q ≤ 2N-2` (`y = q + j - 3i - 1`): `X, ↑[N, q-1], ↓[N-1, 0], Y⁻, ↓[2N-1, q]`. -/
theorem P1_high {y : ℤ} (h0 : (j : ℤ) - i + 3 ≤ y) (h1 : y ≤ (j : ℤ) + i - 1)
    (hp : (y + i + j + 1) % 2 = 0) :
    (JJ k j (i + 1)).Adj (cv (by omega) ((i : ℤ) + 1)) (cv (by omega) y) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := i) ⟨(i : ℤ) + 1, true, j - 2 * i - 1⟩
    [⟨(j : ℤ) - i, true, (y - (j - i)).toNat⟩, ⟨(i : ℤ), false, 2 * i + 1⟩,
      ⟨(k : ℤ) - i - 1, false, k - j - 2 * i - 1⟩, ⟨(j : ℤ) + i, false, ((j : ℤ) + i - y + 1).toNat⟩]
    (-(i : ℤ)) ((i : ℤ) + 1) y (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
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
  and_true, Blk.last, Blk.val, Bool.false_eq_true, ↓reduceIte]; try constructorm* _ ∧ _)) <;> exact adjBip hk2 (by omega) (by omega) H (by unfold Bip Wm BicP Gap; omega)

/-- **(P1)**: `α z` for every `z ∈ W_i` of the other colour than `α`. -/
theorem P1 {y : ℤ} (hz : ZE j i y) :
    (JJ k j (i + 1)).Adj (cv (by omega) ((i : ℤ) + 1)) (cv (by omega) y) := by
  have hk2 : 2 ≤ k := by omega
  unfold ZE at hz
  rcases (by omega : y = -(i : ℤ) ∨ (2 - (i : ℤ) ≤ y ∧ y ≤ (i : ℤ) - 2 ∧ (y + i) % 2 = 0) ∨
      y = (i : ℤ) ∨ y = (j : ℤ) - i + 1 ∨
      ((j : ℤ) - i + 3 ≤ y ∧ y ≤ (j : ℤ) + i - 1 ∧ (y + i + j + 1) % 2 = 0)) with h | h | h | h | h
  · rw [h]; exact P1_zero hk5 hi hX hjh H
  · exact P1_low hk5 hi hX hjh H h.1 h.2.1 h.2.2
  · rw [h]; exact JJ_cyc' hk2 j (i + 1) (Or.inr (Or.inl (by ring)))
  · rw [h]; exact P1_N1 hk5 hi hX hjh H
  · exact P1_high hk5 hi hX hjh H h.1 h.2.1 h.2.2

/-- (P2), `δ z_q`, `2 ≤ q ≤ N-3`: `Y⁻, ↓[2N-1, N], X⁻, ↓[N-1, q+1], ↑[0, q]`. -/
theorem P2_low {y : ℤ} (h0 : 2 - (i : ℤ) ≤ y) (h1 : y ≤ (i : ℤ) - 2) (hp : (y + i) % 2 = 0) :
    (JJ k j (i + 1)).Adj (cv (by omega) (-(i : ℤ) - 1)) (cv (by omega) y) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := i) ⟨(k : ℤ) - i - 1, false, ((k : ℤ) - 1 - (y + i)).toNat⟩
    [⟨-(i : ℤ), true, (y + i + 1).toNat⟩]
    (-(i : ℤ)) (-(i : ℤ) - 1) y (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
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
  and_true, Blk.last, Blk.val, Bool.false_eq_true, ↓reduceIte]; try constructorm* _ ∧ _)) <;> exact adjBip hk2 (by omega) (by omega) H (by unfold Bip Wm BicP Gap; omega)

/-- (P2), `δ z_{N-1}`: `Y⁻, ↓[2N-1, N+1], ↑[1, N-2], 0, N, X⁻, N-1`. -/
theorem P2_N1 :
    (JJ k j (i + 1)).Adj (cv (by omega) (-(i : ℤ) - 1)) (cv (by omega) (i : ℤ)) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := i) ⟨(k : ℤ) - i - 1, false, k - j - 1⟩
    [⟨1 - (i : ℤ), true, 2 * i - 1⟩, ⟨-(i : ℤ), true, 1⟩, ⟨(j : ℤ) - i, false, j - 2 * i + 1⟩]
    (-(i : ℤ)) (-(i : ℤ) - 1) (i : ℤ) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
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
  and_true, Blk.last, Blk.val, Bool.false_eq_true, ↓reduceIte]; try constructorm* _ ∧ _)) <;> exact adjBip hk2 (by omega) (by omega) H (by unfold Bip Wm BicP Gap; omega)

/-- (P2), `δ z_q`, `N+1 ≤ q ≤ 2N-4`: `Y⁻, ↓[2N-1, q+1], ↑[0, N-1], X, ↑[N, q]`. -/
theorem P2_high {y : ℤ} (h0 : (j : ℤ) - i + 1 ≤ y) (h1 : y ≤ (j : ℤ) + i - 3)
    (hp : (y + i + j + 1) % 2 = 0) :
    (JJ k j (i + 1)).Adj (cv (by omega) (-(i : ℤ) - 1)) (cv (by omega) y) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := i) ⟨(k : ℤ) - i - 1, false, ((k : ℤ) - i - 1 - y).toNat⟩
    [⟨-(i : ℤ), true, (y + i + 1).toNat⟩]
    (-(i : ℤ)) (-(i : ℤ) - 1) y (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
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
  and_true, Blk.last, Blk.val, Bool.false_eq_true, ↓reduceIte]; try constructorm* _ ∧ _)) <;> exact adjBip hk2 (by omega) (by omega) H (by unfold Bip Wm BicP Gap; omega)

/-- (P2), `δ z_{2N-2}`: `Y⁻, 2N-1, N-1, X, ↑[N, 2N-3], ↑[0, N-2], 2N-2`. -/
theorem P2_top :
    (JJ k j (i + 1)).Adj (cv (by omega) (-(i : ℤ) - 1)) (cv (by omega) ((j : ℤ) + i - 1)) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := i) ⟨(k : ℤ) - i - 1, false, k - j - 2 * i⟩
    [⟨(i : ℤ), true, j - 1⟩, ⟨-(i : ℤ), true, 2 * i⟩, ⟨(j : ℤ) + i - 1, true, 1⟩]
    (-(i : ℤ)) (-(i : ℤ) - 1) ((j : ℤ) + i - 1) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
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
  and_true, Blk.last, Blk.val, Bool.false_eq_true, ↓reduceIte]; try constructorm* _ ∧ _)) <;> exact adjBip hk2 (by omega) (by omega) H (by unfold Bip Wm BicP Gap; omega)

/-- **(P2)**: `δ z` for every `z ∈ W_i` of the other colour than `δ` (the colour of `α`). -/
theorem P2 {y : ℤ} (hz : ZE j i y) :
    (JJ k j (i + 1)).Adj (cv (by omega) (-(i : ℤ) - 1)) (cv (by omega) y) := by
  have hk2 : 2 ≤ k := by omega
  unfold ZE at hz
  rcases (by omega : y = -(i : ℤ) ∨ (2 - (i : ℤ) ≤ y ∧ y ≤ (i : ℤ) - 2 ∧ (y + i) % 2 = 0) ∨
      y = (i : ℤ) ∨ ((j : ℤ) - i + 1 ≤ y ∧ y ≤ (j : ℤ) + i - 3 ∧ (y + i + j + 1) % 2 = 0) ∨
      y = (j : ℤ) + i - 1) with h | h | h | h | h
  · rw [h]; exact JJ_cyc' hk2 j (i + 1) (Or.inl (by ring))
  · exact P2_low hk5 hi hX hjh H h.1 h.2.1 h.2.2
  · rw [h]; exact P2_N1 hk5 hi hX hjh H
  · exact P2_high hk5 hi hX hjh H h.1 h.2.1 h.2.2
  · rw [h]; exact P2_top hk5 hi hX hjh H

/-- **(P3)**, `α γ`: `X, ↑[N, 2N-1], ↓[N-1, 0], Y⁻`. -/
theorem P3 :
    (JJ k j (i + 1)).Adj (cv (by omega) ((i : ℤ) + 1)) (cv (by omega) ((j : ℤ) + i + 1)) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := i) ⟨(i : ℤ) + 1, true, j⟩
    [⟨(i : ℤ), false, 2 * i + 1⟩, ⟨(k : ℤ) - i - 1, false, k - j - 2 * i - 1⟩]
    (-(i : ℤ)) ((i : ℤ) + 1) ((j : ℤ) + i + 1) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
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
  and_true, Blk.last, Blk.val, Bool.false_eq_true, ↓reduceIte]; try constructorm* _ ∧ _)) <;> exact adjBip hk2 (by omega) (by omega) H (by unfold Bip Wm BicP Gap; omega)

/-- (P1) by σ: `β z_q`, `q` odd. -/
theorem P1' {y : ℤ} (hz : ZE j i ((j : ℤ) - y)) :
    (JJ k j (i + 1)).Adj (cv (by omega) ((j : ℤ) - i - 1)) (cv (by omega) y) :=
  JJ_sig' (by omega) (by omega) (i + 1) (P1 hk5 hi hX hjh H hz) (by ring) (by ring)

/-- (P2) by σ: `γ z_q`, `q` odd. -/
theorem P2' {y : ℤ} (hz : ZE j i ((j : ℤ) - y)) :
    (JJ k j (i + 1)).Adj (cv (by omega) ((j : ℤ) + i + 1)) (cv (by omega) y) :=
  JJ_sig' (by omega) (by omega) (i + 1) (P2 hk5 hi hX hjh H hz) (by ring) (by ring)

/-- (P3) by σ: `β δ`. -/
theorem P3' :
    (JJ k j (i + 1)).Adj (cv (by omega) ((j : ℤ) - i - 1)) (cv (by omega) (-(i : ℤ) - 1)) :=
  JJ_sig' (by omega) (by omega) (i + 1) (P3 hk5 hi hX hjh H) (by ring) (by ring)

end StepP

end Cycbp

open Cycbp
open SimpleGraph
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
variable {k : ℕ}

/-- **Step P, `|X_i| = 1`** (`j = 2i + 2`): `Hub` after round `g = i + 1`. -/
theorem solution (hk5 : 5 ≤ k) {j i : ℕ} (hi : 1 ≤ i) (hXe : 2 * i + 2 = j) (hjh : 2 * j + 1 ≤ k)
    (H : HoldsBip k j i (by omega)) : HoldsHub k j (i + 1) (by omega) := by
  have hX : 2 * i + 2 ≤ j := hXe.le
  have hk2 : 2 ≤ k := by omega
  -- c_g = α = β is adjacent to all of W_i (by (P1) and (P1)∘σ)
  have hg : ∀ y : ℤ, Wm j i y → (JJ k j (i + 1)).Adj (cv (by omega) ((i : ℤ) + 1)) (cv (by omega) y) := by
    intro y hy
    unfold Wm at hy
    rcases Int.emod_two_eq_zero_or_one (y + i) with h | h
    · rcases hy with hy | hy
      · exact P1 hk5 hi hX hjh H (by unfold ZE; omega)
      · rcases Int.emod_two_eq_zero_or_one (y + i + j + 1) with h' | h'
        · exact P1 hk5 hi hX hjh H (by unfold ZE; omega)
        · have := P1' hk5 hi hX hjh H (y := y) (by unfold ZE; omega)
          rwa [show (j : ℤ) - i - 1 = (i : ℤ) + 1 by omega] at this
    · rcases hy with hy | hy
      · have := P1' hk5 hi hX hjh H (y := y) (by unfold ZE; omega)
        rwa [show (j : ℤ) - i - 1 = (i : ℤ) + 1 by omega] at this
      · rcases Int.emod_two_eq_zero_or_one (y + i + j + 1) with h' | h'
        · exact P1 hk5 hi hX hjh H (by unfold ZE; omega)
        · have := P1' hk5 hi hX hjh H (y := y) (by unfold ZE; omega)
          rwa [show (j : ℤ) - i - 1 = (i : ℤ) + 1 by omega] at this
  have hgγ := P3 hk5 hi hX hjh H
  have hgδ := P3' hk5 hi hX hjh H
  rw [show (j : ℤ) - i - 1 = (i : ℤ) + 1 by omega] at hgδ
  intro x y hP
  have eg : ((i + 1 : ℕ) : ℤ) = (i : ℤ) + 1 := by push_cast; ring
  unfold HubP at hP
  rw [eg] at hP
  have hW : ∀ z : ℤ, -((i : ℤ) + 1) ≤ z → z ≤ (j : ℤ) + (i + 1) → z = -(i : ℤ) - 1 ∨ z = (i : ℤ) + 1 ∨
      z = (j : ℤ) + i + 1 ∨ Wm j i z := by
    intro z h0 h1; unfold Wm; omega
  rcases hP with ⟨hx, hyg, hy0, hy1⟩ | ⟨hy, hxg, hx0, hx1⟩ |
      ⟨hx0, hx1, hy0, hy1, hb, e1, e2, e3, e4, e5, e6⟩
  · rw [hx]
    rcases hW y hy0 hy1 with h | h | h | h
    · rw [h]; exact hgδ
    · exact absurd h hyg
    · rw [h]; exact hgγ
    · exact hg y h
  · rw [hy]
    rcases hW x hx0 hx1 with h | h | h | h
    · rw [h]; exact hgδ.symm
    · exact absurd h hxg
    · rw [h]; exact hgγ.symm
    · exact (hg x h).symm
  · have hgi : ¬ Gap j i x y := by unfold Gap; omega
    clear e1 e2 e3 e4
    rcases hW x hx0 hx1 with hx | hx | hx | hx <;> rcases hW y hy0 hy1 with hy | hy | hy | hy
    · exfalso; rw [hx, hy] at hb; unfold BicP at hb; omega
    · exfalso; rw [hy] at hb; unfold BicP at hb; omega
    · exfalso; omega
    · rw [hx]; rw [hx] at hb; unfold Wm at hy; unfold BicP at hb
      exact P2 hk5 hi hX hjh H (by unfold ZE; omega)
    · exfalso; rw [hx] at hb; unfold BicP at hb; omega
    · exfalso; rw [hx] at hb; unfold BicP at hb; omega
    · exfalso; rw [hx] at hb; unfold BicP at hb; omega
    · exfalso; rw [hx] at hb; unfold BicP at hb; omega
    · exfalso; omega
    · exfalso; rw [hy] at hb; unfold BicP at hb; omega
    · exfalso; rw [hx, hy] at hb; unfold BicP at hb; omega
    · rw [hx]; rw [hx] at hb; unfold Wm at hy; unfold BicP at hb
      exact P2' hk5 hi hX hjh H (by unfold ZE; omega)
    · rw [hy]; rw [hy] at hb; unfold Wm at hx; unfold BicP at hb
      exact (P2 hk5 hi hX hjh H (by unfold ZE; omega)).symm
    · exfalso; rw [hy] at hb; unfold BicP at hb; omega
    · rw [hy]; rw [hy] at hb; unfold Wm at hx; unfold BicP at hb
      exact (P2' hk5 hi hX hjh H (by unfold ZE; omega)).symm
    · exact P_inner hk5 hi hX hjh H hx hy hb hgi
