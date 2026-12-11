-- Prove2me | solution 1 for Cycbp.chord_theorem_even
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-11T12:10:37.227866+00:00
-- url     : https://prove2.me/submissions/491f6199-c598-4bb8-bb8e-8413303edb30

import Definitions.hex_dc.hex_40.Def_Cycbp_ChordP
import Theorems.hex_69.hex_e3.Thm_Cycbp_step_map
import Theorems.hex_94.hex_19.Thm_Cycbp_Jg_sig_adj
import Theorems.hex_11.hex_c0.Thm_Cycbp_JJ_blocks
import Theorems.hex_a4.hex_b3.Thm_Cycbp_stepE
import Theorems.hex_f2.hex_5b.Thm_Cycbp_Cl_one_two
import Theorems.hex_97.hex_c3.Thm_Cycbp_Bip_one
import Theorems.hex_dc.hex_4d.Thm_Cycbp_stepP
import Theorems.hex_17.hex_1e.Thm_Cycbp_stepP_hub
import Theorems.hex_f6.hex_d2.Thm_Cycbp_K_arc
import Theorems.hex_f9.hex_4a.Thm_Cycbp_stepK_cl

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

/-- Two representatives `x = y + k` name the same vertex. -/
theorem cv_congr (hk : 0 < k) {x y : ℤ} (h : x = y + k) : cv hk x = cv hk y := by
  rw [h, cv_add_k]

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

theorem JJ_mono {j i : ℕ} {a b : Fin k} (h : (JJ k j i).Adj a b) : (JJ k j (i + 1)).Adj a b :=
  proc_mono k _ (Nat.le_succ i) h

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

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

open SimpleGraph

variable {k : ℕ}

/-- A jump in round `i` under `Cl(i)`: a pair of `Cl(i)`, a cycle edge, or the chord. -/
theorem adjCl (hk2 : 2 ≤ k) {j i : ℕ} (hj : 0 < j) (hjk : j < k) (H : HoldsCl k j i (by omega))
    {x y : ℤ} (h : Cl j i x y ∨ y = x + 1 ∨ x = y + 1 ∨ y = x + 1 - k ∨ x = y + 1 - k ∨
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

/-- The chain of Bip's: `Bip(1) → ⋯ → Bip(i)` while `|X| ≥ 2`. -/
theorem Bip_chain (hk5 : 5 ≤ k) {j : ℕ} (hj4 : 4 ≤ j) (hjh : 2 * j + 1 ≤ k) :
    ∀ t, 2 * (1 + t) + 1 ≤ j → HoldsBip k j (1 + t) (by omega) := by
  intro t
  induction t with
  | zero => intro _; exact Bip_one hk5 hj4 (by omega)
  | succ t ih =>
    intro ht
    exact stepP hk5 (i := 1 + t) (by omega) (by omega) hjh (ih (by omega)) (by omega)

end Cycbp

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

variable {k : ℕ}

theorem adjHub (hk2 : 2 ≤ k) {j g : ℕ} (H : HoldsHub k j g (by omega))
    {x y : ℤ} (h : HubP j g x y ∨ y = x + 1 ∨ x = y + 1 ∨ y = x + 1 - k ∨ x = y + 1 - k) :
    (JJ k j g).Adj (cv (by omega) x) (cv (by omega) y) := by
  rcases h with h | h | h | h | h
  · exact H x y h
  · exact JJ_cyc' hk2 j g (Or.inl h)
  · exact JJ_cyc' hk2 j g (Or.inr (Or.inl h))
  · exact JJ_cyc' hk2 j g (Or.inr (Or.inr (Or.inl h)))
  · exact JJ_cyc' hk2 j g (Or.inr (Or.inr (Or.inr h)))

end Cycbp

namespace Cycbp

namespace Wk

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {k : ℕ}

section StepP

variable (hk5 : 5 ≤ k) {j i : ℕ} (hi : 1 ≤ i) (hX : 2 * i + 2 ≤ j) (hjh : 2 * j ≤ k)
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

omit hi in
/-- **(P4)**, `i ≥ 2`, `z_{N-2} z_{N+1}`: `↓[N-2, 0], Y⁻, ↓[2N-1, N+2], N-1, X, N, N+1`. -/
theorem P4a (hi2 : 2 ≤ i) :
    (JJ k j (i + 1)).Adj (cv (by omega) ((i : ℤ) - 1)) (cv (by omega) ((j : ℤ) - i + 1)) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := i) ⟨(i : ℤ) - 1, false, 2 * i⟩
    [⟨(k : ℤ) - i - 1, false, k - j - 2⟩, ⟨(i : ℤ), true, j - 2 * i + 2⟩]
    (-(i : ℤ)) ((i : ℤ) - 1) ((j : ℤ) - i + 1) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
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

omit hi in
/-- **(P4)**, `i ≥ 2`, `z_{2N-2} z_1`: `↑[1, N-1], X, ↑[N, 2N-3], 0, Y⁻, 2N-1, 2N-2`. -/
theorem P4b (hi2 : 2 ≤ i) :
    (JJ k j (i + 1)).Adj (cv (by omega) (1 - (i : ℤ))) (cv (by omega) ((j : ℤ) + i - 1)) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := i) ⟨1 - (i : ℤ), true, j + 2 * i - 2⟩
    [⟨-(i : ℤ), true, 1⟩, ⟨(k : ℤ) - i - 1, false, k - j - 2 * i - 1⟩, ⟨(j : ℤ) + i, false, 2⟩]
    (-(i : ℤ)) (1 - (i : ℤ)) ((j : ℤ) + i - 1) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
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

/-- Pairs inside `W_i` that are bichromatic and not gap pairs of level `i`: in `Bip(i)`, or a gap
pair of level `i - 1` ((P4), or the chord when `i = 1`). -/
theorem P_inner {x y : ℤ} (hx : Wm j i x) (hy : Wm j i y) (hb : BicP j x y) (hg : ¬ Gap j i x y) :
    (JJ k j (i + 1)).Adj (cv (by omega) x) (cv (by omega) y) := by
  have hk2 : 2 ≤ k := by omega
  by_cases hg' : Gap j ((i : ℤ) - 1) x y
  · unfold Gap at hg'
    rcases (by omega : i = 1 ∨ 2 ≤ i) with hi1 | hi2
    · -- the chord
      exact JJ_mono (adjBip hk2 (by omega) (by omega) H (by omega))
    · rcases hg' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · convert P4a hk5 hX hjh H hi2 using 3 <;> ring
      · convert (P4a hk5 hX hjh H hi2).symm using 3 <;> ring
      · convert P4b hk5 hX hjh H hi2 using 3 <;> ring
      · convert (P4b hk5 hX hjh H hi2).symm using 3 <;> ring
  · exact JJ_mono (H x y ⟨hx, hy, hb, hg, hg'⟩)

/-- **Step P, `|X_i| ≥ 2`:** `Bip(i+1)`. -/
theorem stepP (hX3 : 2 * i + 3 ≤ j) : HoldsBip k j (i + 1) (by omega) := by
  have hk2 : 2 ≤ k := by omega
  have hW : ∀ z : ℤ, Wm j (i + 1) z → z = -(i : ℤ) - 1 ∨ z = (i : ℤ) + 1 ∨ z = (j : ℤ) - i - 1 ∨
      z = (j : ℤ) + i + 1 ∨ Wm j i z := by
    intro z hz; unfold Wm at hz ⊢; push_cast at hz; omega
  intro x y hB
  obtain ⟨hWx, hWy, hb, hg1, hg0⟩ := hB
  have e : ((i + 1 : ℕ) : ℤ) - 1 = i := by push_cast; ring
  rw [e] at hg0
  have e' : ((i + 1 : ℕ) : ℤ) = i + 1 := by push_cast; ring
  rw [e'] at hg1
  rcases hW x hWx with hx | hx | hx | hx | hx <;> rcases hW y hWy with hy | hy | hy | hy | hy
  -- x = δ
  · exfalso; rw [hx, hy] at hb; unfold BicP at hb; omega
  · exfalso; rw [hx, hy] at hb; unfold BicP at hb; omega
  · rw [hx, hy]; exact (P3' hk5 hi hX hjh H).symm
  · exfalso; rw [hx, hy] at hg1; unfold Gap at hg1; omega
  · rw [hx]; rw [hx] at hb; unfold Wm at hy; unfold BicP at hb
    exact P2 hk5 hi hX hjh H (by unfold ZE; omega)
  -- x = α
  · exfalso; rw [hx, hy] at hb; unfold BicP at hb; omega
  · exfalso; rw [hx, hy] at hb; unfold BicP at hb; omega
  · exfalso; rw [hx, hy] at hg1; unfold Gap at hg1; omega
  · rw [hx, hy]; exact P3 hk5 hi hX hjh H
  · rw [hx]; rw [hx] at hb; unfold Wm at hy; unfold BicP at hb
    exact P1 hk5 hi hX hjh H (by unfold ZE; omega)
  -- x = β
  · rw [hx, hy]; exact P3' hk5 hi hX hjh H
  · exfalso; rw [hx, hy] at hg1; unfold Gap at hg1; omega
  · exfalso; rw [hx, hy] at hb; unfold BicP at hb; omega
  · exfalso; rw [hx, hy] at hb; unfold BicP at hb; omega
  · rw [hx]; rw [hx] at hb; unfold Wm at hy; unfold BicP at hb
    exact P1' hk5 hi hX hjh H (by unfold ZE; omega)
  -- x = γ
  · exfalso; rw [hx, hy] at hg1; unfold Gap at hg1; omega
  · rw [hx, hy]; exact (P3 hk5 hi hX hjh H).symm
  · exfalso; rw [hx, hy] at hb; unfold BicP at hb; omega
  · exfalso; rw [hx, hy] at hb; unfold BicP at hb; omega
  · rw [hx]; rw [hx] at hb; unfold Wm at hy; unfold BicP at hb
    exact P2' hk5 hi hX hjh H (by unfold ZE; omega)
  -- x ∈ W_i
  · rw [hy]; rw [hy] at hb; unfold Wm at hx; unfold BicP at hb
    exact (P2 hk5 hi hX hjh H (by unfold ZE; omega)).symm
  · rw [hy]; rw [hy] at hb; unfold Wm at hx; unfold BicP at hb
    exact (P1 hk5 hi hX hjh H (by unfold ZE; omega)).symm
  · rw [hy]; rw [hy] at hb; unfold Wm at hx; unfold BicP at hb
    exact (P1' hk5 hi hX hjh H (by unfold ZE; omega)).symm
  · rw [hy]; rw [hy] at hb; unfold Wm at hx; unfold BicP at hb
    exact (P2' hk5 hi hX hjh H (by unfold ZE; omega)).symm
  · exact P_inner hk5 hi hX hjh H hx hy hb hg0

end StepP

/-- The chain of Bip's with `2j ≤ k`. -/
theorem Bip_chain (hk5 : 5 ≤ k) {j : ℕ} (hj4 : 4 ≤ j) (hjh : 2 * j ≤ k) :
    ∀ t, 2 * (1 + t) + 1 ≤ j → HoldsBip k j (1 + t) (by omega) := by
  intro t
  induction t with
  | zero => intro _; exact Bip_one hk5 hj4 (by omega)
  | succ t ih =>
    intro ht
    exact stepP hk5 (i := 1 + t) (by omega) (by omega) hjh (ih (by omega)) (by omega)

section StepE

variable (hk5 : 5 ≤ k) {j i : ℕ} (hj2 : 2 ≤ j) (hje : j % 2 = 0) (hi : 1 ≤ i)
  (hY : j + 2 * i + 2 ≤ k) (H : HoldsCl k j i (by omega))

include hk5 hj2 hje hi hY H

/-- (E1), `L' y_q` for `2 ≤ q ≤ N-4`: `Y⁻, ↓[N-1, q+1], 1, 0, ↑[2, q]`. -/
theorem E1_mid {q : ℕ} (hq2 : 2 ≤ q) (hqN : q + 4 ≤ j + 2 * i + 1) :
    (JJ k j (i + 1)).Adj (cv (by omega) (-(i : ℤ) - 1)) (cv (by omega) ((q : ℤ) - i)) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := i) ⟨(k : ℤ) - i - 1, false, k - j - 2 * i - 1⟩
    [⟨(j : ℤ) + i, false, j + 2 * i - q⟩, ⟨1 - (i : ℤ), false, 2⟩, ⟨2 - (i : ℤ), true, q - 1⟩]
    (-(i : ℤ)) (-(i : ℤ) - 1) ((q : ℤ) - i) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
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
  implies_true, true_or, or_true] <;> omega))) ?_ (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega))) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega)))
  ((simp only [List.isChain_cons_cons, List.isChain_singleton,
  and_true, Blk.last, Blk.val, Bool.false_eq_true, ↓reduceIte]; try constructorm* _ ∧ _)) <;> exact adjCl hk2 (by omega) (by omega) H (by unfold Cl; omega)

/-- (E1), `L' y_1`: `Y⁻, N-1, N-2, ↑[2, N-3], 0, 1`. -/
theorem E1_one :
    (JJ k j (i + 1)).Adj (cv (by omega) (-(i : ℤ) - 1)) (cv (by omega) (1 - (i : ℤ))) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := i) ⟨(k : ℤ) - i - 1, false, k - j - 2 * i - 1⟩
    [⟨(j : ℤ) + i, false, 2⟩, ⟨2 - (i : ℤ), true, j + 2 * i - 3⟩, ⟨-(i : ℤ), true, 2⟩]
    (-(i : ℤ)) (-(i : ℤ) - 1) (1 - (i : ℤ)) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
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
  and_true, Blk.last, Blk.val, Bool.false_eq_true, ↓reduceIte]; try constructorm* _ ∧ _)) <;> exact adjCl hk2 (by omega) (by omega) H (by unfold Cl; omega)

/-- (E1), `L' y_{N-3}`, `N ≥ 7`: `Y⁻, N-1, N-2, ↑[2, N-4], 0, 1, N-3`. -/
theorem E1_N3 (hN : 7 ≤ j + 2 * i + 1) :
    (JJ k j (i + 1)).Adj (cv (by omega) (-(i : ℤ) - 1)) (cv (by omega) ((j : ℤ) + i - 2)) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := i) ⟨(k : ℤ) - i - 1, false, k - j - 2 * i - 1⟩
    [⟨(j : ℤ) + i, false, 2⟩, ⟨2 - (i : ℤ), true, j + 2 * i - 4⟩, ⟨-(i : ℤ), true, 2⟩,
      ⟨(j : ℤ) + i - 2, true, 1⟩]
    (-(i : ℤ)) (-(i : ℤ) - 1) ((j : ℤ) + i - 2) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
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
  and_true, Blk.last, Blk.val, Bool.false_eq_true, ↓reduceIte]; try constructorm* _ ∧ _)) <;> exact adjCl hk2 (by omega) (by omega) H (by unfold Cl; omega)

/-- (E1), `L' y_{N-3}`, `N = 5`: `Y⁻, 4, 3, 1, 0, 2` (the jump `y_3 y_1` is the chord). -/
theorem E1_N3_five (hN : j + 2 * i + 1 = 5) :
    (JJ k j (i + 1)).Adj (cv (by omega) (-(i : ℤ) - 1)) (cv (by omega) ((j : ℤ) + i - 2)) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := i) ⟨(k : ℤ) - i - 1, false, k - j - 2 * i - 1⟩
    [⟨(j : ℤ) + i, false, 2⟩, ⟨1 - (i : ℤ), false, 2⟩, ⟨2 - (i : ℤ), true, 1⟩]
    (-(i : ℤ)) (-(i : ℤ) - 1) ((j : ℤ) + i - 2) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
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
  and_true, Blk.last, Blk.val, Bool.false_eq_true, ↓reduceIte]; try constructorm* _ ∧ _)) <;> exact adjCl hk2 (by omega) (by omega) H (by unfold Cl; omega)

/-- (E1), `L' y_{N-2}`: `Y⁻, N-1, 2, 0, 1, ↑[3, N-2]`. -/
theorem E1_N2 :
    (JJ k j (i + 1)).Adj (cv (by omega) (-(i : ℤ) - 1)) (cv (by omega) ((j : ℤ) + i - 1)) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := i) ⟨(k : ℤ) - i - 1, false, k - j - 2 * i - 1⟩
    [⟨(j : ℤ) + i, true, 1⟩, ⟨2 - (i : ℤ), true, 1⟩, ⟨-(i : ℤ), true, 2⟩,
      ⟨3 - (i : ℤ), true, j + 2 * i - 3⟩]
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
  and_true, Blk.last, Blk.val, Bool.false_eq_true, ↓reduceIte]; try constructorm* _ ∧ _)) <;> exact adjCl hk2 (by omega) (by omega) H (by unfold Cl; omega)

/-- **(E1)**, `L' y_q` for `1 ≤ q ≤ N-2`. -/
theorem E1 {q : ℕ} (hq1 : 1 ≤ q) (hqN : q + 2 ≤ j + 2 * i + 1) :
    (JJ k j (i + 1)).Adj (cv (by omega) (-(i : ℤ) - 1)) (cv (by omega) ((q : ℤ) - i)) := by
  rcases (by omega : q = 1 ∨ (2 ≤ q ∧ q + 4 ≤ j + 2 * i + 1) ∨ q + 3 = j + 2 * i + 1 ∨
      q + 2 = j + 2 * i + 1) with h | h | h | h
  · have := E1_one hk5 hj2 hje hi hY H
    rwa [show (1 : ℤ) - i = (q : ℤ) - i by omega] at this
  · exact E1_mid hk5 hj2 hje hi hY H h.1 h.2
  · rcases (by omega : 7 ≤ j + 2 * i + 1 ∨ j + 2 * i + 1 = 5) with h' | h'
    · have := E1_N3 hk5 hj2 hje hi hY H h'
      rwa [show (j : ℤ) + i - 2 = (q : ℤ) - i by omega] at this
    · have := E1_N3_five hk5 hj2 hje hi hY H h'
      rwa [show (j : ℤ) + i - 2 = (q : ℤ) - i by omega] at this
  · have := E1_N2 hk5 hj2 hje hi hY H
    rwa [show (j : ℤ) + i - 1 = (q : ℤ) - i by omega] at this

/-- **(E2)**, `y_1 y_{N-1}`: `1, ↑[3, N-2], 2, 0, Y⁻, N-1`. -/
theorem E2 :
    (JJ k j (i + 1)).Adj (cv (by omega) (1 - (i : ℤ))) (cv (by omega) ((j : ℤ) + i)) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := i) ⟨1 - (i : ℤ), true, 1⟩
    [⟨3 - (i : ℤ), true, j + 2 * i - 3⟩, ⟨2 - (i : ℤ), true, 1⟩, ⟨-(i : ℤ), true, 1⟩,
      ⟨(k : ℤ) - i - 1, false, k - j - 2 * i - 1⟩, ⟨(j : ℤ) + i, true, 1⟩]
    (-(i : ℤ)) (1 - (i : ℤ)) ((j : ℤ) + i) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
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
  and_true, Blk.last, Blk.val, Bool.false_eq_true, ↓reduceIte]; try constructorm* _ ∧ _)) <;> exact adjCl hk2 (by omega) (by omega) H (by unfold Cl; omega)

/-- **(E3)**, `y_1 y_{N-2}`: `↑[1, N-3], 0, Y⁻, N-1, N-2`. -/
theorem E3 :
    (JJ k j (i + 1)).Adj (cv (by omega) (1 - (i : ℤ))) (cv (by omega) ((j : ℤ) + i - 1)) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := i) ⟨1 - (i : ℤ), true, j + 2 * i - 2⟩
    [⟨-(i : ℤ), true, 1⟩, ⟨(k : ℤ) - i - 1, false, k - j - 2 * i - 1⟩, ⟨(j : ℤ) + i, false, 2⟩]
    (-(i : ℤ)) (1 - (i : ℤ)) ((j : ℤ) + i - 1) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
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
  and_true, Blk.last, Blk.val, Bool.false_eq_true, ↓reduceIte]; try constructorm* _ ∧ _)) <;> exact adjCl hk2 (by omega) (by omega) H (by unfold Cl; omega)

end StepE

section StepK

variable (hk5 : 5 ≤ k) {j g : ℕ} (hg2 : 2 ≤ g) (hj : j = 2 * g) (hjh : 2 * j + 1 ≤ k)
  (H : HoldsHub k j g (by omega))

include hk5 hg2 hj hjh H

section K3

variable (hY : 2 * j + 2 ≤ k)
include hY

theorem K3a :
    (JJ k j (g + 1)).Adj (cv (by omega) (-(g : ℤ) - 1)) (cv (by omega) ((j : ℤ) + g - 1)) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := g) ⟨(k : ℤ) - g - 1, false, k - 4 * g⟩
    [⟨(g : ℤ), true, j - 1⟩, ⟨-(g : ℤ), true, 2 * g⟩, ⟨(j : ℤ) + g - 1, true, 1⟩]
    (-(g : ℤ)) (-(g : ℤ) - 1) ((j : ℤ) + g - 1) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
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
  and_true, Blk.last, Blk.val, Bool.false_eq_true, ↓reduceIte]; try constructorm* _ ∧ _)) <;> exact adjHub hk2 H (by unfold HubP BicP; omega)

theorem K3b {w : ℤ} (h0 : (g : ℤ) + 2 ≤ w) (h1 : w ≤ (j : ℤ) + g - 2) (pw : (w - g) % 2 = 0) :
    (JJ k j (g + 1)).Adj (cv (by omega) (-(g : ℤ) - 1)) (cv (by omega) w) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := g) ⟨(k : ℤ) - g - 1, false, ((k : ℤ) - g - 1 - w).toNat⟩
    [⟨(g : ℤ) - 1, false, 2 * g⟩, ⟨(g : ℤ), true, (w - g + 1).toNat⟩]
    (-(g : ℤ)) (-(g : ℤ) - 1) w (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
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
  and_true, Blk.last, Blk.val, Bool.false_eq_true, ↓reduceIte]; try constructorm* _ ∧ _)) <;> exact adjHub hk2 H (by unfold HubP BicP; omega)

theorem K3c {w : ℤ} (h0 : (g : ℤ) + 1 ≤ w) (h1 : w ≤ (j : ℤ) + g - 3) (pw : (w - g) % 2 = 1) :
    (JJ k j (g + 1)).Adj (cv (by omega) (-(g : ℤ) - 1)) (cv (by omega) w) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := g) ⟨(k : ℤ) - g - 1, false, ((k : ℤ) - g - 1 - w).toNat⟩
    [⟨-(g : ℤ), true, (w + g + 1).toNat⟩]
    (-(g : ℤ)) (-(g : ℤ) - 1) w (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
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
  and_true, Blk.last, Blk.val, Bool.false_eq_true, ↓reduceIte]; try constructorm* _ ∧ _)) <;> exact adjHub hk2 H (by unfold HubP BicP; omega)

theorem K3d {w : ℤ} (h0 : 2 - (g : ℤ) ≤ w) (h1 : w ≤ (g : ℤ) - 2) (pw : (w + g) % 2 = 0) :
    (JJ k j (g + 1)).Adj (cv (by omega) (-(g : ℤ) - 1)) (cv (by omega) w) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := g) ⟨(k : ℤ) - g - 1, false, k - 2 * g - 1⟩
    [⟨(g : ℤ), false, ((g : ℤ) - w).toNat⟩, ⟨-(g : ℤ), true, (w + g + 1).toNat⟩]
    (-(g : ℤ)) (-(g : ℤ) - 1) w (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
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
  and_true, Blk.last, Blk.val, Bool.false_eq_true, ↓reduceIte]; try constructorm* _ ∧ _)) <;> exact adjHub hk2 H (by unfold HubP BicP; omega)

theorem K3e {w : ℤ} (h0 : 1 - (g : ℤ) ≤ w) (h1 : w ≤ (g : ℤ) - 1) (pw : (w + g) % 2 = 1) :
    (JJ k j (g + 1)).Adj (cv (by omega) (-(g : ℤ) - 1)) (cv (by omega) w) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := g) ⟨(k : ℤ) - g - 1, false, k - 2 * g - 1⟩
    [⟨(g : ℤ), true, 1⟩, ⟨-(g : ℤ), true, (w + g).toNat⟩, ⟨(g : ℤ) - 1, false, ((g : ℤ) - w).toNat⟩]
    (-(g : ℤ)) (-(g : ℤ) - 1) w (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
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
  and_true, Blk.last, Blk.val, Bool.false_eq_true, ↓reduceIte]; try constructorm* _ ∧ _)) <;> exact adjHub hk2 H (by unfold HubP BicP; omega)

theorem K3f :
    (JJ k j (g + 1)).Adj (cv (by omega) (-(g : ℤ) - 1)) (cv (by omega) (g : ℤ)) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := g) ⟨(k : ℤ) - g - 1, false, k - 2 * g - 1⟩
    [⟨(g : ℤ) - 3, false, 2 * g - 2⟩, ⟨(g : ℤ) - 1, false, 2⟩, ⟨(g : ℤ), true, 1⟩]
    (-(g : ℤ)) (-(g : ℤ) - 1) (g : ℤ) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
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
  and_true, Blk.last, Blk.val, Bool.false_eq_true, ↓reduceIte]; try constructorm* _ ∧ _)) <;> exact adjHub hk2 H (by unfold HubP BicP; omega)

/-- **(K3)**: `δ' v` for every `v ∈ [-g, j+g-1]`. -/
theorem K3 {v : ℤ} (h0 : -(g : ℤ) ≤ v) (h1 : v ≤ (j : ℤ) + g - 1) :
    (JJ k j (g + 1)).Adj (cv (by omega) (-(g : ℤ) - 1)) (cv (by omega) v) := by
  have hk2 : 2 ≤ k := by omega
  rcases (by omega : v = -(g : ℤ) ∨ v = (g : ℤ) ∨ v = (j : ℤ) + g - 1 ∨
      ((g : ℤ) + 2 ≤ v ∧ v ≤ (j : ℤ) + g - 2 ∧ (v - g) % 2 = 0) ∨
      ((g : ℤ) + 1 ≤ v ∧ v ≤ (j : ℤ) + g - 3 ∧ (v - g) % 2 = 1) ∨
      (2 - (g : ℤ) ≤ v ∧ v ≤ (g : ℤ) - 2 ∧ (v + g) % 2 = 0) ∨
      (1 - (g : ℤ) ≤ v ∧ v ≤ (g : ℤ) - 1 ∧ (v + g) % 2 = 1)) with h | h | h | h | h | h | h
  · exact JJ_cyc' hk2 j (g + 1) (Or.inl (by omega))
  · rw [h]; exact K3f hk5 hg2 hj hjh H hY
  · rw [h]; exact K3a hk5 hg2 hj hjh H hY
  · exact K3b hk5 hg2 hj hjh H hY h.1 h.2.1 h.2.2
  · exact K3c hk5 hg2 hj hjh H hY h.1 h.2.1 h.2.2
  · exact K3d hk5 hg2 hj hjh H hY h.1 h.2.1 h.2.2
  · exact K3e hk5 hg2 hj hjh H hY h.1 h.2.1 h.2.2

end K3

end StepK

end Wk

end Cycbp

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {k : ℕ}

/-- `KE`: every pair of the window `[-i, j+i+1]` except `c_{-i} c_{j+i}`. -/
def KEP (j i : ℕ) (x y : ℤ) : Prop :=
  -(i : ℤ) ≤ x ∧ x ≤ j + i + 1 ∧ -(i : ℤ) ≤ y ∧ y ≤ j + i + 1 ∧ x ≠ y ∧
  ¬ (x = -i ∧ y = j + i) ∧ ¬ (y = -i ∧ x = j + i)

def HoldsKE (k j i r : ℕ) (hk : 0 < k) : Prop :=
  ∀ x y, KEP j i x y → (JJ k j r).Adj (cv hk x) (cv hk y)

/-- **Terminal step TE1.** `Cl(i)` with `|Y_i| = 1` gives `KE` after round `i + 1`. -/
theorem stepE_last (hk5 : 5 ≤ k) {j i : ℕ} (hj2 : 2 ≤ j) (hje : j % 2 = 0) (hi : 1 ≤ i)
    (hY : j + 2 * i + 2 = k) (H : HoldsCl k j i (by omega)) :
    HoldsKE k j i (i + 1) (by omega) := by
  have hk2 : 2 ≤ k := by omega
  have hk : 0 < k := by omega
  have hjk : j < k := by omega
  have hu : cv hk ((j : ℤ) + i + 1) = cv hk (-(i : ℤ) - 1) := cv_congr hk (by omega)
  have hL : ∀ y : ℤ, -(i : ℤ) ≤ y → y ≤ (j : ℤ) + i →
      (JJ k j (i + 1)).Adj (cv hk (-(i : ℤ) - 1)) (cv hk y) := by
    intro y h0 h1
    rcases (by omega : y = -(i : ℤ) ∨ y = (j : ℤ) + i ∨
        (1 - (i : ℤ) ≤ y ∧ y ≤ (j : ℤ) + i - 1)) with h | h | h
    · exact JJ_cyc' hk2 j (i + 1) (Or.inl (by omega))
    · exact JJ_cyc' hk2 j (i + 1) (Or.inr (Or.inr (Or.inr (by omega))))
    · have := Wk.E1 hk5 hj2 hje hi hY.le H (q := (y + i).toNat) (by omega) (by omega)
      rwa [show ((y + i).toNat : ℤ) - i = y by omega] at this
  have hIn : ∀ x y : ℤ, -(i : ℤ) ≤ x → x ≤ (j : ℤ) + i → -(i : ℤ) ≤ y → y ≤ (j : ℤ) + i → x ≠ y →
      ¬ (x = -(i : ℤ) ∧ y = (j : ℤ) + i) → ¬ (y = -(i : ℤ) ∧ x = (j : ℤ) + i) →
      (JJ k j (i + 1)).Adj (cv hk x) (cv hk y) := by
    intro x y hx0 hx1 hy0 hy1 hxy n1 n2
    by_cases hc : Cl j i x y
    · exact JJ_mono (H x y hc)
    unfold Cl at hc
    rcases (by omega : (x = -(i : ℤ) ∧ y = (j : ℤ) + i - 1) ∨ (y = -(i : ℤ) ∧ x = (j : ℤ) + i - 1) ∨
        (x = 1 - (i : ℤ) ∧ y = (j : ℤ) + i) ∨ (y = 1 - (i : ℤ) ∧ x = (j : ℤ) + i) ∨
        (x = 1 - (i : ℤ) ∧ y = (j : ℤ) + i - 1) ∨ (y = 1 - (i : ℤ) ∧ x = (j : ℤ) + i - 1)) with
      h | h | h | h | h | h
    · rw [h.1, h.2]
      exact (JJ_sig' hk2 hjk (i + 1) (Wk.E2 hk5 hj2 hje hi hY.le H) (by ring) (by ring)).symm
    · rw [h.1, h.2]
      exact JJ_sig' hk2 hjk (i + 1) (Wk.E2 hk5 hj2 hje hi hY.le H) (by ring) (by ring)
    · rw [h.1, h.2]; exact Wk.E2 hk5 hj2 hje hi hY.le H
    · rw [h.1, h.2]; exact (Wk.E2 hk5 hj2 hje hi hY.le H).symm
    · rw [h.1, h.2]; exact Wk.E3 hk5 hj2 hje hi hY.le H
    · rw [h.1, h.2]; exact (Wk.E3 hk5 hj2 hje hi hY.le H).symm
  intro x y hC
  unfold KEP at hC
  rcases (by omega : x = (j : ℤ) + i + 1 ∨ (-(i : ℤ) ≤ x ∧ x ≤ (j : ℤ) + i)) with hx | hx <;>
  rcases (by omega : y = (j : ℤ) + i + 1 ∨ (-(i : ℤ) ≤ y ∧ y ≤ (j : ℤ) + i)) with hy | hy
  · omega
  · rw [hx, hu]; exact hL y hy.1 hy.2
  · rw [hy, hu]; exact (hL x hx.1 hx.2).symm
  · exact hIn x y hx.1 hx.2 hy.1 hy.2 (by omega) (by omega) (by omega)

/-- **Terminal step TE2.** From `KE` in `J_r` (`j + 2i + 2 = k`), `J_{r+1}` is complete: the path
`c_{-i}, …, c_{j+i-1}, u, c_{j+i}` certifies the missing pair. -/
theorem stepKE (hk5 : 5 ≤ k) {j i r : ℕ} (hY : j + 2 * i + 2 = k)
    (H : HoldsKE k j i r (by omega)) : JJ k j (r + 1) = ⊤ := by
  have hk2 : 2 ≤ k := by omega
  have hk : 0 < k := by omega
  have L0 : (JJ k j (r + 1)).Adj (cv hk (-(i : ℤ))) (cv hk ((j : ℤ) + i)) := by
    refine JJ_blocks hk2 (i := r) ⟨-(i : ℤ), true, j + 2 * i⟩
      [⟨(j : ℤ) + i + 1, true, 1⟩, ⟨(j : ℤ) + i, true, 1⟩]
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
  and_true, Blk.last, Blk.val, Bool.false_eq_true, ↓reduceIte]; try constructorm* _ ∧ _))
    · exact H _ _ (by unfold KEP; omega)
    · exact JJ_cyc' hk2 j r (Or.inr (Or.inl (by omega)))
  ext u v
  simp only [top_adj]
  refine ⟨fun h => (JJ k j (r + 1)).ne_of_adj h, fun huv => ?_⟩
  obtain ⟨x, hx0, hx1, rfl⟩ := exists_cv hk u (-(i : ℤ))
  obtain ⟨y, hy0, hy1, rfl⟩ := exists_cv hk v (-(i : ℤ))
  have hxy : x ≠ y := fun e => huv (by rw [e])
  by_cases hl : KEP j i x y
  · exact JJ_mono (H x y hl)
  unfold KEP at hl
  rcases (by omega : (x = -(i : ℤ) ∧ y = (j : ℤ) + i) ∨ (y = -(i : ℤ) ∧ x = (j : ℤ) + i)) with h | h
  · rw [h.1, h.2]; exact L0
  · rw [h.1, h.2]; exact L0.symm

/-- **Step K with `|Y_g| = 1`** (`k = 2j + 2`): `KE` after round `g + 1`. -/
theorem stepK_last (hk5 : 5 ≤ k) {j g : ℕ} (hg2 : 2 ≤ g) (hj : j = 2 * g) (hk : k = 2 * j + 2)
    (H : HoldsHub k j g (by omega)) : HoldsKE k j g (g + 1) (by omega) := by
  have hk2 : 2 ≤ k := by omega
  have hk0 : 0 < k := by omega
  have hjh : 2 * j + 1 ≤ k := by omega
  have hu : cv hk0 ((j : ℤ) + g + 1) = cv hk0 (-(g : ℤ) - 1) := cv_congr hk0 (by omega)
  have hL : ∀ y : ℤ, -(g : ℤ) ≤ y → y ≤ (j : ℤ) + g →
      (JJ k j (g + 1)).Adj (cv hk0 (-(g : ℤ) - 1)) (cv hk0 y) := by
    intro y h0 h1
    rcases (by omega : y = (j : ℤ) + g ∨ y ≤ (j : ℤ) + g - 1) with h | h
    · exact JJ_cyc' hk2 j (g + 1) (Or.inr (Or.inr (Or.inr (by omega))))
    · exact Wk.K3 hk5 hg2 hj hjh H (by omega) h0 h
  intro x y hC
  unfold KEP at hC
  rcases (by omega : x = (j : ℤ) + g + 1 ∨ (-(g : ℤ) ≤ x ∧ x ≤ (j : ℤ) + g)) with hx | hx <;>
  rcases (by omega : y = (j : ℤ) + g + 1 ∨ (-(g : ℤ) ≤ y ∧ y ≤ (j : ℤ) + g)) with hy | hy
  · omega
  · rw [hx, hu]; exact hL y hy.1 hy.2
  · rw [hy, hu]; exact (hL x hx.1 hx.2).symm
  · exact K_arc hk5 hg2 hj hjh H hx.1 hx.2 hy.1 hy.2 (by omega) (by omega) (by omega)

/-- The chain of Cl's while at least three vertices are outside the arc. -/
theorem Cl_chain (hk5 : 5 ≤ k) {j : ℕ} (hj2 : 2 ≤ j) (hje : j % 2 = 0) {i₀ : ℕ} (hi : 1 ≤ i₀)
    (H : HoldsCl k j i₀ (by omega)) :
    ∀ t, j + 2 * (i₀ + t) + 1 ≤ k → HoldsCl k j (i₀ + t) (by omega) := by
  intro t
  induction t with
  | zero => intro _; exact H
  | succ t ih =>
    intro ht
    exact stepE hk5 hj2 hje (i := i₀ + t) (by omega) (by omega) (ih (by omega))

/-- From `Cl(i₀)` (`j`, `k` even, `j + 2 i₀ + 2 ≤ k`), `J(k,j)` is complete after `(k-j)/2 + 1`
rounds. -/
theorem Cl_finish_even (hk5 : 5 ≤ k) (hke : k % 2 = 0) {j : ℕ} (hj2 : 2 ≤ j) (hje : j % 2 = 0)
    {i₀ : ℕ} (hi : 1 ≤ i₀) (hroom : j + 2 * i₀ + 2 ≤ k) (H : HoldsCl k j i₀ (by omega)) :
    JJ k j ((k - j) / 2 + 1) = ⊤ := by
  have h := Cl_chain hk5 hj2 hje hi H ((k - j) / 2 - 1 - i₀) (by omega)
  rw [show i₀ + ((k - j) / 2 - 1 - i₀) = (k - j) / 2 - 1 by omega] at h
  have hKE := stepE_last hk5 hj2 hje (i := (k - j) / 2 - 1) (by omega) (by omega) h
  have := stepKE hk5 (by omega) hKE
  rwa [show (k - j) / 2 - 1 + 1 + 1 = (k - j) / 2 + 1 by omega] at this

/-- **Even chord theorem, `j = 2`.** -/
theorem chord_two_even (hk6 : 6 ≤ k) (hke : k % 2 = 0) : JJ k 2 ((k - 2) / 2 + 1) = ⊤ :=
  Cl_finish_even (by omega) hke (j := 2) le_rfl rfl (i₀ := 1) le_rfl (by omega)
    (Cl_one_two (by omega))

/-- **Even chord theorem, even `j ≥ 4`, `j < k/2`.** -/
theorem chord_mid_even (hk6 : 6 ≤ k) (hke : k % 2 = 0) {j : ℕ} (hj4 : 4 ≤ j) (hje : j % 2 = 0)
    (hjh : 2 * j + 2 ≤ k) : JJ k j ((k - j) / 2 + 1) = ⊤ := by
  have hk5 : 5 ≤ k := by omega
  have hB := Bip_chain hk5 (j := j) hj4 (by omega) (j / 2 - 2) (by omega)
  rw [show 1 + (j / 2 - 2) = j / 2 - 1 by omega] at hB
  have hH := stepP_hub hk5 (i := j / 2 - 1) (by omega) (by omega) (by omega) hB
  rw [show j / 2 - 1 + 1 = j / 2 by omega] at hH
  rcases (by omega : k = 2 * j + 2 ∨ 2 * j + 4 ≤ k) with hk | hk
  · have hKE := stepK_last hk5 (g := j / 2) (by omega) (by omega) hk hH
    have := stepKE hk5 (by omega) hKE
    rwa [show j / 2 + 1 + 1 = (k - j) / 2 + 1 by omega] at this
  · have hC := stepK_cl hk5 (g := j / 2) (by omega) (by omega) (by omega) hH (by omega)
    exact Cl_finish_even hk5 hke (by omega) hje (i₀ := j / 2 + 1) (by omega) (by omega) hC

/-- `DH`: every pair containing `x₀` or `x₁`, and every bichromatic pair of `A ∪ B` except
`c_i c_{i+2}` and `c_{-i} c_{3i+2}`. -/
def DHP (i : ℕ) (x y : ℤ) : Prop :=
  -(i : ℤ) ≤ x ∧ x ≤ 3 * i + 3 ∧ -(i : ℤ) ≤ y ∧ y ≤ 3 * i + 3 ∧ x ≠ y ∧
  (x = i + 1 ∨ x = 3 * i + 3 ∨ y = i + 1 ∨ y = 3 * i + 3 ∨
    (((x ≤ i ∧ y ≤ i) ∨ ((i : ℤ) + 2 ≤ x ∧ (i : ℤ) + 2 ≤ y)) ∧ (x + y) % 2 = 1) ∨
    (((x ≤ i ∧ (i : ℤ) + 2 ≤ y) ∨ ((i : ℤ) + 2 ≤ x ∧ y ≤ i)) ∧ (x + y) % 2 = 0 ∧
      ¬ (x = i ∧ y = (i : ℤ) + 2) ∧ ¬ (y = i ∧ x = (i : ℤ) + 2) ∧
      ¬ (x = -i ∧ y = 3 * (i : ℤ) + 2) ∧ ¬ (y = -i ∧ x = 3 * (i : ℤ) + 2)))

def HoldsDH (k j i r : ℕ) (hk : 0 < k) : Prop :=
  ∀ x y, DHP i x y → (JJ k j r).Adj (cv hk x) (cv hk y)

/-- **Step P with `|X_i| = |Y_i| = 1`** (`j = 2i + 2`, `k = 2j`): `DH` after round `i + 1`. -/
theorem stepP_dh (hk5 : 5 ≤ k) {j i : ℕ} (hi : 1 ≤ i) (hXe : 2 * i + 2 = j) (hjk : 2 * j = k)
    (H : HoldsBip k j i (by omega)) : HoldsDH k j i (i + 1) (by omega) := by
  have hX : 2 * i + 2 ≤ j := hXe.le
  have hjh : 2 * j ≤ k := hjk.le
  have hk2 : 2 ≤ k := by omega
  have hk0 : 0 < k := by omega
  have hu : cv hk0 (3 * (i : ℤ) + 3) = cv hk0 (-(i : ℤ) - 1) := cv_congr hk0 (by omega)
  have hZ : ∀ y : ℤ, Wm j i y → ZE j i y ∨ ZE j i ((j : ℤ) - y) := by
    intro y hy; unfold Wm at hy; unfold ZE; omega
  have hg : ∀ y : ℤ, Wm j i y →
      (JJ k j (i + 1)).Adj (cv hk0 ((i : ℤ) + 1)) (cv hk0 y) := by
    intro y hy
    rcases hZ y hy with hz | hz
    · exact Wk.P1 hk5 hi hX hjh H hz
    · have := Wk.P1' hk5 hi hX hjh H hz
      rwa [show (j : ℤ) - i - 1 = (i : ℤ) + 1 by omega] at this
  have hd : ∀ y : ℤ, Wm j i y →
      (JJ k j (i + 1)).Adj (cv hk0 (3 * (i : ℤ) + 3)) (cv hk0 y) := by
    intro y hy
    rcases hZ y hy with hz | hz
    · rw [hu]; exact Wk.P2 hk5 hi hX hjh H hz
    · have := Wk.P2' hk5 hi hX hjh H hz
      rwa [show (j : ℤ) + i + 1 = 3 * (i : ℤ) + 3 by omega] at this
  have hgd : (JJ k j (i + 1)).Adj (cv hk0 ((i : ℤ) + 1)) (cv hk0 (3 * (i : ℤ) + 3)) := by
    have := Wk.P3 hk5 hi hX hjh H
    rwa [show (j : ℤ) + i + 1 = 3 * (i : ℤ) + 3 by omega] at this
  have hW : ∀ z : ℤ, -(i : ℤ) ≤ z → z ≤ 3 * (i : ℤ) + 3 →
      z = (i : ℤ) + 1 ∨ z = 3 * (i : ℤ) + 3 ∨ Wm j i z := by
    intro z h0 h1; unfold Wm; omega
  intro x y hD
  unfold DHP at hD
  obtain ⟨hx0, hx1, hy0, hy1, hxy, hD⟩ := hD
  rcases hW x hx0 hx1 with hx | hx | hx <;> rcases hW y hy0 hy1 with hy | hy | hy
  · omega
  · rw [hx, hy]; exact hgd
  · rw [hx]; exact hg y hy
  · rw [hx, hy]; exact hgd.symm
  · omega
  · rw [hx]; exact hd y hy
  · rw [hy]; exact (hg x hx).symm
  · rw [hy]; exact (hd x hx).symm
  · have hx' := hx
    have hy' := hy
    unfold Wm at hx' hy'
    exact Wk.P_inner hk5 hi hX hjh H hx hy (by unfold BicP; omega) (by unfold Gap; omega)

theorem adjDH (hk2 : 2 ≤ k) {j i r : ℕ} (H : HoldsDH k j i r (by omega))
    {x y : ℤ} (h : DHP i x y ∨ y = x + 1 ∨ x = y + 1 ∨ y = x + 1 - k ∨ x = y + 1 - k) :
    (JJ k j r).Adj (cv (by omega) x) (cv (by omega) y) := by
  rcases h with h | h | h | h | h
  · exact H x y h
  · exact JJ_cyc' hk2 j r (Or.inl h)
  · exact JJ_cyc' hk2 j r (Or.inr (Or.inl h))
  · exact JJ_cyc' hk2 j r (Or.inr (Or.inr (Or.inl h)))
  · exact JJ_cyc' hk2 j r (Or.inr (Or.inr (Or.inr h)))

section StepD

variable (hk5 : 5 ≤ k) {j i r : ℕ} (hi : 1 ≤ i) (hj : j = 2 * i + 2) (hjk : k = 4 * i + 4)
  (H : HoldsDH k j i r (by omega))

include hk5 hi hj hjk H

/-- (TD), `z_{N-1} z_N`: `↓[N-1, 0], x₁, ↓[2N-1, N+1], x₀, N`. -/
theorem D1 : (JJ k j (r + 1)).Adj (cv (by omega) (i : ℤ)) (cv (by omega) ((i : ℤ) + 2)) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := r) ⟨(i : ℤ), false, 2 * i + 1⟩
    [⟨3 * (i : ℤ) + 3, false, 2 * i + 1⟩, ⟨(i : ℤ) + 1, true, 2⟩]
    (-(i : ℤ)) (i : ℤ) ((i : ℤ) + 2) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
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
  and_true, Blk.last, Blk.val, Bool.false_eq_true, ↓reduceIte]; try constructorm* _ ∧ _)) <;> exact adjDH hk2 H (by unfold DHP; omega)

/-- (TD), `z_{2N-1} z_0`: `↓[2N-1, N], x₀, ↓[N-1, 1], x₁, 0`. -/
theorem D2 :
    (JJ k j (r + 1)).Adj (cv (by omega) (3 * (i : ℤ) + 2)) (cv (by omega) (-(i : ℤ))) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := r) ⟨3 * (i : ℤ) + 2, false, 4 * i + 2⟩
    [⟨3 * (i : ℤ) + 3, true, 1⟩, ⟨-(i : ℤ), true, 1⟩]
    (-(i : ℤ)) (3 * (i : ℤ) + 2) (-(i : ℤ)) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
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
  and_true, Blk.last, Blk.val, Bool.false_eq_true, ↓reduceIte]; try constructorm* _ ∧ _)) <;> exact adjDH hk2 H (by unfold DHP; omega)

/-- (TD), `z_p z_q`, `p < q ≤ N-1` both even:
`↓[p, 0], x₁, ↓[2N-1, N], x₀, ↑[p+1, q-1], ↓[N-1, q]`. -/
theorem D3 {a b : ℤ} (h0 : -(i : ℤ) ≤ a) (h1 : a < b) (h2 : b ≤ i) (pa : (a + i) % 2 = 0)
    (pb : (b + i) % 2 = 0) : (JJ k j (r + 1)).Adj (cv (by omega) a) (cv (by omega) b) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := r) ⟨a, false, (a + i + 1).toNat⟩
    [⟨3 * (i : ℤ) + 3, false, 2 * i + 3⟩, ⟨a + 1, true, (b - a - 1).toNat⟩,
      ⟨(i : ℤ), false, ((i : ℤ) - b + 1).toNat⟩]
    (-(i : ℤ)) a b (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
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
  implies_true, true_or, or_true] <;> omega))) ?_ (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega))) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega)))
  ((simp only [List.isChain_cons_cons, List.isChain_singleton,
  and_true, Blk.last, Blk.val, Bool.false_eq_true, ↓reduceIte]; try constructorm* _ ∧ _)) <;> exact adjDH hk2 H (by unfold DHP; omega)

/-- (TD), `z_p z_q`, `p < q ≤ N-1` both odd:
`↑[p, q-1], ↓[2N-1, N], x₀, ↑[0, p-1], x₁, ↓[N-1, q]`. -/
theorem D4 {a b : ℤ} (h0 : -(i : ℤ) ≤ a) (h1 : a < b) (h2 : b ≤ i) (pa : (a + i) % 2 = 1)
    (pb : (b + i) % 2 = 1) : (JJ k j (r + 1)).Adj (cv (by omega) a) (cv (by omega) b) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := r) ⟨a, true, (b - a).toNat⟩
    [⟨3 * (i : ℤ) + 2, false, 2 * i + 2⟩, ⟨-(i : ℤ), true, (a + i).toNat⟩,
      ⟨3 * (i : ℤ) + 3, true, 1⟩, ⟨(i : ℤ), false, ((i : ℤ) - b + 1).toNat⟩]
    (-(i : ℤ)) a b (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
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
  implies_true, true_or, or_true] <;> omega))) ?_ (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega))) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega)))
  ((simp only [List.isChain_cons_cons, List.isChain_singleton,
  and_true, Blk.last, Blk.val, Bool.false_eq_true, ↓reduceIte]; try constructorm* _ ∧ _)) <;> exact adjDH hk2 H (by unfold DHP; omega)

/-- (TD), `z_p z_q`, `1 ≤ p ≤ N-1 < q` both even:
`↑[p, N-1], x₀, ↑[N, q-1], ↑[0, p-1], x₁, ↓[2N-1, q]`. -/
theorem D5a {a b : ℤ} (h0 : 1 - (i : ℤ) ≤ a) (h1 : a ≤ i) (h2 : (i : ℤ) + 3 ≤ b)
    (h3 : b ≤ 3 * (i : ℤ) + 1) (pa : (a + i) % 2 = 0) (pb : (b + i) % 2 = 1) :
    (JJ k j (r + 1)).Adj (cv (by omega) a) (cv (by omega) b) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := r) ⟨a, true, (b - a).toNat⟩
    [⟨-(i : ℤ), true, (a + i).toNat⟩, ⟨3 * (i : ℤ) + 3, true, 1⟩,
      ⟨3 * (i : ℤ) + 2, false, (3 * (i : ℤ) + 3 - b).toNat⟩]
    (-(i : ℤ)) a b (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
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
  implies_true, true_or, or_true] <;> omega))) ?_ (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega))) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega)))
  ((simp only [List.isChain_cons_cons, List.isChain_singleton,
  and_true, Blk.last, Blk.val, Bool.false_eq_true, ↓reduceIte]; try constructorm* _ ∧ _)) <;> exact adjDH hk2 H (by unfold DHP; omega)

/-- (TD), `z_0 z_q`, `N-1 < q` even: `↑[0, N-1], x₀, ↑[N, q-1], x₁, ↓[2N-1, q]`. -/
theorem D5b {b : ℤ} (h2 : (i : ℤ) + 3 ≤ b) (h3 : b ≤ 3 * (i : ℤ) + 1) (pb : (b + i) % 2 = 1) :
    (JJ k j (r + 1)).Adj (cv (by omega) (-(i : ℤ))) (cv (by omega) b) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := r) ⟨-(i : ℤ), true, (b + i).toNat⟩
    [⟨3 * (i : ℤ) + 3, false, (3 * (i : ℤ) + 4 - b).toNat⟩]
    (-(i : ℤ)) (-(i : ℤ)) b (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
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
  implies_true, true_or, or_true] <;> omega))) ?_ (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega)))
    (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega)))
  ((simp only [List.isChain_cons_cons, List.isChain_singleton,
  and_true, Blk.last, Blk.val, Bool.false_eq_true, ↓reduceIte]; try constructorm* _ ∧ _)) <;> exact adjDH hk2 H (by unfold DHP; omega)

/-- **Terminal step TD.** From `DH` in `J_r`, `J_{r+1}` is complete. -/
theorem stepD : JJ k j (r + 1) = ⊤ := by
  have hk2 : 2 ≤ k := by omega
  have hk : 0 < k := by omega
  have hjk' : j < k := by omega
  -- both in A, equal colour
  have hA : ∀ x y : ℤ, -(i : ℤ) ≤ x → x < y → y ≤ i → (x + y) % 2 = 0 →
      (JJ k j (r + 1)).Adj (cv hk x) (cv hk y) := by
    intro x y h0 h1 h2 hp
    rcases Int.emod_two_eq_zero_or_one (x + i) with h | h
    · exact D3 hk5 hi hj hjk H h0 h1 h2 h (by omega)
    · exact D4 hk5 hi hj hjk H h0 h1 h2 h (by omega)
  -- across, equal colour, the index in A even
  have hC : ∀ x y : ℤ, -(i : ℤ) ≤ x → x ≤ i → (i : ℤ) + 2 ≤ y → y ≤ 3 * (i : ℤ) + 2 →
      (x + y) % 2 = 1 → (x + i) % 2 = 0 → (JJ k j (r + 1)).Adj (cv hk x) (cv hk y) := by
    intro x y h0 h1 h2 h3 hp he
    rcases (by omega : x = -(i : ℤ) ∨ 1 - (i : ℤ) ≤ x) with hx | hx
    · rw [hx]; exact D5b hk5 hi hj hjk H (by omega) (by omega) (by omega)
    · exact D5a hk5 hi hj hjk H hx h1 (by omega) (by omega) he (by omega)
  have main : ∀ x y : ℤ, -(i : ℤ) ≤ x → x < y → y ≤ 3 * (i : ℤ) + 3 →
      (JJ k j (r + 1)).Adj (cv hk x) (cv hk y) := by
    intro x y hx0 hlt hy1
    by_cases hl : DHP i x y
    · exact JJ_mono (H x y hl)
    unfold DHP at hl
    rcases (by omega : (y ≤ i ∧ (x + y) % 2 = 0) ∨ ((i : ℤ) + 2 ≤ x ∧ (x + y) % 2 = 0) ∨
        (x = i ∧ y = (i : ℤ) + 2) ∨ (x = -(i : ℤ) ∧ y = 3 * (i : ℤ) + 2) ∨
        (x ≤ i ∧ (i : ℤ) + 2 ≤ y ∧ y ≤ 3 * (i : ℤ) + 2 ∧ (x + y) % 2 = 1)) with h | h | h | h | h
    · exact hA x y hx0 hlt h.1 h.2
    · -- both in B: by σ from A
      have := hA ((j : ℤ) - y) ((j : ℤ) - x) (by omega) (by omega) (by omega) (by omega)
      exact (JJ_sig' hk2 hjk' (r + 1) this (by ring) (by ring)).symm
    · rw [h.1, h.2]; exact D1 hk5 hi hj hjk H
    · rw [h.1, h.2]; exact (D2 hk5 hi hj hjk H).symm
    · rcases Int.emod_two_eq_zero_or_one (x + i) with he | ho
      · exact hC x y hx0 h.1 h.2.1 h.2.2.1 h.2.2.2 he
      · have := hC ((j : ℤ) - y) ((j : ℤ) - x) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega)
        exact (JJ_sig' hk2 hjk' (r + 1) this (by ring) (by ring)).symm
  ext u v
  simp only [top_adj]
  refine ⟨fun h => (JJ k j (r + 1)).ne_of_adj h, fun huv => ?_⟩
  obtain ⟨x, hx0, hx1, rfl⟩ := exists_cv hk u (-(i : ℤ))
  obtain ⟨y, hy0, hy1, rfl⟩ := exists_cv hk v (-(i : ℤ))
  have hxy : x ≠ y := fun e => huv (by rw [e])
  rcases (by omega : x < y ∨ y < x) with hlt | hlt
  · exact main x y hx0 hlt (by omega)
  · exact (main y x hy0 hlt (by omega)).symm

end StepD

/-- **Even chord theorem, `j = k/2` even.** -/
theorem chord_half (hk6 : 6 ≤ k) {j : ℕ} (hj4 : 4 ≤ j) (hje : j % 2 = 0) (hjk : 2 * j = k) :
    JJ k j (j / 2 + 1) = ⊤ := by
  have hk5 : 5 ≤ k := by omega
  have hB := Wk.Bip_chain hk5 (j := j) hj4 hjk.le (j / 2 - 2) (by omega)
  rw [show 1 + (j / 2 - 2) = j / 2 - 1 by omega] at hB
  have hD := stepP_dh hk5 (i := j / 2 - 1) (by omega) (by omega) hjk hB
  have := stepD hk5 (i := j / 2 - 1) (by omega) (by omega) (by omega) hD
  rwa [show j / 2 - 1 + 1 + 1 = j / 2 + 1 by omega] at this

end Cycbp

open Cycbp
open SimpleGraph
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable {k : ℕ}

/-- **Even chord theorem, even `j`** (Theorem E3(a)). For even `k ≥ 6` and even `2 ≤ j ≤ k/2`, the
graph after `(k-j)/2 + 1` rounds of the process on `J(k,j)` is complete. -/
theorem solution (hk6 : 6 ≤ k) (hke : k % 2 = 0) {j : ℕ} (hj2 : 2 ≤ j) (hje : j % 2 = 0)
    (hjh : 2 * j ≤ k) : JJ k j ((k - j) / 2 + 1) = ⊤ := by
  rcases (by omega : j = 2 ∨ (4 ≤ j ∧ 2 * j + 2 ≤ k) ∨ (4 ≤ j ∧ 2 * j = k)) with h | h | h
  · subst h; exact chord_two_even hk6 hke
  · exact chord_mid_even hk6 hke h.1 hje h.2
  · have := chord_half hk6 h.1 hje h.2
    rwa [show j / 2 + 1 = (k - j) / 2 + 1 by omega] at this
