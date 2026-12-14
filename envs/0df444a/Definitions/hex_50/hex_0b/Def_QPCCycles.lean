-- Prove2me | Definitions.hex_50.hex_0b.Def_QPCCycles
-- name    : QPCCycles
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-13T16:36:32.710376+00:00
-- url     : https://prove2.me/theorems/500ba5af-a9da-5ded-a992-7d7226f5c616
-- title:
--   Cyclic matrix pencils and ordered products
-- statement:
--   For a matrix pencil supported on a cycle, the first winding walks recover the trace of an ordered product. Mixed differences isolate the required coefficient, and norm bounds control contributions of longer walks independently of the size of the matrix entries.
-- source:
--   Jinzhao Wang, Undecidability of positive quantum capacity, manuscript, Theorem 1 (p. 1), Corollary 5 (p. 10) and Theorem 6 (p. 11). Supporting Lean modules include Positivity.Cycle, Positivity.CycleMarked, Positivity.CycleCoefficient, Positivity.CycleDifference, Positivity.Filter.

import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.List.FinRange
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Permutation
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Complex.BigOperators
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.NoncommRing
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Analysis.InnerProductSpace.PiL2

/- Positivity.Cycle -/
section
/-!
# Traces of products of single-edge adjacency matrices

Index an edge by its initial vertex in the positive cyclic order. Once a
walk traverses one edge forward, the next step cannot traverse that same
edge backward. Induction forces the complete remaining word. Transposing
the product accounts for the other orientation.
-/

noncomputable section
namespace CapacityPositivity.Cycle
open scoped Matrix Fin.NatCast

variable {n : ℕ} [NeZero n]

/-- The two oriented matrix units of edge `a`. -/
def adj (a : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.single a (a+1) 1 + Matrix.single (a+1) a 1

@[simp] theorem adj_transpose (a : Fin n) : (adj a)ᵀ = adj a := by
  rw [adj, Matrix.transpose_add, Matrix.transpose_single, Matrix.transpose_single, add_comm]

@[simp] theorem adj_conjTranspose (a : Fin n) : (adj a)ᴴ = adj a := by
  rw [adj, Matrix.conjTranspose_add, Matrix.conjTranspose_single, Matrix.conjTranspose_single,
    star_one, add_comm]

theorem adj_trace (hn : 3 ≤ n) (a : Fin n) : (adj a).trace = 0 := by
  have h : a + 1 ≠ a := by
    intro he
    have hz : (1 : Fin n) = 0 := add_left_cancel (he.trans (add_zero a).symm)
    have := congrArg Fin.val hz
    simp [Nat.mod_eq_of_lt (show 1 < n by omega)] at this
  rw [adj, Matrix.trace_add, Matrix.trace_single_eq_of_ne _ _ _ h.symm,
    Matrix.trace_single_eq_of_ne _ _ _ h, add_zero]

def word (w : List (Fin n)) : Matrix (Fin n) (Fin n) ℂ := (w.map adj).prod

@[simp] theorem word_nil : word ([] : List (Fin n)) = 1 := rfl

@[simp] theorem word_cons (a : Fin n) (w : List (Fin n)) :
    word (a :: w) = adj a * word w := rfl

theorem word_append (u v : List (Fin n)) : word (u ++ v) = word u * word v := by
  simp only [word, List.map_append, List.prod_append]

theorem word_reverse (u : List (Fin n)) : word u.reverse = (word u)ᵀ := by
  induction u with
  | nil => simp
  | cons a w ih => simp [word_append, ih]

/-- `k` consecutive edge labels, starting at `a` and advancing modulo `n`. -/
def run (a : Fin n) (k : ℕ) : List (Fin n) :=
  List.ofFn fun i : Fin k => a + (i.val : Fin n)

@[simp] theorem run_length (a : Fin n) (k : ℕ) : (run a k).length = k := List.length_ofFn
@[simp] theorem run_zero (a : Fin n) : run a 0 = [] := rfl

theorem run_succ (a : Fin n) (k : ℕ) : run a (k+1) = a :: run (a+1) k := by
  unfold run
  rw [List.ofFn_succ]
  simp only [Fin.val_zero, Nat.cast_zero, add_zero, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  congr 2
  funext i
  abel

theorem run_nodup (a : Fin n) {k : ℕ} (hk : k ≤ n) : (run a k).Nodup := by
  apply List.nodup_ofFn_ofInjective
  intro i j h
  have he := congrArg Fin.val (add_left_cancel h)
  simpa [Fin.val_natCast, Nat.mod_eq_of_lt (i.isLt.trans_le hk),
    Nat.mod_eq_of_lt (j.isLt.trans_le hk), Fin.ext_iff] using he

/-- The row reached after traversing edge `a` has only one permissible
continuation when edges cannot be reused. -/
theorem forward_entry (a : Fin n) (w : List (Fin n)) (hw : (a :: w).Nodup) (b : Fin n) :
    word w (a+1) b =
      if w = run (a+1) w.length ∧ a + 1 + (w.length : Fin n) = b then 1 else 0 := by
  induction w generalizing a with
  | nil => simp [Matrix.one_apply]
  | cons e w ih =>
    have h := List.nodup_cons.mp hw
    have ne : a + 1 ≠ e + 1 := fun he => h.1 (List.mem_cons.mpr
      (Or.inl (add_right_cancel he)))
    rw [word_cons, adj, Matrix.add_mul, Matrix.add_apply,
      Matrix.single_mul_apply_of_ne _ _ _ _ _ ne, add_zero, List.length_cons, run_succ]
    by_cases hstep : e = a + 1
    · subst e
      rw [Matrix.single_mul_apply_same, one_mul, ih _ h.2, Nat.cast_add, Nat.cast_one]
      simp only [List.cons.injEq, true_and]
      rw [show a + 1 + 1 + (w.length : Fin n) = a + 1 + ((w.length : Fin n) + 1) by abel]
    · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ (Ne.symm hstep)]
      simp [hstep]

private theorem finish (a : Fin n) (w : List (Fin n)) (hw : (a :: w).Nodup)
    (hn : w.length + 1 = n) :
    word w (a+1) a = if w = run (a+1) (n-1) then 1 else 0 := by
  have he : a + 1 + (w.length : Fin n) = a := by
    rw [add_assoc, add_comm (1 : Fin n), ← Nat.cast_succ, show w.length.succ = n from hn,
      Fin.natCast_self, add_zero]
  rw [forward_entry _ _ hw, show n-1 = w.length by omega]
  simp only [he, and_true]

/-- The exact closed-walk trace, with one indicator for each orientation.
The trace is independent of any subsequent identification of edge labels. -/
theorem trace_word (a : Fin n) (w : List (Fin n)) (hw : (a :: w).Nodup)
    (hn : w.length + 1 = n) :
    (word (a :: w)).trace =
      (if w = run (a+1) (n-1) then 1 else 0) +
      (if w.reverse = run (a+1) (n-1) then 1 else 0) := by
  have hr : (a :: w.reverse).Nodup := by simpa using hw
  have hb := finish a w.reverse hr (by rw [List.length_reverse, hn])
  rw [word_reverse, Matrix.transpose_apply] at hb
  rw [word_cons, adj, Matrix.add_mul, Matrix.trace_add, Matrix.trace_single_mul,
    Matrix.trace_single_mul, one_smul, one_smul, finish _ _ hw hn, hb]

private theorem reverse_ne {α : Type} (w : List α) (hd : w.Nodup) (h : 2 ≤ w.length) :
    w.reverse ≠ w := by
  cases w with
  | nil => simp at h
  | cons a w =>
    intro he
    have hn : w.reverse ≠ [] := by
      intro hw
      have hh := congrArg List.length hw
      simp at hh
      simp [hh] at h
    obtain ⟨b,v,hv⟩ := List.exists_cons_of_ne_nil hn
    rw [List.reverse_cons, hv, List.cons_append] at he
    apply (List.nodup_cons.mp hd).1
    rw [← (List.cons.inj he).2]
    simp

/-- For a simple cycle the two possible orientations are disjoint, so a
surviving trace has value exactly one. -/
theorem trace_simple (a : Fin n) (w : List (Fin n)) (hw : (a :: w).Nodup)
    (hn : w.length + 1 = n) (hs : 3 ≤ n) :
    (word (a :: w)).trace =
      if w = run (a+1) (n-1) ∨ w.reverse = run (a+1) (n-1) then 1 else 0 := by
  rw [trace_word _ _ hw hn]
  by_cases hu : w = run (a+1) (n-1)
  · have hr : w.reverse ≠ run (a+1) (n-1) := fun h =>
      reverse_ne w (List.nodup_cons.mp hw).2 (by omega) (h.trans hu.symm)
    rw [if_pos hu, if_neg hr, if_pos (Or.inl hu), add_zero]
  · simp [hu]

theorem trace_run (a : Fin n) (hn : 3 ≤ n) : (word (run a n)).trace = 1 := by
  have he : run a n = a :: run (a+1) (n-1) := by
    simpa only [show n-1+1 = n by omega] using run_succ a (n-1)
  have hd := run_nodup a (le_refl n)
  rw [he] at hd ⊢
  rw [trace_simple _ _ hd (by rw [run_length]; omega) hn, if_pos (Or.inl rfl)]

end CapacityPositivity.Cycle
end
end

/- Positivity.CycleMarked -/
section
/-!
# Marked edges in the two-sided cycle trace

Left multipliers appear in their given order between the marks. Right
multipliers appear in reverse order after the second mark. Adjacent marks
force one of these lists to vanish. Opposite marks on a square force each
list to have length one.
-/

noncomputable section
namespace CapacityPositivity.Cycle
open scoped Matrix

variable {n : ℕ} [NeZero n]

def marked (a b : Fin n) (l r : List (Fin n)) : Matrix (Fin n) (Fin n) ℂ :=
  adj a * word l * adj b * (word r)ᵀ

theorem marked_eq (a b : Fin n) (l r : List (Fin n)) :
    marked a b l r = word (a :: (l ++ b :: r.reverse)) := by
  simp only [marked, word_cons, word_append, word_reverse, Matrix.mul_assoc]

theorem trace_swap (a b : Fin n) (l r : List (Fin n)) :
    (marked a b l r).trace = (marked b a r.reverse l.reverse).trace := by
  rw [marked, marked, word_reverse, word_reverse, Matrix.transpose_transpose,
    Matrix.mul_assoc (adj a * word l), Matrix.mul_assoc (adj b * (word r)ᵀ),
    Matrix.trace_mul_comm]

omit [NeZero n] in
private theorem tail_reverse (b : Fin n) (l r : List (Fin n)) :
    (l ++ b :: r.reverse).reverse = r ++ b :: l.reverse := by simp

omit [NeZero n] in
private theorem first_iff (b : Fin n) (l r w : List (Fin n))
    (hd : (l ++ b :: r.reverse).Nodup) :
    l ++ b :: r.reverse = b :: w ↔ l = [] ∧ r = w.reverse := by
  cases l with
  | nil => simp [List.reverse_eq_iff]
  | cons a l =>
    have h : a ≠ b := by
      intro he
      apply (List.nodup_cons.mp hd).1
      simp [he]
    simp [h]

/-- When the first mark is followed by the second, either all left
multipliers or all right multipliers read the reverse of the forward run. -/
theorem trace_adjacent (a : Fin n) (l r : List (Fin n))
    (hd : (a :: (l ++ (a+1) :: r.reverse)).Nodup) (hl : l.length + r.length + 2 = n) :
    (marked a (a+1) l r).trace =
      (if l = [] ∧ r = (run (a+1+1) (n-2)).reverse then 1 else 0) +
      (if r = [] ∧ l = (run (a+1+1) (n-2)).reverse then 1 else 0) := by
  have ht := (List.nodup_cons.mp hd).2
  have hr := List.nodup_reverse.mpr ht
  rw [tail_reverse] at hr
  have hu : run (a+1) (n-1) = (a+1) :: run (a+1+1) (n-2) := by
    rw [show n-1 = n-2+1 by omega, run_succ]
  rw [marked_eq, trace_word _ _ hd (by simp only [List.length_append,
    List.length_cons, List.length_reverse]; omega), tail_reverse, hu]
  simp only [first_iff _ _ _ _ ht, first_iff _ _ _ _ hr]

omit [NeZero n] in
private theorem rotate_nodup (a b : Fin n) (l r : List (Fin n))
    (hd : (a :: (l ++ b :: r.reverse)).Nodup) :
    (b :: (r.reverse ++ a :: l.reverse.reverse)).Nodup := by
  have h : ((a :: l) ++ (b :: r.reverse)).Nodup := hd
  rw [List.reverse_reverse]
  exact List.perm_append_comm.nodup_iff.mp h

/-- Interchanging the marks reads the forward run in each surviving case. -/
theorem trace_adjacent_swap (a : Fin n) (l r : List (Fin n))
    (hd : ((a+1) :: (l ++ a :: r.reverse)).Nodup) (hl : l.length + r.length + 2 = n) :
    (marked (a+1) a l r).trace =
      (if r = [] ∧ l = run (a+1+1) (n-2) then 1 else 0) +
      (if l = [] ∧ r = run (a+1+1) (n-2) then 1 else 0) := by
  rw [trace_swap, trace_adjacent _ _ _ (rotate_nodup _ _ _ _ hd)
    (by simp only [List.length_reverse]; omega)]
  simp

theorem mixed_zero (a : Fin n) (l r : List (Fin n))
    (hd : (a :: (l ++ (a+1) :: r.reverse)).Nodup) (hl : l.length + r.length + 2 = n)
    (h₁ : l ≠ []) (h₂ : r ≠ []) :
    (marked a (a+1) l r).trace = 0 := by
  simp [trace_adjacent a l r hd hl, h₁, h₂]

theorem mixed_zero_swap (a : Fin n) (l r : List (Fin n))
    (hd : ((a+1) :: (l ++ a :: r.reverse)).Nodup) (hl : l.length + r.length + 2 = n)
    (h₁ : l ≠ []) (h₂ : r ≠ []) :
    (marked (a+1) a l r).trace = 0 := by
  simp [trace_adjacent_swap a l r hd hl, h₁, h₂]

private theorem square_iff (l r : List (Fin 4)) :
    l ++ 2 :: r.reverse = [1,2,3] ↔ l = [1] ∧ r = [3] := by
  have h₂₁ : (2 : Fin 4) ≠ 1 := by decide
  have h₂₃ : (2 : Fin 4) ≠ 3 := by decide
  cases l with
  | nil => simp [h₂₁]
  | cons x l =>
    cases l with
    | nil => simp [List.reverse_eq_iff]
    | cons y l =>
      have he : l ++ 2 :: r.reverse ≠ [3] := by
        intro h
        have hh : (2 : Fin 4) ∈ l ++ 2 :: r.reverse := by simp
        rw [h] at hh
        exact h₂₃ (List.mem_singleton.mp hh)
      simp [he]

/-- With opposite marked edges on a square the two other edges must
occur on opposite sides, with either assignment allowed. -/
theorem trace_opposite (l r : List (Fin 4))
    (hd : ((0 : Fin 4) :: (l ++ 2 :: r.reverse)).Nodup) (hl : l.length + r.length = 2) :
    (marked 0 2 l r).trace =
      if l = [1] ∧ r = [3] ∨ r = [1] ∧ l = [3] then 1 else 0 := by
  have hu : run ((0 : Fin 4)+1) (4-1) = [1,2,3] := by decide
  rw [marked_eq, trace_simple _ _ hd (by simp only [List.length_append,
    List.length_cons, List.length_reverse]; omega) (by decide), tail_reverse, hu]
  simp only [square_iff]

theorem trace_opposite_swap (l r : List (Fin 4))
    (hd : ((2 : Fin 4) :: (l ++ 0 :: r.reverse)).Nodup) (hl : l.length + r.length = 2) :
    (marked 2 0 l r).trace =
      if l = [1] ∧ r = [3] ∨ r = [1] ∧ l = [3] then 1 else 0 := by
  rw [trace_swap, trace_opposite _ _ (rotate_nodup _ _ _ _ hd)
    (by simp only [List.length_reverse]; omega)]
  simp [List.reverse_eq_iff, or_comm]

end CapacityPositivity.Cycle
end
end

/- Positivity.CycleCoefficient -/
section
/-!
# Ordered operator coefficients selected by the cycle

The factors take values in an arbitrary complex algebra. For each fixed
order of the unmarked edges, expand every factor into a left term and a
right term. The two edge lists record the choices in operator order. The
trace reverses the right list, as in `Cycle.marked`. Summing over orders
selects two words on each side, or eight mixed products for the square.
-/

noncomputable section
namespace CapacityPositivity.Cycle

variable {n : ℕ} {R : Type*} [Semiring R] (A B : Fin n → R)

/-- Distribute the two choices at each factor without commuting any
memory operators. The final weight may depend on both lists of edges. -/
def expand : List (Fin n) → (List (Fin n) → List (Fin n) → R) → R
  | [], f => f [] []
  | a :: w, f =>
      A a * expand w (fun l r => f (a :: l) r) +
      B a * expand w (fun l r => f l (a :: r))

theorem expand_unmixed (w : List (Fin n)) (f : List (Fin n) → List (Fin n) → R)
    (h : ∀ l r, (l ++ r).Perm w → l ≠ [] → r ≠ [] → f l r = 0) (hw : w ≠ []) :
    expand A B w f = (w.map A).prod * f w [] + (w.map B).prod * f [] w := by
  induction w generalizing f with
  | nil => exact (hw rfl).elim
  | cons a w ih =>
    by_cases he : w = []
    · subst w
      simp [expand]
    have h₁ : ∀ l r, (l ++ r).Perm w → l ≠ [] → r ≠ [] → f (a::l) r = 0 :=
      fun l r hp _ hr => h (a::l) r (hp.cons a) (List.cons_ne_nil _ _) hr
    have h₂ : ∀ l r, (l ++ r).Perm w → l ≠ [] → r ≠ [] → f l (a::r) = 0 :=
      fun l r hp hl _ => h l (a::r) (List.perm_middle.trans (hp.cons a)) hl (List.cons_ne_nil _ _)
    have hz := h [a] w (List.Perm.refl _) (List.cons_ne_nil _ _) he
    have hz' := h w [a] (by simp) he (List.cons_ne_nil _ _)
    rw [expand, ih _ h₁ he, ih _ h₂ he]
    simp [hz, hz', mul_assoc]

variable [NeZero n] [Algebra ℂ R]

/-- Contribution for a given pair of marks and a fixed order in the
power of the pencil. -/
def routed (a b : Fin n) (w : List (Fin n)) : R :=
  expand A B w (fun l r => algebraMap ℂ R (marked a b l r).trace)

omit [NeZero n] in
private theorem place {a b : Fin n} {w l r : List (Fin n)}
    (hd : (a :: b :: w).Nodup) (hp : (l ++ r).Perm w) :
    (a :: (l ++ b :: r.reverse)).Nodup := by
  have hr := ((List.reverse_perm r).append_left l).trans hp
  exact ((List.perm_middle.trans (hr.cons b)).cons a).nodup_iff.mpr hd

theorem routed_adjacent (a : Fin n) (w : List (Fin n)) (hd : (a :: (a+1) :: w).Nodup)
    (hl : w.length + 2 = n) (hn : 3 ≤ n) :
    routed A B a (a+1) w =
      if w = (run (a+1+1) (n-2)).reverse then (w.map A).prod + (w.map B).prod else 0 := by
  have hw : w ≠ [] := fun h => by rw [h, List.length_nil] at hl; omega
  have hm (l r : List (Fin n)) (hp : (l ++ r).Perm w) (h₁ : l ≠ []) (h₂ : r ≠ []) :
      algebraMap ℂ R (marked a (a+1) l r).trace = 0 := by
    rw [mixed_zero a l r (place hd hp) (by rw [← List.length_append, hp.length_eq, hl])
      h₁ h₂, map_zero]
  rw [routed, expand_unmixed A B w _ hm hw, trace_adjacent _ _ _ (place hd (by simp))
    (by simpa using hl), trace_adjacent _ _ _ (place hd (by simp)) (by simpa using hl)]
  simp only [hw, false_and, if_false, true_and, add_zero, zero_add]
  split <;> simp

theorem routed_adjacent_swap (a : Fin n) (w : List (Fin n)) (hd : (a :: (a+1) :: w).Nodup)
    (hl : w.length + 2 = n) (hn : 3 ≤ n) :
    routed A B (a+1) a w =
      if w = run (a+1+1) (n-2) then (w.map A).prod + (w.map B).prod else 0 := by
  have hw : w ≠ [] := fun h => by rw [h, List.length_nil] at hl; omega
  have hd' : ((a+1) :: a :: w).Nodup := (List.Perm.swap _ _ _).nodup_iff.mp hd
  have hm (l r : List (Fin n)) (hp : (l ++ r).Perm w) (h₁ : l ≠ []) (h₂ : r ≠ []) :
      algebraMap ℂ R (marked (a+1) a l r).trace = 0 := by
    rw [mixed_zero_swap a l r (place hd' hp) (by rw [← List.length_append, hp.length_eq, hl])
      h₁ h₂, map_zero]
  rw [routed, expand_unmixed A B w _ hm hw, trace_adjacent_swap _ _ _ (place hd' (by simp))
    (by simpa using hl), trace_adjacent_swap _ _ _ (place hd' (by simp)) (by simpa using hl)]
  simp only [hw, false_and, if_false, true_and, add_zero, zero_add]
  split <;> simp

def orders (w : List (Fin n)) : Finset (List (Fin n)) := w.permutations.toFinset

omit [NeZero n] in
@[simp] theorem mem_orders {v w : List (Fin n)} : v ∈ orders w ↔ v.Perm w :=
  List.mem_toFinset.trans List.mem_permutations

/-- Sum both orders of the marked edges and all permutations of the
remaining edges. The result retains the word and its reverse on each side. -/
theorem adjacent_coefficient (a : Fin n) (hn : 3 ≤ n) :
    let w := run (a+1+1) (n-2)
    (∑ u ∈ orders w, (routed A B a (a+1) u + routed A B (a+1) a u)) =
      ((w.reverse.map A).prod + (w.reverse.map B).prod) + ((w.map A).prod + (w.map B).prod) := by
  intro w
  have hw : (a :: (a+1) :: w).Nodup := by
    have he := run_nodup a (show n-2+1+1 ≤ n by omega)
    rwa [run_succ, run_succ] at he
  have hl (u : List (Fin n)) (hu : u ∈ orders w) : u.length + 2 = n := by
    rw [(mem_orders.mp hu).length_eq]
    unfold w
    rw [run_length]
    omega
  have hd (u : List (Fin n)) (hu : u ∈ orders w) : (a :: (a+1) :: u).Nodup :=
    (((mem_orders.mp hu).cons (a+1)).cons a).nodup_iff.mpr hw
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_congr rfl (fun u hu => routed_adjacent A B a u (hd u hu) (hl u hu) hn)]
    exact Finset.sum_ite_eq' _ _ _ |>.trans (if_pos (mem_orders.mpr (List.reverse_perm w)))
  · rw [Finset.sum_congr rfl (fun u hu => routed_adjacent_swap A B a u (hd u hu) (hl u hu) hn)]
    exact Finset.sum_ite_eq' _ _ _ |>.trans (if_pos (mem_orders.mpr (List.Perm.refl w)))

/-- In a square with opposite marked edges the two assignments and the
two orders in the power occur once for each order of the marks. -/
theorem opposite_coefficient (A B : Fin 4 → R) :
    (∑ u ∈ orders ([1,3] : List (Fin 4)), (routed A B 0 2 u + routed A B 2 0 u)) =
      2 * (A 1 * B 3 + B 1 * A 3 + (A 3 * B 1 + B 3 * A 1)) := by
  have he : orders ([1,3] : List (Fin 4)) = {[1,3], [3,1]} := by
    ext u
    rw [mem_orders, List.perm_pair, Finset.mem_insert, Finset.mem_singleton]
  rw [he, Finset.sum_insert (by decide), Finset.sum_singleton, two_mul]
  simp (disch := decide) [routed, expand, trace_opposite, trace_opposite_swap]
  abel

end CapacityPositivity.Cycle
end
end

/- Positivity.CycleDifference -/
section
/-!
# Finite differences select the multilinear coefficient

Expand a matrix power into ordered words. A word with support `T` occurs
on precisely the subsets containing `T`. Inclusion-exclusion cancels its
contribution unless `T` is the full alphabet. At degree equal to the
alphabet size, the surviving words are exactly the permutations.
-/

noncomputable section
namespace CapacityPositivity.Cycle

open scoped Matrix
variable {n : ℕ}

/-- All words of length `k` over `S`, allowing repetitions. -/
def words (S : Finset (Fin n)) : ℕ → Finset (List (Fin n))
  | 0 => {[]}
  | k+1 => (S ×ˢ words S k).image (fun p => p.1 :: p.2)

theorem mem_words (S : Finset (Fin n)) (k : ℕ) (l : List (Fin n)) :
    l ∈ words S k ↔ l.length = k ∧ l.toFinset ⊆ S := by
  induction k generalizing l with
  | zero => cases l <;> simp [words]
  | succ k ih =>
    cases l with
    | nil => simp [words]
    | cons a l =>
      rw [words, Finset.mem_image]
      constructor
      · rintro ⟨⟨b,w⟩,h,he⟩
        obtain ⟨rfl,rfl⟩ := List.cons.inj he
        obtain ⟨hb,hw⟩ := Finset.mem_product.mp h
        obtain ⟨hl,hs⟩ := (ih w).mp hw
        simp [hl, Finset.insert_subset_iff, hb, hs]
      · rintro ⟨hl,hs⟩
        rw [List.toFinset_cons, Finset.insert_subset_iff] at hs
        exact ⟨(a,l), Finset.mem_product.mpr ⟨hs.1, (ih l).mpr ⟨by simpa using hl, hs.2⟩⟩, rfl⟩

theorem sum_words_succ {R : Type*} [AddCommMonoid R] (S : Finset (Fin n)) (k : ℕ)
    (f : List (Fin n) → R) :
    (∑ l ∈ words S (k+1), f l) = ∑ i ∈ S, ∑ l ∈ words S k, f (i :: l) := by
  rw [words, Finset.sum_image, Finset.sum_product]
  rintro ⟨a,l⟩ _ ⟨b,r⟩ _ h
  exact Prod.ext (List.cons.inj h).1 (List.cons.inj h).2

theorem sum_pow {R : Type*} [Semiring R] (S : Finset (Fin n)) (A : Fin n → R) (k : ℕ) :
    (∑ i ∈ S, A i) ^ k = ∑ l ∈ words S k, (l.map A).prod := by
  induction k with
  | zero => simp [words]
  | succ k ih =>
    rw [pow_succ', ih, Finset.sum_mul, sum_words_succ]
    simp only [List.map_cons, List.prod_cons, Finset.mul_sum]

def difference (f : Finset (Fin n) → ℝ) : ℝ :=
  ∑ S : Finset (Fin n), (-1 : ℝ) ^ (n - S.card) * f S

private theorem support_sum (T : Finset (Fin n)) (z : ℝ) :
    (∑ S : Finset (Fin n), (-1 : ℝ) ^ (n - S.card) * (if T ⊆ S then z else 0)) =
      if T = Finset.univ then z else 0 := by
  let e : Finset (Fin n) ≃ Finset (Fin n) := ⟨(·ᶜ), (·ᶜ), compl_compl, compl_compl⟩
  have hpow : (∑ U ∈ Tᶜ.powerset, (-1 : ℝ) ^ U.card) = if Tᶜ = ∅ then 1 else 0 := by
    exact_mod_cast (Finset.sum_powerset_neg_one_pow_card (x := Tᶜ))
  calc
    _ = ∑ U : Finset (Fin n), (if U ∈ Tᶜ.powerset then (-1 : ℝ) ^ U.card * z else 0) := by
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun U _ => ?_
      have h : n - (e U).card = U.card := by
        simpa [e] using (Finset.card_compl (e U)).symm
      have he : T ⊆ e U ↔ U ∈ Tᶜ.powerset := Finset.subset_compl_comm.trans Finset.mem_powerset.symm
      simp only [h, he, mul_ite, mul_zero]
    _ = _ := by
      rw [← Finset.sum_filter, show Finset.univ.filter (· ∈ Tᶜ.powerset) = Tᶜ.powerset by ext; simp,
        ← Finset.sum_mul, hpow]
      simp [Finset.compl_eq_empty_iff]

private theorem words_filter (S : Finset (Fin n)) (k : ℕ) :
    words S k = (words Finset.univ k).filter (fun l => l.toFinset ⊆ S) := by
  ext l
  simp [mem_words]

theorem difference_words (k : ℕ) (f : List (Fin n) → ℝ) :
    difference (fun S => ∑ l ∈ words S k, f l) =
      ∑ l ∈ (words Finset.univ k).filter (fun l => l.toFinset = Finset.univ), f l := by
  unfold difference
  have h (S : Finset (Fin n)) : (∑ l ∈ words S k, f l) =
      ∑ l ∈ words Finset.univ k, (if l.toFinset ⊆ S then f l else 0) := by
    rw [words_filter S, Finset.sum_filter]
  simp_rw [h, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_filter]
  exact Finset.sum_congr rfl fun l _ => support_sum l.toFinset (f l)

theorem difference_below {k : ℕ} (hk : k < n) (f : List (Fin n) → ℝ) :
    difference (fun S => ∑ l ∈ words S k, f l) = 0 := by
  rw [difference_words]
  apply Finset.sum_eq_zero
  intro l hl
  obtain ⟨hm,ht⟩ := Finset.mem_filter.mp hl
  have hc := List.toFinset_card_le (l := l)
  rw [ht, Finset.card_univ, Fintype.card_fin, ((mem_words _ _ _).mp hm).1] at hc
  exact (hk.not_ge hc).elim

theorem perm_finRange (l : List (Fin n)) (hl : l.length = n) (hd : l.Nodup) :
    l.Perm (List.finRange n) := by
  have h : l.toFinset = Finset.univ := Finset.eq_univ_of_card _ (by
    rw [List.toFinset_card_of_nodup hd, hl, Fintype.card_fin])
  exact List.perm_of_nodup_nodup_toFinset_eq hd (List.nodup_finRange n) (by simpa using h)

theorem all_orders_card (n : ℕ) : (orders (List.finRange n)).card = n.factorial := by
  rw [orders, List.toFinset_card_of_nodup (List.nodup_permutations _ (List.nodup_finRange n)),
    List.length_permutations, List.length_finRange]

theorem difference_orders (f : List (Fin n) → ℝ) :
    difference (fun S => ∑ l ∈ words S n, f l) = ∑ l ∈ orders (List.finRange n), f l := by
  rw [difference_words]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext l
  rw [Finset.mem_filter, mem_words, mem_orders]
  constructor
  · rintro ⟨⟨hl,_⟩,ht⟩
    apply perm_finRange _ hl
    have h : l.toFinset.card = l.length := by rw [ht, Finset.card_univ, Fintype.card_fin, hl]
    exact Multiset.toFinset_card_eq_card_iff_nodup.mp h
  · intro h
    have hl := h.length_eq.trans List.length_finRange
    exact ⟨⟨hl, Finset.subset_univ _⟩, Finset.eq_univ_of_card _ (by
      rw [List.toFinset_card_of_nodup (h.nodup_iff.mpr (List.nodup_finRange n)), hl, Fintype.card_fin])⟩

variable {M : Type} [Fintype M] [DecidableEq M]
  (A : Fin n → Matrix M M ℂ) (v w : Fin n → M → ℂ)

def powerValue (k : ℕ) (S : Finset (Fin n)) : ℝ :=
  (star (∑ i ∈ S, v i) ⬝ᵥ (((∑ i ∈ S, A i)^k) *ᵥ (∑ i ∈ S, w i))).re

/-- The first two positions select the bra and ket. The remaining
positions give the matrix factors in multiplication order. -/
def contribution : List (Fin n) → ℝ
  | a :: b :: l => (star (v a) ⬝ᵥ ((l.map A).prod *ᵥ w b)).re
  | _ => 0

theorem power_expansion (k : ℕ) (S : Finset (Fin n)) :
    powerValue A v w k S = ∑ l ∈ words S (k+2), contribution A v w l := by
  have hv : star (∑ i ∈ S, v i) = ∑ i ∈ S, star (v i) := by
    funext p
    simp [Finset.sum_apply, star_sum]
  rw [powerValue, sum_words_succ, sum_pow, hv, sum_dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_words_succ, Matrix.mulVec_sum, dotProduct_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
  rfl

theorem power_below {k : ℕ} (hk : k+2 < n) : difference (powerValue A v w k) = 0 := by
  rw [funext (power_expansion A v w k)]
  exact difference_below hk _

theorem power_orders {k : ℕ} (hk : k+2 = n) :
    difference (powerValue A v w k) =
      ∑ l ∈ orders (List.finRange n), contribution A v w l := by
  rw [funext (power_expansion A v w k), hk]
  exact difference_orders _

end CapacityPositivity.Cycle
end
end

/- Positivity.Filter -/
section
/-!
# The geometric average for local measurements

The eigenvalue of the `n`th diagonal factor `Ω D^n` is `filterWeight s n`.
The sum for an off-diagonal entry reduces to a kernel in the odds of the
two eigenvalues. A common scale in those odds cancels, leaving the same
kernel for left and right multiplication in Section IV.A of the paper.
-/

noncomputable section

namespace CapacityPositivity

/-- Eigenvalue of `Ω D^n` at an eigenvalue `s` of `K`. -/
def filterWeight (s : ℝ) (n : ℕ) : ℝ :=
  2 * Real.sqrt (s * (1 - s)) * (2 * s - 1) ^ n

/-- The multiplier on a matrix entry between eigenvalues `x` and `y`. -/
def filterKernel (x y : ℝ) : ℝ :=
  2 * Real.sqrt (x * y) / (x + y)

theorem filterKernel_self {x : ℝ} (hx : 0 < x) : filterKernel x x = 1 := by
  rw [filterKernel, ← sq, Real.sqrt_sq hx.le, two_mul, div_self (by positivity)]

theorem filterKernel_mul (x y : ℝ) {c : ℝ} (hc : 0 < c) :
    filterKernel (c * x) (c * y) = filterKernel x y := by
  rw [filterKernel, filterKernel, show c * x * (c * y) = c ^ 2 * (x * y) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc.le, ← mul_add, mul_left_comm,
    mul_div_mul_left _ _ hc.ne']

/-- The geometric sum written in terms of the odds of the two eigenvalues. -/
theorem filterKernel_odds {s z : ℝ} (hs : 0 < s) (hs' : s < 1) (hz : 0 < z) (hz' : z < 1) :
    filterKernel (s / (1 - s)) (z / (1 - z)) =
      4 * Real.sqrt (s * (1 - s) * (z * (1 - z))) / (1 - (2 * s - 1) * (2 * z - 1)) := by
  have hs₁ := sub_pos.mpr hs'
  have hz₁ := sub_pos.mpr hz'
  have hrad : s * (1 - s) * (z * (1 - z)) =
      ((1 - s) * (1 - z)) ^ 2 * (s / (1 - s) * (z / (1 - z))) := by
    field_simp
  have hden : 1 - (2 * s - 1) * (2 * z - 1) =
      2 * ((1 - s) * (1 - z)) * (s / (1 - s) + z / (1 - z)) := by
    field_simp
    ring
  rw [filterKernel, hrad, hden, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  field_simp
  ring

/-- Convergence of the actual two-sided average for any pair of interior eigenvalues. -/
theorem hasSum_filterWeight_mul {s z : ℝ}
    (hs : 0 < s) (hs' : s < 1) (hz : 0 < z) (hz' : z < 1) :
    HasSum (fun n => filterWeight s n * filterWeight z n)
      (filterKernel (s / (1 - s)) (z / (1 - z))) := by
  have hr : |(2 * s - 1) * (2 * z - 1)| < 1 := by
    rw [abs_mul]
    have h : |2 * z - 1| < 1 := abs_lt.mpr (by constructor <;> linarith)
    exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) h.le)
      (abs_lt.mpr (by constructor <;> linarith))
  have hterm : (fun n => filterWeight s n * filterWeight z n) =
      fun n : ℕ => 4 * Real.sqrt (s * (1 - s) * (z * (1 - z))) *
        ((2 * s - 1) * (2 * z - 1)) ^ n := by
    funext n
    rw [filterWeight, filterWeight, Real.sqrt_mul (mul_nonneg hs.le (sub_nonneg.mpr hs'.le)),
      mul_pow]
    ring
  rw [filterKernel_odds hs hs' hz hz', hterm, div_eq_mul_inv]
  exact (hasSum_geometric_of_abs_lt_one hr).mul_left _

/-- The diagonal of the average preserves the identity. -/
theorem hasSum_filterWeight_sq {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    HasSum (fun n => filterWeight s n ^ 2) 1 := by
  have h : 0 < s / (1 - s) := div_pos hs (sub_pos.mpr hs')
  simpa only [sq, filterKernel_self h] using hasSum_filterWeight_mul hs hs' hs hs'

/-- The finite diagonal sum telescopes, even at the endpoints of the spectrum. -/
theorem sum_range_filterWeight_sq {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (k : ℕ) :
    ∑ n ∈ Finset.range k, filterWeight s n ^ 2 = 1 - (2 * s - 1) ^ (2 * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, filterWeight, mul_pow, mul_pow,
      Real.sq_sqrt (mul_nonneg hs (sub_nonneg.mpr hs')), Nat.mul_succ, pow_add,
      Nat.mul_comm 2 k, pow_mul]
    ring

/-- Exact diagonal weight remaining after the first `k` terms of the average. -/
theorem hasSum_filterWeight_sq_tail {s : ℝ} (hs : 0 < s) (hs' : s < 1) (k : ℕ) :
    HasSum (fun n => filterWeight s (n + k) ^ 2) ((2 * s - 1) ^ (2 * k)) := by
  have h := (hasSum_nat_add_iff' k).mpr (hasSum_filterWeight_sq hs hs')
  rwa [sum_range_filterWeight_sq hs.le hs'.le, sub_sub_cancel] at h

private theorem odds_ratio {x c : ℝ} (hx : 0 < x) (hc : 0 < c) :
    x / (x + c) / (1 - x / (x + c)) = c⁻¹ * x := by
  rw [show 1 - x / (x + c) = c / (x + c) by field_simp; ring,
    div_div_div_cancel_right₀ (by positivity), div_eq_inv_mul]

/-- The shared denominator of the odds cancels from the entry multiplier. -/
theorem hasSum_filterWeight_ratio {x y c : ℝ} (hx : 0 < x) (hy : 0 < y) (hc : 0 < c) :
    HasSum (fun n => filterWeight (x / (x + c)) n * filterWeight (y / (y + c)) n)
      (filterKernel x y) := by
  have h := hasSum_filterWeight_mul (div_pos hx (add_pos hx hc))
    ((div_lt_one (add_pos hx hc)).mpr (lt_add_of_pos_right x hc))
    (div_pos hy (add_pos hy hc))
    ((div_lt_one (add_pos hy hc)).mpr (lt_add_of_pos_right y hc))
  rwa [odds_ratio hx hc, odds_ratio hy hc, filterKernel_mul _ _ (inv_pos.mpr hc)] at h

/-- Left multiplication, with a fixed column of eigenvalue `b`. -/
theorem hasSum_filterWeight_left {a a' b t : ℝ}
    (ha : 0 < a) (ha' : 0 < a') (hb : 0 < b) (ht : 0 < t) :
    HasSum (fun n => filterWeight (a / (a + t * b)) n * filterWeight (a' / (a' + t * b)) n)
      (filterKernel a a') :=
  hasSum_filterWeight_ratio ha ha' (mul_pos ht hb)

/-- Right multiplication, with a fixed row of eigenvalue `a`. -/
theorem hasSum_filterWeight_right {a b b' t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hb' : 0 < b') (ht : 0 < t) :
    HasSum (fun n => filterWeight (t * b / (a + t * b)) n *
      filterWeight (t * b' / (a + t * b')) n) (filterKernel b b') := by
  simpa only [add_comm a, filterKernel_mul _ _ ht] using
    hasSum_filterWeight_ratio (mul_pos ht hb) (mul_pos ht hb') ha

end CapacityPositivity
end
end

/- Positivity.Schur -/
section
/-!
# Recovery of local measurements by the geometric average

In an eigenbasis of the memory state, `localFilter` acts by entrywise
multiplication. The kernel is a sum of rank-one positive matrices. We prove
positivity and normalization, then identify both operators on the doubled
space as the actual infinite sums of diagonal conjugations.
-/

noncomputable section

namespace CapacityPositivity

open Matrix
open scoped ComplexOrder Kronecker

variable {ι : Type*}

/-- Complex matrix of the local multipliers for the spectrum `x`. -/
def filterMatrix (x : ι → ℝ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => (filterKernel (x i) (x j) : ℂ)

/-- Local effect obtained by applying the Schur multiplier to `X`. -/
def localFilter (x : ι → ℝ) (X : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (filterMatrix x).hadamard X

theorem filterKernel_comm (x y : ℝ) : filterKernel x y = filterKernel y x := by
  rw [filterKernel, filterKernel, mul_comm x y, add_comm x y]

/-- Every finite matrix of multipliers is positive semidefinite. -/
theorem filterMatrix_posSemidef [Finite ι] {x : ι → ℝ} (hx : ∀ i, 0 < x i) :
    (filterMatrix x).PosSemidef := by
  let w (n : ℕ) (i : ι) : ℂ := filterWeight (x i / (x i + 1)) n
  have hw (i j : ι) : HasSum (fun n => vecMulVec (w n) (star (w n)) i j)
      (filterMatrix x i j) := by
    simpa only [vecMulVec_apply, Pi.star_apply, w, Complex.star_def, Complex.conj_ofReal,
      Complex.ofReal_mul, filterMatrix, of_apply] using
      Complex.hasSum_ofReal.mpr (hasSum_filterWeight_ratio (hx i) (hx j) zero_lt_one)
  refine ⟨?_, fun v => ?_⟩
  · apply Matrix.ext
    intro i j
    simp only [conjTranspose_apply, filterMatrix, of_apply, Complex.star_def, Complex.conj_ofReal,
      filterKernel_comm (x j) (x i)]
  · have h : HasSum (fun n => v.sum fun i vi => v.sum fun j vj =>
        star vi * vecMulVec (w n) (star (w n)) i j * vj)
        (v.sum fun i vi => v.sum fun j vj => star vi * filterMatrix x i j * vj) := by
      unfold Finsupp.sum
      exact hasSum_sum fun i _ => hasSum_sum fun j _ =>
        ((hw i j).mul_left (star (v i))).mul_right (v j)
    exact h.nonneg fun n => (posSemidef_vecMulVec_self_star (w n)).2 v

theorem localFilter_posSemidef [Finite ι] {x : ι → ℝ} (hx : ∀ i, 0 < x i)
    {X : Matrix ι ι ℂ} (hX : X.PosSemidef) : (localFilter x X).PosSemidef :=
  (filterMatrix_posSemidef hx).hadamard hX

theorem localFilter_one [DecidableEq ι] {x : ι → ℝ} (hx : ∀ i, 0 < x i) :
    localFilter x 1 = 1 := by
  apply hadamard_one_eq_one_iff.mpr
  funext i
  simp only [diag_apply, filterMatrix, of_apply, filterKernel_self (hx i), Complex.ofReal_one,
    Pi.one_apply]

/-- The filtered family is a POVM on the same space. -/
theorem localFilter_povm [Finite ι] [DecidableEq ι] {α : Type*} [Fintype α]
    {x : ι → ℝ} (hx : ∀ i, 0 < x i) {X : α → Matrix ι ι ℂ}
    (hpos : ∀ a, (X a).PosSemidef) (hsum : ∑ a, X a = 1) :
    (∀ a, (localFilter x (X a)).PosSemidef) ∧ ∑ a, localFilter x (X a) = 1 := by
  refine ⟨fun a => localFilter_posSemidef hx (hpos a), ?_⟩
  calc
    ∑ a, localFilter x (X a) = localFilter x (∑ a, X a) := by
      ext i j
      simp only [localFilter, Matrix.sum_apply, hadamard_apply, Finset.mul_sum]
    _ = 1 := by rw [hsum, localFilter_one hx]

theorem matrix_hasSum_of_entries {f : ℕ → Matrix ι ι ℂ} {M : Matrix ι ι ℂ}
    (h : ∀ i j, HasSum (fun n => f n i j) (M i j)) : HasSum f M := by
  change Filter.Tendsto (fun s : Finset ℕ => fun i j => (∑ n ∈ s, f n) i j)
    Filter.atTop (nhds (fun i j => M i j))
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  simp only [Matrix.sum_apply]
  exact h i j

variable [Fintype ι] [DecidableEq ι]

/-- The `n`th conjugation by `Ω D^n` for the diagonal spectrum `s` of `K`. -/
def filterConjugate (s : ι → ℝ) (X : Matrix ι ι ℂ) (n : ℕ) : Matrix ι ι ℂ :=
  let W := diagonal fun i => (filterWeight (s i) n : ℂ)
  W * X * W

theorem filterConjugate_apply (s : ι → ℝ) (X : Matrix ι ι ℂ) (n : ℕ) (i j : ι) :
    filterConjugate s X n i j =
      ((filterWeight (s i) n * filterWeight (s j) n : ℝ) : ℂ) * X i j := by
  rw [filterConjugate, mul_diagonal, diagonal_mul, Complex.ofReal_mul]
  ring

/-- Left multiplication by `X` averages to left multiplication by its local filter. -/
theorem hasSum_filter_left {x : ι → ℝ} (hx : ∀ i, 0 < x i) {t : ℝ} (ht : 0 < t)
    (X : Matrix ι ι ℂ) :
    HasSum (filterConjugate (fun p : ι × ι => x p.1 / (x p.1 + t * x p.2))
      (X ⊗ₖ (1 : Matrix ι ι ℂ))) (localFilter x X ⊗ₖ (1 : Matrix ι ι ℂ)) := by
  apply matrix_hasSum_of_entries
  rintro ⟨a, b⟩ ⟨a', b'⟩
  simp only [filterConjugate_apply, kronecker_apply, localFilter, hadamard_apply,
    filterMatrix, of_apply]
  by_cases hb : b = b'
  · subst b'
    simp only [one_apply_eq, mul_one]
    exact (Complex.hasSum_ofReal.mpr
      (hasSum_filterWeight_left (hx a) (hx a') (hx b) ht)).mul_right _
  · simp [one_apply, hb]

/-- Right multiplication uses the transpose on the column index of the doubled space. -/
theorem hasSum_filter_right {x : ι → ℝ} (hx : ∀ i, 0 < x i) {t : ℝ} (ht : 0 < t)
    (X : Matrix ι ι ℂ) :
    HasSum (filterConjugate (fun p : ι × ι => t * x p.2 / (x p.1 + t * x p.2))
      ((1 : Matrix ι ι ℂ) ⊗ₖ Xᵀ)) ((1 : Matrix ι ι ℂ) ⊗ₖ (localFilter x X)ᵀ) := by
  apply matrix_hasSum_of_entries
  rintro ⟨a, b⟩ ⟨a', b'⟩
  simp only [filterConjugate_apply, kronecker_apply, transpose_apply, localFilter,
    hadamard_apply, filterMatrix, of_apply]
  by_cases ha : a = a'
  · subst a'
    simp only [one_apply_eq, one_mul, filterKernel_comm (x b') (x b)]
    exact (Complex.hasSum_ofReal.mpr
      (hasSum_filterWeight_right (hx a) (hx b) (hx b') ht)).mul_right _
  · simp [one_apply, ha]

end CapacityPositivity
end
end

/- Positivity.Tail -/
section
/-!
# The tail of the geometric average

For a positive contraction `X`, the terms from `k` onwards sum to the
conjugation of the full average by `D^k`. Its square is bounded above by
`D^(2*k)`. Weighting a vector by the square root of the spectral variance
then gives a bound independent of the dimension and of the spectral gap.
-/

noncomputable section

namespace CapacityPositivity

open Matrix
open scoped ComplexOrder MatrixOrder

/-- Compare the last term of a decreasing geometric sum to its average. -/
theorem mul_one_sub_pow_le {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (k : ℕ) :
    x * (1 - x) ^ k ≤ 1 / (k + 1 : ℝ) := by
  have h₀ : 0 ≤ 1 - x := sub_nonneg.mpr hx'
  have h₁ : 1 - x ≤ 1 := sub_le_self _ hx
  have h : (k + 1 : ℝ) * (1 - x) ^ k ≤ ∑ i ∈ Finset.range (k + 1), (1 - x) ^ i := by
    have hc := Finset.sum_le_sum (s := Finset.range (k + 1))
      (fun i hi => pow_le_pow_of_le_one h₀ h₁ (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      using hc
  have hg := geom_sum_mul_neg (1 - x) (k + 1)
  rw [sub_sub_cancel] at hg
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = (k + 1 : ℝ) * (1 - x) ^ k * x := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h hx
    _ ≤ 1 := hg.le.trans (sub_le_self _ (pow_nonneg h₀ _))

theorem filter_scalar_tail_le {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (k : ℕ) :
    (2 * s - 1) ^ (2 * k) * (s * (1 - s)) ≤ 1 / (4 * (k + 1 : ℝ)) := by
  have h₀ : 0 ≤ 4 * s * (1 - s) := mul_nonneg (by positivity) (sub_nonneg.mpr hs')
  have h₁ : 4 * s * (1 - s) ≤ 1 := by nlinarith [sq_nonneg (2 * s - 1)]
  have h := mul_one_sub_pow_le h₀ h₁ k
  rw [show 1 - 4 * s * (1 - s) = (2 * s - 1) ^ 2 by ring, ← pow_mul] at h
  rw [le_div_iff₀ (by positivity)] at h ⊢
  linarith

variable {ι : Type*} [DecidableEq ι]

/-- The diagonal matrix `D^k` in the eigenbasis of `K`. -/
def filterPower (s : ι → ℝ) (k : ℕ) : Matrix ι ι ℂ :=
  diagonal fun i => (((2 * s i - 1) ^ k : ℝ) : ℂ)

theorem filterPower_isHermitian (s : ι → ℝ) (k : ℕ) : (filterPower s k).IsHermitian := by
  rw [IsHermitian, filterPower, diagonal_conjTranspose]
  congr 1
  funext i
  rw [Pi.star_apply, Complex.star_def, Complex.conj_ofReal]

theorem filterPower_even_le_one {s : ι → ℝ} (hs : ∀ i, 0 ≤ s i) (hs' : ∀ i, s i ≤ 1)
    (k : ℕ) : filterPower s (2 * k) ≤ 1 := by
  rw [Matrix.le_iff, filterPower, ← diagonal_one, diagonal_sub, posSemidef_diagonal_iff]
  intro i
  rw [sub_nonneg, ← Complex.ofReal_one, Complex.real_le_real, pow_mul]
  have h := mul_nonneg (hs i) (sub_nonneg.mpr (hs' i))
  exact pow_le_one₀ (sq_nonneg _) (by nlinarith)

variable [Fintype ι]

/-- All terms of the average from index `k` onwards, in closed form. -/
def filterTail (s : ι → ℝ) (X : Matrix ι ι ℂ) (k : ℕ) : Matrix ι ι ℂ :=
  filterPower s k * localFilter (fun i => s i / (1 - s i)) X * filterPower s k

/-- The geometric average for a general diagonal spectrum. -/
theorem hasSum_filterConjugate {s : ι → ℝ} (hs : ∀ i, 0 < s i) (hs' : ∀ i, s i < 1)
    (X : Matrix ι ι ℂ) :
    HasSum (filterConjugate s X) (localFilter (fun i => s i / (1 - s i)) X) := by
  apply matrix_hasSum_of_entries
  intro i j
  simp only [filterConjugate_apply, localFilter, hadamard_apply, filterMatrix, of_apply]
  exact (Complex.hasSum_ofReal.mpr
    (hasSum_filterWeight_mul (hs i) (hs' i) (hs j) (hs' j))).mul_right _

theorem hasSum_filterTail {s : ι → ℝ} (hs : ∀ i, 0 < s i) (hs' : ∀ i, s i < 1)
    (X : Matrix ι ι ℂ) (k : ℕ) :
    HasSum (fun n => filterConjugate s X (n + k)) (filterTail s X k) := by
  have heq : (fun n => filterConjugate s X (n + k)) =
      fun n => filterPower s k * filterConjugate s X n * filterPower s k := by
    funext n
    apply Matrix.ext
    intro i j
    simp only [filterPower, mul_diagonal, diagonal_mul, filterConjugate_apply, filterWeight,
      pow_add, Complex.ofReal_mul]
    ring
  rw [heq]
  exact ((hasSum_filterConjugate hs hs' X).mul_left _).mul_right _

theorem filterTail_one {s : ι → ℝ} (hs : ∀ i, 0 < s i) (hs' : ∀ i, s i < 1) (k : ℕ) :
    filterTail s 1 k = filterPower s (2 * k) := by
  rw [filterTail, localFilter_one (fun i => div_pos (hs i) (sub_pos.mpr (hs' i))),
    mul_one, filterPower, filterPower, diagonal_mul_diagonal]
  congr 1
  funext i
  rw [two_mul k, pow_add, Complex.ofReal_mul]

theorem filterTail_nonneg {s : ι → ℝ} (hs : ∀ i, 0 < s i) (hs' : ∀ i, s i < 1)
    {X : Matrix ι ι ℂ} (hX : 0 ≤ X) (k : ℕ) : 0 ≤ filterTail s X k := by
  have h := localFilter_posSemidef (fun i => div_pos (hs i) (sub_pos.mpr (hs' i))) hX.posSemidef
  simpa only [filterTail, (filterPower_isHermitian s k).eq] using
    (h.conjTranspose_mul_mul_same (filterPower s k)).nonneg

theorem filterTail_le_power {s : ι → ℝ} (hs : ∀ i, 0 < s i) (hs' : ∀ i, s i < 1)
    {X : Matrix ι ι ℂ} (hX : X ≤ 1) (k : ℕ) : filterTail s X k ≤ filterPower s (2 * k) := by
  have hsub (x : ι → ℝ) : localFilter x (1 - X) = localFilter x 1 - localFilter x X := by
    apply Matrix.ext
    intro i j
    simp only [localFilter, hadamard_apply, Matrix.sub_apply, mul_sub]
  have h := filterTail_nonneg hs hs' (sub_nonneg.mpr hX) k
  rw [← filterTail_one hs hs', ← sub_nonneg]
  simpa only [filterTail, hsub, mul_sub, sub_mul] using h

/-- Expand `Y - Y²` as two positive conjugations. -/
private theorem contraction_sq_le {Y : Matrix ι ι ℂ} (hY : 0 ≤ Y) (hY' : Y ≤ 1) :
    Y ^ 2 ≤ Y := by
  have h₁ := hY.posSemidef
  have h₂ := Matrix.le_iff.mp hY'
  have h := (h₁.conjTranspose_mul_mul_same (1 - Y)).add (h₂.conjTranspose_mul_mul_same Y)
  rw [h₂.isHermitian.eq, h₁.isHermitian.eq] at h
  rw [Matrix.le_iff, show Y - Y ^ 2 = (1 - Y) * Y * (1 - Y) + Y * (1 - Y) * Y by noncomm_ring]
  exact h

/-- The operator bounds on `Y` needed for the truncation estimate. -/
theorem filterTail_bounds {s : ι → ℝ} (hs : ∀ i, 0 < s i) (hs' : ∀ i, s i < 1)
    {X : Matrix ι ι ℂ} (hX : 0 ≤ X) (hX' : X ≤ 1) (k : ℕ) :
    0 ≤ filterTail s X k ^ 2 ∧ filterTail s X k ^ 2 ≤ filterTail s X k ∧
      filterTail s X k ≤ filterPower s (2 * k) := by
  have h₀ := filterTail_nonneg hs hs' hX k
  have h₁ := filterTail_le_power hs hs' hX' k
  have h₂ := filterPower_even_le_one (fun i => (hs i).le) (fun i => (hs' i).le) k
  exact ⟨(h₀.posSemidef.pow _).nonneg, contraction_sq_le h₀ (h₁.trans h₂), h₁⟩

omit [DecidableEq ι] in
private theorem sum_norm_sq_complex (v : ι → ℂ) :
    ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) = star v ⬝ᵥ v := by
  rw [Complex.ofReal_sum, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm]

private theorem norm_sq_mulVec_le {Y : Matrix ι ι ℂ} (hY : Y.IsHermitian)
    {d : ι → ℝ} (h : Y ^ 2 ≤ diagonal (fun i => (d i : ℂ))) (v : ι → ℂ) :
    ∑ i, ‖(Y *ᵥ v) i‖ ^ 2 ≤ ∑ i, d i * ‖v i‖ ^ 2 := by
  have hq := (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg v
  rw [sub_mulVec, dotProduct_sub, sub_nonneg] at hq
  rw [← Complex.real_le_real, sum_norm_sq_complex, star_mulVec, hY.eq,
    ← dotProduct_mulVec, mulVec_mulVec, ← sq, Complex.ofReal_sum]
  refine hq.trans_eq ?_
  rw [dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mulVec_diagonal, Pi.star_apply, Complex.star_def, Complex.ofReal_mul,
    ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm]
  ring

/-- Uniform tail estimate for vectors with small weight at the spectral endpoints. -/
theorem filterTail_vector_le {s : ι → ℝ} (hs : ∀ i, 0 < s i) (hs' : ∀ i, s i < 1)
    {X : Matrix ι ι ℂ} (hX : 0 ≤ X) (hX' : X ≤ 1) (k : ℕ)
    {v ψ : ι → ℂ} (hψ : ∀ i, ‖ψ i‖ ^ 2 ≤ s i * (1 - s i) * ‖v i‖ ^ 2) :
    ∑ i, ‖(filterTail s X k *ᵥ ψ) i‖ ^ 2 ≤
      1 / (4 * (k + 1 : ℝ)) * ∑ i, ‖v i‖ ^ 2 := by
  obtain ⟨_, h₁, h₂⟩ := filterTail_bounds hs hs' hX hX' k
  have hY := (filterTail_nonneg hs hs' hX k).posSemidef.isHermitian
  refine (norm_sq_mulVec_le hY (d := fun i => (2 * s i - 1) ^ (2 * k))
    (h₁.trans h₂) ψ).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h₀ : 0 ≤ (2 * s i - 1) ^ (2 * k) := by
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg _) _
  refine (mul_le_mul_of_nonneg_left (hψ i) h₀).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (filter_scalar_tail_le (hs i).le (hs' i).le k) (sq_nonneg _)

/-- In the paper `p` is the square root polynomial. Only the pointwise upper
bound on its square enters this estimate. -/
theorem filterTail_weighted_le {s : ι → ℝ} (hs : ∀ i, 0 < s i) (hs' : ∀ i, s i < 1)
    {X : Matrix ι ι ℂ} (hX : 0 ≤ X) (hX' : X ≤ 1) (k : ℕ)
    {p : ℝ → ℝ} (hp : ∀ x, 0 < x → x < 1 → p x ^ 2 ≤ x) (v : ι → ℂ) :
    ∑ i, ‖(filterTail s X k *ᵥ
      (fun j => ((p (s j) * Real.sqrt (1 - s j) : ℝ) : ℂ) * v j)) i‖ ^ 2 ≤
        1 / (4 * (k + 1 : ℝ)) * ∑ i, ‖v i‖ ^ 2 := by
  apply filterTail_vector_le hs hs' hX hX' k
  intro i
  have h := sub_nonneg.mpr (hs' i).le
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow, Real.sq_sqrt h]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hp _ (hs i) (hs' i)) h) (sq_nonneg _)

end CapacityPositivity
end
end

/- Positivity.Polynomial -/
section
/-!
# Polynomial approximation in the local filter

The normalized central binomial coefficients have self-convolution equal
to one. The square of their generating polynomial contains the first
`k` antidiagonals and lies inside the first `2*k`. Comparing these finite
sums gives the square root approximation even at the endpoints.
-/

noncomputable section

namespace CapacityPositivity

open Finset

/-- Normalized central binomial coefficient. -/
def filterCoeff (n : ℕ) : ℝ := (Nat.centralBinom n : ℝ) / 4 ^ n

/-- The degree-`k` square root approximation in the commutator penalty. -/
def filterPolynomial (k : ℕ) (s : ℝ) : ℝ :=
  s * ∑ n ∈ range k, filterCoeff n * (1 - s) ^ n

private theorem coeff_step (n : ℕ) :
    (↑(n + 1 : ℕ) : ℝ) * filterCoeff (n + 1) = (n + 1 / 2 : ℝ) * filterCoeff n := by
  have h : ((n : ℝ) + 1) * (Nat.centralBinom (n + 1) : ℝ) =
      2 * (2 * (n : ℝ) + 1) * Nat.centralBinom n := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  rw [filterCoeff, filterCoeff, pow_succ, Nat.cast_add, Nat.cast_one]
  field_simp
  linarith

/-- Finite convolution identity for the coefficients of the inverse square root. -/
theorem filterCoeff_convolution (n : ℕ) :
    ∑ p ∈ antidiagonal n, filterCoeff p.1 * filterCoeff p.2 = 1 := by
  induction n with
  | zero => simp [filterCoeff]
  | succ n ih =>
    apply mul_left_cancel₀ (show (↑(n + 1 : ℕ) : ℝ) ≠ 0 by positivity)
    calc
      _ = (∑ p ∈ antidiagonal (n + 1), (p.1 : ℝ) * filterCoeff p.1 * filterCoeff p.2) +
          ∑ p ∈ antidiagonal (n + 1), (p.2 : ℝ) * filterCoeff p.2 * filterCoeff p.1 := by
        rw [mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun p hp => ?_
        rw [← mem_antidiagonal.mp hp, Nat.cast_add]
        ring
      _ = ∑ p ∈ antidiagonal n, (↑(n + 1 : ℕ) : ℝ) *
          (filterCoeff p.1 * filterCoeff p.2) := by
        rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ']
        simp only [Nat.cast_zero, zero_mul, zero_add, coeff_step]
        rw [← sum_add_distrib]
        refine sum_congr rfl fun p hp => ?_
        rw [← mem_antidiagonal.mp hp, Nat.cast_add, Nat.cast_add, Nat.cast_one]
        ring
      _ = _ := by rw [← mul_sum, ih]

private def triangle (k : ℕ) : Finset (ℕ × ℕ) := (range k).biUnion antidiagonal

private theorem mem_triangle {p : ℕ × ℕ} {k : ℕ} : p ∈ triangle k ↔ p.1 + p.2 < k := by
  simp [triangle, mem_antidiagonal]

private theorem triangle_sum (z : ℝ) (k : ℕ) :
    ∑ p ∈ triangle k, (filterCoeff p.1 * z ^ p.1) * (filterCoeff p.2 * z ^ p.2) =
      ∑ n ∈ range k, z ^ n := by
  have h : (↑(range k) : Set ℕ).PairwiseDisjoint antidiagonal := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun p hi hj =>
      hij ((mem_antidiagonal.mp hi).symm.trans (mem_antidiagonal.mp hj))
  rw [triangle, sum_biUnion h]
  refine sum_congr rfl fun n _ => ?_
  calc
    _ = (∑ p ∈ antidiagonal n, filterCoeff p.1 * filterCoeff p.2) * z ^ n := by
      rw [sum_mul]
      refine sum_congr rfl fun p hp => ?_
      rw [← mem_antidiagonal.mp hp, pow_add]
      ring
    _ = _ := by rw [filterCoeff_convolution, one_mul]

private theorem square_bounds {z : ℝ} (hz : 0 ≤ z) (k : ℕ) :
    (∑ n ∈ range k, z ^ n) ≤ (∑ n ∈ range k, filterCoeff n * z ^ n) ^ 2 ∧
    (∑ n ∈ range k, filterCoeff n * z ^ n) ^ 2 ≤ ∑ n ∈ range (2 * k), z ^ n := by
  have h₁ : triangle k ⊆ range k ×ˢ range k := by
    intro p hp
    rw [mem_triangle] at hp
    rw [mem_product, mem_range, mem_range]
    omega
  have h₂ : range k ×ˢ range k ⊆ triangle (2 * k) := by
    intro p hp
    rw [mem_product, mem_range, mem_range] at hp
    rw [mem_triangle]
    omega
  have h₀ (p : ℕ × ℕ) : 0 ≤ (filterCoeff p.1 * z ^ p.1) * (filterCoeff p.2 * z ^ p.2) := by
    unfold filterCoeff
    positivity
  rw [← triangle_sum z k, ← triangle_sum z (2 * k), sq, sum_mul_sum, ← sum_product']
  exact ⟨sum_le_sum_of_subset_of_nonneg h₁ (fun p _ _ => h₀ p),
    sum_le_sum_of_subset_of_nonneg h₂ (fun p _ _ => h₀ p)⟩

/-- The first and last omitted antidiagonals bound the square of the polynomial. -/
theorem filterPolynomial_sq_bounds {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (k : ℕ) :
    s * (1 - (1 - s) ^ k) ≤ filterPolynomial k s ^ 2 ∧
      filterPolynomial k s ^ 2 ≤ s * (1 - (1 - s) ^ (2 * k)) := by
  have hg (n : ℕ) : s ^ 2 * (∑ j ∈ range n, (1 - s) ^ j) = s * (1 - (1 - s) ^ n) := by
    have h := geom_sum_mul_neg (1 - s) n
    rw [sub_sub_cancel] at h
    rw [← h]
    ring
  obtain ⟨hlo, hhi⟩ := square_bounds (sub_nonneg.mpr hs') k
  rw [← hg k, ← hg (2 * k), filterPolynomial, mul_pow]
  exact ⟨mul_le_mul_of_nonneg_left hlo (pow_nonneg hs 2),
    mul_le_mul_of_nonneg_left hhi (pow_nonneg hs 2)⟩

/-- Uniform square root estimate, including the endpoints `0` and `1`. -/
theorem filterPolynomial_bounds {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (k : ℕ) :
    0 ≤ filterPolynomial k s ∧ 0 ≤ Real.sqrt s - filterPolynomial k s ∧
      Real.sqrt s - filterPolynomial k s ≤ Real.sqrt s * (1 - s) ^ k ∧
      Real.sqrt s * (1 - s) ^ k ≤ 1 / Real.sqrt (k + 1 : ℝ) := by
  have hz := sub_nonneg.mpr hs'
  have hz' := sub_le_self 1 hs
  have h₀ : 0 ≤ filterPolynomial k s := by
    apply mul_nonneg hs
    refine sum_nonneg fun i _ => ?_
    unfold filterCoeff
    positivity
  obtain ⟨hlo, hhi⟩ := filterPolynomial_sq_bounds hs hs' k
  refine ⟨h₀, sub_nonneg.mpr ?_, ?_, ?_⟩
  · apply (sq_le_sq₀ h₀ (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hs]
    exact hhi.trans (mul_le_of_le_one_right hs (sub_le_self _ (pow_nonneg hz _)))
  · rw [sub_le_comm, ← mul_one_sub]
    have h : 0 ≤ 1 - (1 - s) ^ k := sub_nonneg.mpr (pow_le_one₀ hz hz')
    apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) h) h₀).mp
    rw [mul_pow, Real.sq_sqrt hs]
    exact (mul_le_mul_of_nonneg_left
      (pow_le_of_le_one h (sub_le_self _ (pow_nonneg hz _)) (by decide : 2 ≠ 0)) hs).trans hlo
  · apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt hs, div_pow, one_pow, Real.sq_sqrt (by positivity)]
    have h : (1 - s) ^ k ≤ 1 := pow_le_one₀ hz hz'
    exact (mul_le_mul_of_nonneg_left
      (pow_le_of_le_one (pow_nonneg hz k) h (by decide : 2 ≠ 0)) hs).trans
      (mul_one_sub_pow_le hs hs' k)

open Matrix
open scoped ComplexOrder MatrixOrder

/-- Apply the finite polynomial to the weighted vector in the tail bound. -/
theorem filterPolynomial_tail {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ι → ℝ} (hs : ∀ i, 0 < s i) (hs' : ∀ i, s i < 1)
    {X : Matrix ι ι ℂ} (hX : 0 ≤ X) (hX' : X ≤ 1) (k : ℕ) (v : ι → ℂ) :
    ∑ i, ‖(filterTail s X k *ᵥ
      (fun j => ((filterPolynomial k (s j) * Real.sqrt (1 - s j) : ℝ) : ℂ) * v j)) i‖ ^ 2 ≤
        1 / (4 * (k + 1 : ℝ)) * ∑ i, ‖v i‖ ^ 2 := by
  refine filterTail_weighted_le hs hs' hX hX' k (p := filterPolynomial k) ?_ v
  intro x hx hx'
  exact (filterPolynomial_sq_bounds hx.le hx'.le k).2.trans
    (mul_le_of_le_one_right hx.le (sub_le_self _ (pow_nonneg (sub_nonneg.mpr hx'.le) _)))

end CapacityPositivity
end
end

/- Positivity.FilterScalar -/
section
/-!
# Uniform scalar bounds for the truncated filter

The numerator in the diagonal coefficient vanishes near zero. This
cancels the apparent small divisor. The same geometric remainder controls
the product of the coefficients for complementary eigenvalues.
-/

noncomputable section
namespace CapacityPositivity.FilterVector

def rem (k : ℕ) (s : ℝ) := (2 * s - 1) ^ (2 * k)

def a (k : ℕ) (s : ℝ) :=
  (1 - rem k s) * filterPolynomial k s * Real.sqrt (1-s) / s

variable {s η : ℝ} {k : ℕ}

theorem sqrt_le_one (hs : s ≤ 1) : Real.sqrt s ≤ 1 :=
  Real.sqrt_le_one.mpr hs

theorem rem_nonneg (k : ℕ) (s : ℝ) : 0 ≤ rem k s := by
  rw [rem, pow_mul]
  exact pow_nonneg (sq_nonneg _) _

theorem rem_le_one (hs : 0 < s) (hs' : s < 1) (k : ℕ) : rem k s ≤ 1 := by
  rw [rem, pow_mul]
  exact pow_le_one₀ (sq_nonneg _) (by nlinarith [mul_pos hs (sub_pos.mpr hs')])

theorem rem_flip (k : ℕ) (s : ℝ) : rem k (1-s) = rem k s := by
  rw [rem, rem, pow_mul, pow_mul, show (2 * (1-s) - 1)^2 = (2*s-1)^2 by ring]

private theorem rem_loss (hs : 0 < s) (hs' : s < 1) (k : ℕ) :
    1 - rem k s ≤ 4 * k * s := by
  have h := one_add_mul_le_pow (show -2 ≤ -4*s*(1-s) by nlinarith [sq_nonneg (2*s-1)]) k
  rw [show 1 + -4*s*(1-s) = (2*s-1)^2 by ring, ← pow_mul] at h
  unfold rem
  linarith only [h, mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg s)]

theorem poly_le (hs : 0 < s) (hs' : s < 1) (k : ℕ) :
    0 ≤ filterPolynomial k s ∧ filterPolynomial k s ≤ Real.sqrt s := by
  have h := filterPolynomial_bounds hs.le hs'.le k
  exact ⟨h.1, sub_nonneg.mp h.2.1⟩

theorem poly_error (hs : 0 < s) (hs' : s < 1)
    (hη : 1 / Real.sqrt (k + 1 : ℝ) ≤ η) :
    Real.sqrt s - filterPolynomial k s ≤ η := by
  obtain ⟨_, _, h, h'⟩ := filterPolynomial_bounds hs.le hs'.le k
  exact h.trans (h'.trans hη)

theorem rem_error (hs : 0 < s) (hs' : s < 1)
    (hη : 1 / Real.sqrt (k + 1 : ℝ) ≤ η) :
    rem k s * Real.sqrt (s * (1 - s)) ≤ η / 2 := by
  refine le_trans ?_ (div_le_div_of_nonneg_right hη (by norm_num : (0:ℝ) ≤ 2))
  apply (sq_le_sq₀ (mul_nonneg (rem_nonneg k s) (Real.sqrt_nonneg _)) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hs.le (sub_nonneg.mpr hs'.le)),
    div_pow, div_pow, Real.sq_sqrt (by positivity)]
  have hr : rem k s ^ 2 ≤ rem k s :=
    pow_le_of_le_one (rem_nonneg _ _) (rem_le_one hs hs' _) (by decide)
  refine (mul_le_mul_of_nonneg_right hr (mul_nonneg hs.le (sub_nonneg.mpr hs'.le))).trans ?_
  refine (filter_scalar_tail_le hs.le hs'.le k).trans_eq ?_
  field_simp
  ring

theorem a_nonneg (hs : 0 < s) (hs' : s < 1) (k : ℕ) : 0 ≤ a k s :=
  div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr (rem_le_one hs hs' k))
    (poly_le hs hs' k).1) (Real.sqrt_nonneg _)) hs.le

theorem a_root_le (hs : 0 < s) (hs' : s < 1) (k : ℕ) :
    a k s * Real.sqrt s ≤ 1 - rem k s := by
  rw [a, div_mul_eq_mul_div, div_le_iff₀ hs]
  have hw := sub_nonneg.mpr (rem_le_one hs hs' k)
  calc
    _ ≤ (1 - rem k s) * Real.sqrt s * 1 * Real.sqrt s := by
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (poly_le hs hs' k).2 hw)
        (sqrt_le_one (sub_le_self 1 hs.le)) (Real.sqrt_nonneg _) (mul_nonneg hw (Real.sqrt_nonneg _))
    _ = _ := by rw [mul_one, mul_assoc, Real.mul_self_sqrt hs.le]

/-- Both diagonal operator norm estimates are uniform in the spectrum. -/
theorem a_bounds (hs : 0 < s) (hs' : s < 1) (k : ℕ) :
    a k s ≤ 2 * Real.sqrt k ∧ a k s * Real.sqrt s ≤ 1 := by
  have h := a_root_le hs hs' k
  have hu := sub_le_self (1:ℝ) (rem_nonneg k s)
  refine ⟨?_, h.trans hu⟩
  have hsq := (sq_le_sq₀ (mul_nonneg (a_nonneg hs hs' k) (Real.sqrt_nonneg _))
    (sub_nonneg.mpr (rem_le_one hs hs' k))).mpr h
  rw [mul_pow, Real.sq_sqrt hs.le] at hsq
  have he := pow_le_of_le_one (sub_nonneg.mpr (rem_le_one hs hs' k)) hu (by decide : 2 ≠ 0)
  apply (sq_le_sq₀ (a_nonneg hs hs' k) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  apply le_of_mul_le_mul_right _ hs
  exact (hsq.trans (he.trans (rem_loss hs hs' k))).trans_eq (by ring)

theorem a_error (hs : 0 < s) (hs' : s < 1)
    (hη : 1 / Real.sqrt (k + 1 : ℝ) ≤ η) :
    |a k s * s - Real.sqrt (s * (1-s))| ≤ 3 * η / 2 := by
  obtain ⟨hp,hp'⟩ := poly_le hs hs' k
  have h₁ := mul_le_of_le_one_right (sub_nonneg.mpr hp') (sqrt_le_one (sub_le_self 1 hs.le))
  have h₂ := rem_error hs hs' hη
  rw [Real.sqrt_mul hs.le] at h₂ ⊢
  have h₃ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp'
    (Real.sqrt_nonneg (1-s))) (rem_nonneg k s)
  have h₄ := mul_nonneg (sub_nonneg.mpr hp') (Real.sqrt_nonneg (1-s))
  have h₅ := mul_nonneg (rem_nonneg k s) (mul_nonneg hp (Real.sqrt_nonneg (1-s)))
  rw [a, div_mul_cancel₀ _ hs.ne', abs_le]
  constructor <;> linarith only [h₁, h₂, h₃, h₄, h₅, poly_error hs hs' hη]

private theorem a_pair (hs : 0 < s) (hs' : s < 1) (k : ℕ) :
    (a k s * Real.sqrt s) * (a k (1-s) * Real.sqrt (1-s)) =
      (1 - rem k s)^2 * (filterPolynomial k s * filterPolynomial k (1-s)) := by
  have hu := sub_pos.mpr hs'
  rw [a, a, rem_flip, sub_sub_cancel]
  field_simp
  ring_nf
  simp only [Real.sq_sqrt hs.le, Real.sq_sqrt hu.le]
  ring

/-- The cross coefficient for the two complementary orientations. -/
theorem cross_error (hs : 0 < s) (hs' : s < 1)
    (hη : 1 / Real.sqrt (k + 1 : ℝ) ≤ η) :
    |Real.sqrt s * Real.sqrt (1-s) -
      (a k s * Real.sqrt s) * (a k (1-s) * Real.sqrt (1-s))| ≤ 3 * η := by
  have hu := sub_pos.mpr hs'
  have hu' := sub_lt_self 1 hs
  obtain ⟨hp,hp'⟩ := poly_le hs hs' k
  obtain ⟨hq,hq'⟩ := poly_le hu hu' k
  have h₁ := (mul_le_of_le_one_right (sub_nonneg.mpr hp') (sqrt_le_one hu'.le)).trans
    (poly_error hs hs' hη)
  have h₂ := (mul_le_of_le_one_right (sub_nonneg.mpr hq') (hp'.trans
    (sqrt_le_one hs'.le))).trans (poly_error hu hu' hη)
  have h₃ := mul_le_mul hp' hq' hq (Real.sqrt_nonneg _)
  have h₄ := mul_le_mul_of_nonneg_left h₃ (rem_nonneg k s)
  have h₅ := mul_nonneg (sq_nonneg (rem k s)) (mul_nonneg hp hq)
  have h₆ := rem_error hs hs' hη
  rw [Real.sqrt_mul hs.le] at h₆
  have hz : (1 - rem k s)^2 ≤ 1 := pow_le_one₀ (sub_nonneg.mpr (rem_le_one hs hs' _))
    (sub_le_self _ (rem_nonneg _ _))
  have hlo := (mul_le_of_le_one_left (mul_nonneg hp hq) hz).trans h₃
  rw [a_pair hs hs', abs_of_nonneg (sub_nonneg.mpr hlo)]
  linarith only [h₁,h₂,h₄,h₅,h₆]

end CapacityPositivity.FilterVector
end
end

/- Positivity.FilterBasics -/
section
/-!
# Spectral coordinates for the geometric filter

Vectors are functions with the Euclidean norm. The diagonal operators,
the prepared effects, and the averaging map all act on these same
coordinates.
-/

noncomputable section
namespace CapacityPositivity.FilterVector

open scoped Matrix ComplexOrder MatrixOrder

variable {ι : Type*} [Fintype ι]

def length (v : ι → ℂ) := ‖WithLp.toLp 2 v‖

def pair (v w : ι → ℂ) := (star v ⬝ᵥ w).re

theorem length_sq (v : ι → ℂ) : length v ^ 2 = ∑ i, ‖v i‖ ^ 2 :=
  EuclideanSpace.norm_sq_eq (WithLp.toLp 2 v)

theorem length_nonneg (v : ι → ℂ) : 0 ≤ length v := norm_nonneg _

theorem length_add (v w : ι → ℂ) : length (v + w) ≤ length v + length w :=
  norm_add_le (WithLp.toLp 2 v) (WithLp.toLp 2 w)

theorem length_sub_le (x y z : ι → ℂ) :
    length (x - z) ≤ length (x - y) + length (y - z) := by
  simpa only [sub_add_sub_cancel] using length_add (x-y) (y-z)

theorem length_smul (c : ℝ) (v : ι → ℂ) : length (c • v) = |c| * length v := by
  rw [length, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, length]

theorem pair_bound (v w : ι → ℂ) : |pair v w| ≤ length v * length w := by
  rw [pair, dotProduct_comm, ← EuclideanSpace.inner_toLp_toLp]
  exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)

theorem pair_sub_left (x y z : ι → ℂ) : pair (x - y) z = pair x z - pair y z := by
  rw [pair, star_sub, sub_dotProduct, Complex.sub_re]
  rfl

theorem pair_sub_right (x y z : ι → ℂ) : pair x (y - z) = pair x y - pair x z := by
  rw [pair, dotProduct_sub, Complex.sub_re]
  rfl

theorem pair_self (v : ι → ℂ) : pair v v = length v ^ 2 := by
  rw [pair, length_sq, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem pair_move {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (v w : ι → ℂ) :
    pair (M *ᵥ v) w = pair v (M *ᵥ w) := by
  rw [pair, Matrix.star_mulVec, hM.eq, ← Matrix.dotProduct_mulVec]
  rfl

variable [DecidableEq ι]

theorem effect_le {M : Matrix ι ι ℂ} (hM : 0 ≤ M) (hM' : M ≤ 1) (v : ι → ℂ) :
    length (M *ᵥ v) ≤ length v := by
  have h₁ := Matrix.nonneg_iff_posSemidef.mp hM
  have h₂ := Matrix.le_iff.mp hM'
  have h := (h₁.conjTranspose_mul_mul_same (1 - M)).add (h₂.conjTranspose_mul_mul_same M)
  rw [h₂.isHermitian.eq, h₁.isHermitian.eq] at h
  have hm : M * M ≤ M := by
    rw [Matrix.le_iff, show M - M * M = (1 - M) * M * (1 - M) + M * (1 - M) * M by noncomm_ring]
    exact h
  have hp := (Matrix.le_iff.mp (hm.trans hM')).dotProduct_mulVec_nonneg v
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, sub_nonneg] at hp
  apply (sq_le_sq₀ (length_nonneg _) (length_nonneg _)).mp
  rw [← pair_self, ← pair_self, pair_move h₁.isHermitian, Matrix.mulVec_mulVec]
  exact (Complex.le_def.mp hp).1

def diag (s : ι → ℝ) : Matrix ι ι ℂ := Matrix.diagonal (fun i => (s i : ℂ))

def root (s : ι → ℝ) := diag (fun i => Real.sqrt (s i))

def Z (s : ι → ℝ) (U : Matrix ι ι ℂ) := root s * U * root s

def avg (s : ι → ℝ) (U : Matrix ι ι ℂ) := localFilter (fun i => s i / (1 - s i)) U

def psi (s : ι → ℝ) (v : ι → ℂ) := diag (fun i => Real.sqrt (s i * (1 - s i))) *ᵥ v

def approx (s : ι → ℝ) (k : ℕ) (v : ι → ℂ) :=
  diag (fun i => filterPolynomial k (s i) * Real.sqrt (1 - s i)) *ᵥ v

def amp (s : ι → ℝ) (k : ℕ) := diag (fun i => a k (s i))

def Y (s : ι → ℝ) (k n : ℕ) :=
  filterPower s n * diag (fun i => filterPolynomial k (s i)) * (1 - diag s)

def Xi (s : ι → ℝ) (T : Matrix ι ι ℂ) (k : ℕ) :=
  (4 : ℝ) • ∑ n ∈ Finset.range k, filterPower s n * (T * Y s k n - Y s k n * T)

theorem diag_mulVec (s : ι → ℝ) (v : ι → ℂ) (i : ι) : (diag s *ᵥ v) i = (s i : ℂ) * v i :=
  Matrix.mulVec_diagonal _ _ _

theorem diag_mul (s t : ι → ℝ) : diag s * diag t = diag (fun i => s i * t i) := by
  simp only [diag, Matrix.diagonal_mul_diagonal, Complex.ofReal_mul]

omit [Fintype ι] in
theorem diag_sub (s t : ι → ℝ) : diag s - diag t = diag (fun i => s i - t i) := by
  simp only [diag, Matrix.diagonal_sub, Complex.ofReal_sub]

theorem psi_flip (s : ι → ℝ) (v : ι → ℂ) : psi (fun i => 1 - s i) v = psi s v := by
  have h (i : ι) : (1 - s i) * s i = s i * (1 - s i) := mul_comm _ _
  simp only [psi, sub_sub_cancel, h]

end CapacityPositivity.FilterVector
end
end


