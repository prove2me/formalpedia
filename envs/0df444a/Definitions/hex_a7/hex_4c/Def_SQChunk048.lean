-- Prove2me | Definitions.hex_a7.hex_4c.Def_SQChunk048
-- name    : SQChunk048
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T00:20:16.791069+00:00
-- url     : https://prove2.me/theorems/a74c4e4c-cd18-517a-95a6-c1f33a2cac72
-- title:
--   SQChunk048
-- statement:
--   SQChunk048 following staged handoff handoffs/squareexp/chunk_48.lean. Square-exponent chunk 48 continuing the OAI SpectralBooks MatrixExponent assembly; depends on published Def_SQChunk009, 012, 035, 038 and predecessor in sequence SQChunk047 now published (job 5f314f4f PUBLISHED tid f3eaf6e9-0eea-5fec-9d88-37b14a91255e). Sandbox-validated under Lean v4.33.1 (sandbox lake build OK 8744 jobs wall 48.2s).
-- source:
--   Local v4.33.1 port; see handoffs/squareexp/chunk_48.lean (gate run142).

import Definitions.hex_05.hex_a4.Def_SQChunk009
import Definitions.hex_97.hex_2a.Def_SQChunk012
import Definitions.hex_42.hex_73.Def_SQChunk035
import Definitions.hex_a2.hex_bb.Def_SQChunk038
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Real.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Bounded

set_option autoImplicit false

/-! unit 0: OAI.LinearAlgebra.MatrixExponent.Sphere.Private.Preparation -/

section
/-!
# Fermionic pairing sums

The recursion pairs the first generator with one of the remaining ones.
Moving the partner left by one position changes its sign. Cancellation
of repeated generators uses a square-zero contraction, even in characteristic two.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Sphere

variable {α R : Type*} [CommRing R]

/-- Sum over deletions of one generator, with alternating signs. -/
def contract (f : α → R) (P : List α → R) : List α → R
  | [] => 0
  | x :: xs => f x * P xs - contract f (fun ys => P (x :: ys)) xs

@[simp] theorem contract_nil (f : α → R) (P : List α → R) : contract f P [] = 0 := rfl

theorem contract_cons (f : α → R) (P : List α → R) (x : α) (xs : List α) :
    contract f P (x :: xs) = f x * P xs - contract f (fun ys => P (x :: ys)) xs := rfl

theorem contract_congr {P Q : List α → R} (f : α → R) (xs : List α)
    (h : ∀ ys : List α, ys.length + 1 = xs.length → P ys = Q ys) :
    contract f P xs = contract f Q xs := by
  induction xs generalizing P Q with
  | nil => rfl
  | cons x xs ih =>
    rw [contract_cons, contract_cons, h xs rfl]
    congr 1
    apply ih
    intro ys hy
    exact h _ (by simp [hy])

private def wickAux (k : α → α → R) : ℕ → List α → R
  | _, [] => 1
  | 0, _ :: _ => 0
  | n + 1, x :: xs => contract (k x) (wickAux k n) xs

/-- The signed perfect matching sum in list order. -/
def wick (k : α → α → R) (xs : List α) : R := wickAux k xs.length xs

private theorem wickAux_eq (k : α → α → R) (n : ℕ) (xs : List α) (hn : xs.length ≤ n) :
    wickAux k n xs = wick k xs := by
  induction n using Nat.strong_induction_on generalizing xs with
  | h n ih =>
    cases xs with
    | nil => simp [wickAux, wick]
    | cons x xs =>
      cases n with
      | zero => simp at hn
      | succ n =>
        simp only [wick, List.length_cons, wickAux]
        apply contract_congr
        intro ys hy
        simp only [List.length_cons] at hn
        rw [ih n (by omega) ys (by omega), ih xs.length (by omega) ys (by omega)]

@[simp] theorem wick_nil (k : α → α → R) : wick k [] = 1 := rfl

theorem wick_cons (k : α → α → R) (x : α) (xs : List α) :
    wick k (x :: xs) = contract (k x) (wick k) xs := by
  change contract (k x) (wickAux k xs.length) xs = _
  exact contract_congr _ _ fun ys hy => wickAux_eq k _ ys (by omega)

@[simp] theorem contract_zero (f : α → R) (xs : List α) :
    contract f (fun _ => 0) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [contract_cons, ih]

theorem contract_scale (f : α → R) (P : List α → R) (c : R) (xs : List α) :
    contract f (fun ys => c * P ys) xs = c * contract f P xs := by
  induction xs generalizing P with
  | nil => simp
  | cons x xs ih =>
    rw [contract_cons, contract_cons, ih (fun ys => P (x :: ys))]
    ring

theorem contract_sub (f : α → R) (P Q : List α → R) (xs : List α) :
    contract f (fun ys => P ys - Q ys) xs = contract f P xs - contract f Q xs := by
  induction xs generalizing P Q with
  | nil => simp
  | cons x xs ih =>
    rw [contract_cons, contract_cons, contract_cons, ih (fun ys => P (x :: ys)) (fun ys => Q (x :: ys))]
    ring

private theorem contract_neg (f : α → R) (P : List α → R) (xs : List α) :
    contract f (fun ys => -P ys) xs = -contract f P xs := by
  simpa using contract_scale f P (-1) xs

private theorem contract_twice (f g : α → R) (P : List α → R) (x : α) (xs : List α) :
    contract f (contract g P) (x :: xs) =
      f x * contract g P xs - g x * contract f P xs +
        contract f (contract g (fun ys => P (x :: ys))) xs := by
  simp only [contract_cons, contract_sub, contract_scale]
  ring

theorem contract_square (f : α → R) (P : List α → R) (xs : List α) :
    contract f (contract f P) xs = 0 := by
  induction xs generalizing P with
  | nil => rfl
  | cons x xs ih => simp only [contract_twice, ih, sub_self, add_zero]

theorem contract_anticomm (f g : α → R) (P : List α → R) (xs : List α) :
    contract f (contract g P) xs = -contract g (contract f P) xs := by
  induction xs generalizing P with
  | nil => simp
  | cons x xs ih => rw [contract_twice, contract_twice, ih]; ring

variable {k : α → α → R}

theorem wick_odd {xs : List α} (h : xs.length % 2 = 1) : wick k xs = 0 := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | h n ih =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      rw [wick_cons, ← contract_zero (k x) xs]
      apply contract_congr
      intro ys hy
      simp only [List.length_cons] at h hn
      exact ih ys.length (by omega) (by omega) rfl

private theorem wick_two (x y : α) (xs : List α) :
    wick k (x :: y :: xs) =
      k x y * wick k xs - contract (k x) (contract (k y) (wick k)) xs := by
  rw [wick_cons, contract_cons, show (fun ys => wick k (y :: ys)) = _ from funext (wick_cons k y)]

private theorem contract_swap (f : α → R) (P : List α → R) (x y : α) (p s : List α)
    (h : ∀ q : List α, q.length ≤ p.length → ∀ t, P (q ++ y :: x :: t) = -P (q ++ x :: y :: t)) :
    contract f P (p ++ y :: x :: s) = -contract f P (p ++ x :: y :: s) := by
  induction p generalizing P with
  | nil =>
    have e : (fun t => P (y :: x :: t)) = (fun t => -P (x :: y :: t)) :=
      funext (h [] le_rfl)
    simp only [List.nil_append, contract_cons, e, contract_neg]
    ring
  | cons z p ih =>
    have e := ih (fun t => P (z :: t)) (fun q hq t => h (z :: q) (by simpa using hq) t)
    simp only [List.cons_append, contract_cons, h p (by simp), e]
    ring

theorem wick_swap (skew : ∀ x y, k y x = -k x y) (p s : List α) (x y : α) :
    wick k (p ++ y :: x :: s) = -wick k (p ++ x :: y :: s) := by
  induction hn : p.length using Nat.strong_induction_on generalizing p s with
  | h n ih =>
    cases p with
    | nil =>
      simp only [List.nil_append, wick_two]
      rw [skew x y, contract_anticomm]
      ring
    | cons z p =>
      simp only [List.cons_append, wick_cons]
      apply contract_swap
      intro q hq t
      exact ih q.length (by simp only [List.length_cons] at hn; omega) q t rfl

private theorem contract_repeat (f : α → R) (P : List α → R) (x : α) (p s : List α)
    (h : ∀ q : List α, q.length ≤ p.length → ∀ t, P (q ++ x :: x :: t) = 0) :
    contract f P (p ++ x :: x :: s) = 0 := by
  induction p generalizing P with
  | nil =>
    have e : (fun t => P (x :: x :: t)) = (fun _ => 0) := funext (h [] le_rfl)
    simp only [List.nil_append, contract_cons, e, contract_zero, sub_zero, sub_self]
  | cons z p ih =>
    have e := ih (fun t => P (z :: t)) (fun q hq t => h (z :: q) (by simpa using hq) t)
    simp only [List.cons_append, contract_cons, h p (by simp), e, mul_zero, sub_self]

private theorem wick_adjacent_repeat (diag : ∀ x, k x x = 0) (p s : List α) (x : α) :
    wick k (p ++ x :: x :: s) = 0 := by
  induction hn : p.length using Nat.strong_induction_on generalizing p s with
  | h n ih =>
    cases p with
    | nil => simp only [List.nil_append, wick_two, diag, zero_mul, contract_square, sub_self]
    | cons z p =>
      simp only [List.cons_append, wick_cons]
      apply contract_repeat
      intro q hq t
      exact ih q.length (by simp only [List.length_cons] at hn; omega) q t rfl

private theorem wick_move (skew : ∀ x y, k y x = -k x y) (p q s : List α) (x : α) :
    wick k (p ++ x :: (q ++ s)) = (-1 : R) ^ q.length * wick k (p ++ (q ++ x :: s)) := by
  induction q generalizing p with
  | nil => simp
  | cons y q ih =>
    have e := ih (p ++ [y])
    simp only [List.append_assoc, List.singleton_append] at e
    rw [List.cons_append, wick_swap skew, e, List.length_cons, pow_succ, List.cons_append]
    ring

theorem wick_repeat (skew : ∀ x y, k y x = -k x y) (diag : ∀ x, k x x = 0)
    (p q s : List α) (x : α) :
    wick k (p ++ x :: (q ++ x :: s)) = 0 := by
  rw [wick_move skew, ← List.append_assoc, wick_adjacent_repeat diag, mul_zero]

theorem wick_swap_blocks (skew : ∀ x y, k y x = -k x y) (p a b s : List α) :
    wick k (p ++ a ++ b ++ s) =
      (-1 : R) ^ (a.length * b.length) * wick k (p ++ b ++ a ++ s) := by
  induction a generalizing p with
  | nil => simp
  | cons x a ih =>
    have e := ih (p ++ [x])
    simp only [List.append_assoc, List.singleton_append] at e
    simp only [List.cons_append] at e
    simp only [List.append_assoc, List.cons_append, List.length_cons, Nat.add_mul, one_mul, pow_add]
    rw [e, wick_move skew, mul_assoc]

/-- Reversing a list exchanges its first and last element, then its second
and penultimate element, and so on. -/
theorem wick_reverse_sign (skew : ∀ x y, k y x = -k x y) (p xs s : List α) :
    wick k (p ++ xs.reverse ++ s) = (-1 : R) ^ (xs.length / 2) * wick k (p ++ xs ++ s) := by
  match xs with
  | [] => simp
  | [_] => simp
  | x :: y :: zs =>
    have e := wick_swap_blocks skew p zs.reverse [y, x] s
    have t := wick_reverse_sign skew (p ++ [y, x]) zs s
    have signo : (-1 : R) ^ (zs.reverse.length * [y, x].length) = 1 := by
      change (-1 : R) ^ (zs.reverse.length * 2) = _
      rw [Nat.mul_comm, pow_mul, neg_one_sq, one_pow]
    rw [signo, one_mul, t] at e
    simp only [List.append_assoc, List.cons_append, List.nil_append] at e
    simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append,
      List.length_cons, show (zs.length + 1 + 1) / 2 = zs.length / 2 + 1 by omega, pow_succ]
    rw [e, wick_swap skew]
    ring

private theorem contract_scale_left (f : α → R) (P : List α → R) (c : R) (xs : List α) :
    contract (fun y => c * f y) P xs = c * contract f P xs := by
  induction xs generalizing P with
  | nil => simp
  | cons x xs ih => rw [contract_cons, contract_cons, ih]; ring

theorem wick_scale_kernel (k : α → α → R) (c : R) (xs : List α) :
    wick (fun x y => c * k x y) xs = c ^ (xs.length / 2) * wick k xs := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | h n ih =>
    match xs with
    | [] => subst n; simp
    | [x] => simp [wick_cons]
    | x :: y :: zs =>
      simp only [List.length_cons] at hn
      rw [wick_cons, wick_cons, contract_scale_left]
      have e : contract (k x) (wick (fun x y => c * k x y)) (y :: zs) =
          contract (k x) (fun us => c ^ (zs.length / 2) * wick k us) (y :: zs) := by
        apply contract_congr
        intro us hu
        simp only [List.length_cons] at hu
        exact ih zs.length (by omega) us (by omega)
      rw [e, contract_scale, show n / 2 = zs.length / 2 + 1 by omega, pow_succ', mul_assoc]

theorem wick_reverse (skew : ∀ x y, k y x = -k x y) (xs : List α) :
    wick k xs.reverse = wick (fun x y => -k x y) xs := by
  simpa using (wick_reverse_sign skew [] xs []).trans (by
    simpa using (wick_scale_kernel k (-1) xs).symm)

end OAI.LinearAlgebra.MatrixExponent.Sphere
end

section
/-!
# Splitting a Wick pairing sum

A partial matching contracts some pairs and applies a residual weight to
the unmatched generators in their original order. The decomposition only
uses commutative ring operations.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Sphere

variable {α R : Type*} [CommRing R]

private def partialAux (k : α → α → R) : ℕ → (List α → R) → List α → R
  | 0, P, xs => P xs
  | _ + 1, P, [] => P []
  | n + 1, P, x :: xs => partialAux k n (fun ys => P (x :: ys)) xs +
      contract (k x) (partialAux k n P) xs

/-- Signed sum over partial matchings, weighted by the residual list. -/
def partialWick (k : α → α → R) (P : List α → R) (xs : List α) : R :=
  partialAux k xs.length P xs

private theorem partialAux_eq (k : α → α → R) (P : List α → R)
    (n : ℕ) (xs : List α) (hn : xs.length ≤ n) :
    partialAux k n P xs = partialWick k P xs := by
  induction n using Nat.strong_induction_on generalizing xs P with
  | h n ih =>
    cases xs with
    | nil => cases n <;> rfl
    | cons x xs =>
      cases n with
      | zero => simp at hn
      | succ n =>
        simp only [List.length_cons] at hn
        simp only [partialWick, List.length_cons, partialAux]
        rw [ih n (by omega) _ xs (by omega)]
        congr 1
        apply contract_congr
        intro ys hy
        rw [ih n (by omega) P ys (by omega), ih xs.length (by omega) P ys (by omega)]

@[simp] theorem partialWick_nil (k : α → α → R) (P : List α → R) :
    partialWick k P [] = P [] := rfl

theorem partialWick_cons (k : α → α → R) (P : List α → R) (x : α) (xs : List α) :
    partialWick k P (x :: xs) = partialWick k (fun ys => P (x :: ys)) xs +
      contract (k x) (partialWick k P) xs := by
  change partialWick k _ xs + contract (k x) (partialAux k xs.length P) xs = _
  congr 1
  exact contract_congr _ _ fun ys hy => partialAux_eq k _ _ ys (by omega)

private theorem contract_add (f : α → R) (P Q : List α → R) (xs : List α) :
    contract f (fun ys => P ys + Q ys) xs = contract f P xs + contract f Q xs := by
  induction xs generalizing P Q with
  | nil => simp
  | cons x xs ih =>
    rw [contract_cons, contract_cons, contract_cons,
      ih (fun ys => P (x :: ys)) (fun ys => Q (x :: ys))]
    ring

private theorem contract_add_left (f g : α → R) (P : List α → R) (xs : List α) :
    contract (fun x => f x + g x) P xs = contract f P xs + contract g P xs := by
  induction xs generalizing P with
  | nil => simp
  | cons x xs ih =>
    rw [contract_cons, contract_cons, contract_cons, ih]
    ring

theorem partialWick_linear (k : α → α → R) (P Q : List α → R) (c : R) (xs : List α) :
    partialWick k (fun t => c * P t - Q t) xs =
      c * partialWick k P xs - partialWick k Q xs := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs P Q with
  | h n ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [List.length_cons] at hn
      have e := ih xs.length (by omega) (fun t => P (x :: t)) (fun t => Q (x :: t)) xs rfl
      have h : contract (k x) (partialWick k (fun t => c * P t - Q t)) xs =
          contract (k x) (fun t => c * partialWick k P t - partialWick k Q t) xs :=
        contract_congr _ _ fun t ht => ih t.length (by omega) P Q t rfl
      simp only [partialWick_cons, e, h, contract_sub, contract_scale]
      ring

/-- Deletion commutes with the partial matching sum because each contracted
pair crosses an unmatched generator with sign one. -/
theorem partialWick_contract (k : α → α → R) (f : α → R) (P : List α → R) (xs : List α) :
    partialWick k (contract f P) xs = contract f (partialWick k P) xs := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs P with
  | h n ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [List.length_cons] at hn
      have e := ih xs.length (by omega) (fun t => P (x :: t)) xs rfl
      have h : contract (k x) (partialWick k (contract f P)) xs =
          contract (k x) (contract f (partialWick k P)) xs :=
        contract_congr _ _ fun t ht => ih t.length (by omega) P t rfl
      simp only [partialWick_cons, contract_cons, partialWick_linear, e, h, contract_add]
      rw [contract_anticomm]
      ring

/-- Choose which pairs use the first kernel. All other pairs use the second. -/
theorem wick_add (k l : α → α → R) (xs : List α) :
    wick (fun x y => k x y + l x y) xs = partialWick k (wick l) xs := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | h n ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [List.length_cons] at hn
      have e (f : α → R) : contract f (wick (fun x y => k x y + l x y)) xs =
          contract f (partialWick k (wick l)) xs :=
        contract_congr _ _ fun t ht => ih t.length (by omega) t rfl
      rw [wick_cons, partialWick_cons, contract_add_left, e, e,
        show (fun t => wick l (x :: t)) = _ from funext (wick_cons l x), partialWick_contract,
        add_comm]

theorem contract_vanish (f : α → R) (P : List α → R) (xs : List α)
    (h : ∀ x ∈ xs, f x = 0) : contract f P xs = 0 := by
  induction xs generalizing P with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at h
    rw [contract_cons, h.1, zero_mul, ih _ h.2, sub_self]

theorem contract_append (f : α → R) (P : List α → R) (xs ys : List α)
    (h : ∀ y ∈ ys, f y = 0) :
    contract f P (xs ++ ys) = contract f (fun t => P (t ++ ys)) xs := by
  induction xs generalizing P with
  | nil => exact contract_vanish f P ys h
  | cons x xs ih => rw [List.cons_append, contract_cons, contract_cons, ih]; rfl

theorem contract_sublist_congr {P Q : List α → R} (f : α → R) (xs : List α)
    (h : ∀ ys : List α, ys.Sublist xs → ys.length + 1 = xs.length → P ys = Q ys) :
    contract f P xs = contract f Q xs := by
  induction xs generalizing P Q with
  | nil => rfl
  | cons x xs ih =>
    rw [contract_cons, contract_cons, h xs (by simp) rfl]
    congr 1
    apply ih
    intro ys hy he
    exact h _ (hy.cons_cons x) (by simp [he])

/-- When no contraction crosses a boundary, the two partial matchings
can be chosen independently. The remaining generators stay in site order. -/
theorem partialWick_append (k : α → α → R) (P : List α → R) (xs ys : List α)
    (h : ∀ x ∈ xs, ∀ y ∈ ys, k x y = 0) :
    partialWick k P (xs ++ ys) =
      partialWick k (fun s => partialWick k (fun t => P (s ++ t)) ys) xs := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs P with
  | h n ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [List.length_cons] at hn
      simp only [List.forall_mem_cons] at h
      rw [List.cons_append, partialWick_cons, partialWick_cons,
        ih xs.length (by omega) _ xs h.2 rfl, contract_append _ _ _ _ h.1]
      congr 1
      apply contract_sublist_congr
      intro t ht he
      exact ih t.length (by omega) P t (fun z hz => h.2 z (ht.subset hz)) rfl

theorem partialWick_vanish (k : α → α → R) (P : List α → R) (xs : List α)
    (h : ∀ x ∈ xs, ∀ y ∈ xs, k x y = 0) : partialWick k P xs = P xs := by
  induction xs generalizing P with
  | nil => rfl
  | cons x xs ih =>
    rw [partialWick_cons, contract_vanish, add_zero, ih]
    · exact fun z hz y hy => h z (by simp [hz]) y (by simp [hy])
    · exact fun y hy => h x (by simp) y (by simp [hy])

/-- Expand only the internal contractions of a single cluster. -/
theorem wick_add_append (k l : α → α → R) (xs ys : List α) (h : ∀ x y, y ∈ ys → k x y = 0) :
    wick (fun x y => k x y + l x y) (xs ++ ys) = partialWick k (fun s => wick l (s ++ ys)) xs := by
  rw [wick_add, partialWick_append _ _ _ _ (fun x _ => h x)]
  simp_rw [partialWick_vanish k _ ys (fun x _ => h x)]

/-- The residual generator list always has the original parity. -/
theorem partialWick_congr (k : α → α → R) {P Q : List α → R} (xs : List α)
    (h : ∀ ys : List α, ys.Sublist xs → ys.length % 2 = xs.length % 2 → P ys = Q ys) :
    partialWick k P xs = partialWick k Q xs := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs P Q with
  | h n ih =>
    cases xs with
    | nil => exact h [] (by simp) rfl
    | cons x xs =>
      simp only [List.length_cons] at hn
      rw [partialWick_cons, partialWick_cons]
      congr 1
      · apply ih xs.length (by omega) xs _ rfl
        intro ys hy he
        exact h _ (hy.cons_cons x) (by simp only [List.length_cons]; omega)
      · apply contract_sublist_congr
        intro ys hy he
        apply ih ys.length (by omega) ys _ rfl
        intro zs hz ht
        exact h zs ((hz.trans hy).cons x) (by simp only [List.length_cons]; omega)

end OAI.LinearAlgebra.MatrixExponent.Sphere
end

section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere

variable {α β ι R : Type*} [CommRing R]

private theorem contract_map (f : α → β) (q : β → R) (P : List β → R) (xs : List α) :
    contract q P (xs.map f) =
      contract (fun x => q (f x)) (fun ys => P (ys.map f)) xs := by
  induction xs generalizing P with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, contract_cons, contract_cons, ih]
    rfl

theorem wick_map (k : β → β → R) (f : α → β) (xs : List α) :
    wick k (xs.map f) = wick (fun x y => k (f x) (f y)) xs := by
  induction h : xs.length using Nat.strong_induction_on generalizing xs with
  | h n ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      rw [List.map_cons, wick_cons, wick_cons, contract_map]
      apply contract_congr
      intro ys hy
      exact ih ys.length (by simp only [List.length_cons] at h; omega) ys rfl

private theorem contract_linear (s : Finset ι) (c : ι → R) (g : ι → α → R)
    (P : List α → R) (xs : List α) :
    contract (fun x => ∑ i ∈ s, c i * g i x) P xs =
      ∑ i ∈ s, c i * contract (g i) P xs := by
  induction xs generalizing P with
  | nil => simp
  | cons x xs ih =>
    simp only [contract_cons, ih, Finset.sum_mul, mul_sub, Finset.sum_sub_distrib, mul_assoc]

/-- Linearity in one row and its corresponding column. -/
theorem wick_linear {k : α → α → R} (skew : ∀ x y, k y x = -k x y)
    {x : α} {s : Finset ι} {c : ι → R} {g : ι → α}
    (hx : ∀ y, k x y = ∑ i ∈ s, c i * k (g i) y) (p q : List α) :
    wick k (p ++ x :: q) = ∑ i ∈ s, c i * wick k (p ++ g i :: q) := by
  have front (y : α) : wick k (p ++ y :: q) =
      (-1 : R) ^ p.length * wick k (y :: (p ++ q)) := by
    simpa using wick_swap_blocks skew [] p [y] q
  simp only [front, wick_cons]
  rw [funext hx, contract_linear, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

end OAI.LinearAlgebra.MatrixExponent.Sphere
end

section
/-! Additive degrees of perfect pairing monomials. -/

namespace OAI.LinearAlgebra.MatrixExponent.Sphere

variable {A R S : Type*} [CommRing R] [CommRing S] {r : ℕ}

abbrev weight (xs : List (A × Mode r)) := energy (xs.map Prod.snd)

theorem weight_cons (x : A × Mode r) (xs : List (A × Mode r)) :
    weight (x :: xs) = 2 * x.2.2 + 1 + weight xs := rfl

private theorem wick_graded (D : ℕ → R → S → Prop)
    (h₀ : ∀ n, D n 0 0) (h₁ : D 0 1 1)
    (hsub : ∀ {n x y z w}, D n x y → D n z w → D n (x - z) (y - w))
    (hmul : ∀ {n m x y z w}, D n x y → D m z w → D (n + m) (x * z) (y * w))
    (k : A × Mode r → A × Mode r → R) (l : A × Mode r → A × Mode r → S)
    (h : ∀ x y, D (x.2.2 + y.2.2 + 1) (k x y) (l x y)) (xs : List (A × Mode r)) :
    D (weight xs / 2) (wick k xs) (wick l xs) := by
  have recu (x : A × Mode r) (ys : List (A × Mode r)) (d : ℕ)
      (P : List (A × Mode r) → R) (Q : List (A × Mode r) → S)
      (hp : ∀ zs : List (A × Mode r), zs.length + 1 = ys.length →
        D ((d + weight zs) / 2) (P zs) (Q zs)) :
      D ((d + weight (x :: ys)) / 2) (contract (k x) P ys) (contract (l x) Q ys) := by
    induction ys generalizing d P Q with
    | nil => exact h₀ _
    | cons y ys ih =>
      rw [contract_cons, contract_cons]
      apply hsub
      · rw [show (d + weight (x :: y :: ys)) / 2 =
          x.2.2 + y.2.2 + 1 + (d + weight ys) / 2 by rw [weight_cons, weight_cons]; omega]
        exact hmul (h x y) (hp ys rfl)
      · rw [show d + weight (x :: y :: ys) = d + (2 * y.2.2 + 1) + weight (x :: ys) by
          simp only [weight_cons]; omega]
        refine ih _ _ _ fun zs hz => ?_
        simpa only [weight_cons, add_assoc] using hp (y :: zs) (by simp [hz])
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | h n ih =>
    cases xs with
    | nil => simpa [weight, energy] using h₁
    | cons x xs =>
      rw [wick_cons, wick_cons, ← zero_add (weight (x :: xs))]
      refine recu _ _ _ _ _ fun ys hy => ?_
      rw [zero_add]
      exact ih ys.length (by simp only [List.length_cons] at hn; omega) ys rfl

theorem wick_scale_energy (k : A × Mode r → A × Mode r → R) (c : R) (xs : List (A × Mode r)) :
    wick (fun x y => c ^ (x.2.2 + y.2.2 + 1) * k x y) xs =
      c ^ (weight xs / 2) * wick k xs := by
  refine wick_graded (fun n a b => a = c ^ n * b) (by simp) (by simp) ?_ ?_ _ k
    (fun _ _ => rfl) xs
  · rintro n _ _ _ _ rfl rfl
    rw [mul_sub]
  · rintro n m _ _ _ _ rfl rfl
    rw [pow_add, mul_mul_mul_comm]

open Polynomial

/-- Two charts of a homogeneous binary form of degree `n`. -/
def BinaryForm (n : ℕ) (p q : R[X]) : Prop := p.natDegree ≤ n ∧ p.reflect n = q

theorem BinaryForm.zero (n : ℕ) : BinaryForm n (0 : R[X]) 0 := by
  simp [BinaryForm]

theorem BinaryForm.const (a : R) : BinaryForm 0 (C a) (C a) := by
  simp [BinaryForm, reflect_C]

theorem BinaryForm.mul {n m : ℕ} {a b p q : R[X]} (h : BinaryForm n a b)
    (h' : BinaryForm m p q) : BinaryForm (n + m) (a * p) (b * q) :=
  ⟨natDegree_mul_le.trans (Nat.add_le_add h.1 h'.1),
    by rw [reflect_mul a p h.1 h'.1, h.2, h'.2]⟩

theorem BinaryForm.pow {n : ℕ} {a b : R[X]} (h : BinaryForm n a b) (k : ℕ) :
    BinaryForm (n * k) (a ^ k) (b ^ k) := by
  induction k with
  | zero => simpa using BinaryForm.const (1 : R)
  | succ k ih => simpa [mul_add, pow_succ] using ih.mul h

theorem wick_form (k l : A × Mode r → A × Mode r → R[X]) (m : ℕ)
    (h : ∀ x y, BinaryForm (m * (x.2.2 + y.2.2 + 1)) (k x y) (l x y)) (xs : List (A × Mode r)) :
    BinaryForm (m * (weight xs / 2)) (wick k xs) (wick l xs) := by
  refine wick_graded (fun n => BinaryForm (m * n)) (fun _ => BinaryForm.zero _)
    (by simpa using BinaryForm.const (1 : R)) ?_ ?_ k l h xs
  · intro n x y z w h₁ h₂
    exact ⟨(natDegree_sub_le x z).trans (max_le h₁.1 h₂.1),
      by rw [reflect_sub, h₁.2, h₂.2]⟩
  · intro n p x y z w h₁ h₂
    rw [mul_add]
    exact h₁.mul h₂

end OAI.LinearAlgebra.MatrixExponent.Sphere
end

section
/-!
# Ordered wedge coordinates

Adjacent swaps contribute minus signs. Vanishing on repeated generators is a
separate condition so normalization is valid also in characteristic two.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Sphere

def Wedge (r : ℕ) := {x : List (Mode r) // x.Pairwise (fun a b => toLex a < toLex b)}

variable {R : Type*} [CommRing R] {r : ℕ}

/-- Every mode contributes an odd amount of doubled energy. -/
theorem energy_mod_two (x : List (Mode r)) : energy x % 2 = x.length % 2 := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    change (2 * a.2 + 1 + energy x) % 2 = (x.length + 1) % 2
    omega

theorem Wedge.nodup (w : Wedge r) : w.val.Nodup :=
  w.property.imp (fun h h' => (ne_of_lt h) (congrArg toLex h'))

def Alternates (φ : List (Mode r) → R) : Prop :=
  (∀ p x y s, φ (p ++ x :: y :: s) = -φ (p ++ y :: x :: s)) ∧
  (∀ p q s x, φ (p ++ x :: (q ++ x :: s)) = 0)

private theorem Alternates.repeat {φ : List (Mode r) → R} (h : Alternates φ)
    (x : List (Mode r)) (hx : ¬x.Nodup) (p : List (Mode r)) : φ (p ++ x) = 0 := by
  induction x generalizing p with
  | nil => exact (hx List.nodup_nil).elim
  | cons a x ih =>
    by_cases ha : a ∈ x
    · obtain ⟨q, s, rfl⟩ := List.append_of_mem ha
      exact h.2 p q s a
    · simpa using ih (fun ht => hx (ht.cons ha)) (p ++ [a])

private theorem perm_sign {x y : List (Mode r)} (h : x.Perm y) :
    ∃ c : R, ∀ φ : List (Mode r) → R, Alternates φ → ∀ p, φ (p ++ x) = c * φ (p ++ y) := by
  induction h with
  | nil => exact ⟨1, fun _ _ _ => (one_mul _).symm⟩
  | cons a _ ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨c, fun φ hφ p => by simpa using hc φ hφ (p ++ [a])⟩
  | swap a b s =>
    exact ⟨-1, fun φ hφ p => by rw [neg_one_mul, hφ.1 p b a s]⟩
  | trans _ _ ih ij =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨d, hd⟩ := ij
    exact ⟨c * d, fun φ hφ p => by rw [hc φ hφ, hd φ hφ, mul_assoc]⟩

/-- The same ordered basis coordinates work for every alternating evaluation. -/
theorem normalize (R : Type*) [CommRing R] {r : ℕ} (x : List (Mode r)) :
    ∃ A : Wedge r →₀ R, (∀ y ∈ A.support, x.Perm y.val) ∧
      ∀ φ : List (Mode r) → R, Alternates φ →
        φ x = Finsupp.linearCombination R (fun y : Wedge r => φ y.val) A := by
  classical
  by_cases hx : x.Nodup
  · let rel (a b : Mode r) := toLex a ≤ toLex b
    have : Std.Total rel := ⟨fun _ _ => le_total _ _⟩
    have : IsTrans _ rel := ⟨fun _ _ _ => le_trans⟩
    have hp := (List.perm_insertionSort rel x).symm
    let w : Wedge r := ⟨_, ((List.pairwise_insertionSort rel x).and (hp.nodup_iff.mp hx)).imp
      (fun h => lt_of_le_of_ne h.1 (toLex.injective.ne h.2))⟩
    obtain ⟨c, hc⟩ := perm_sign (R := R) hp
    refine ⟨Finsupp.single w c, ?_, ?_⟩
    · intro y hy
      rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hy)]
      exact hp
    · intro φ hφ
      rw [Finsupp.linearCombination_single, smul_eq_mul]
      exact hc φ hφ []
  · refine ⟨0, by simp, ?_⟩
    intro φ hφ
    rw [map_zero]
    exact hφ.repeat x hx []

end OAI.LinearAlgebra.MatrixExponent.Sphere
end

section
/-!
# Factoring a Wick sum through an ordered wedge basis

After contracting a partial matching inside a cluster, each remaining
row is a finite linear combination of the center rows. The coefficients
of the resulting ordered wedges are uniform in the exterior list.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Sphere

variable {R α ι : Type*} [CommRing R] {r : ℕ}

private theorem contract_mem (M : Submodule R (ι → R)) (f : α → R) (P : ι → List α → R)
    (xs : List α) (h : ∀ ys : List α, ys.Sublist xs → ys.length + 1 = xs.length →
      (fun i => P i ys) ∈ M) :
    (fun i => contract f (P i) xs) ∈ M := by
  induction xs generalizing P with
  | nil => exact M.zero_mem
  | cons x xs ih =>
    have hc := ih (fun i s => P i (x :: s))
      (fun ys hy he => h (x :: ys) (hy.cons_cons x) (by simp [he]))
    exact M.sub_mem (M.smul_mem (f x) (h xs (by simp) rfl)) hc

theorem partial_mem (M : Submodule R (ι → R)) (k : α → α → R) (P : ι → List α → R)
    (xs : List α) (h : ∀ ys : List α, ys.Sublist xs → (fun i => P i ys) ∈ M) :
    (fun i => partialWick k (P i) xs) ∈ M := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs P with
  | h n ih =>
    cases xs with
    | nil => exact h [] (by simp)
    | cons x xs =>
      simp only [List.length_cons] at hn
      have hu := ih xs.length (by omega) (fun i s => P i (x :: s)) xs
        (fun ys hy => h (x :: ys) (hy.cons_cons x)) rfl
      have hc := contract_mem M (k x) (fun i => partialWick k (P i)) xs
        (fun ys hy he => ih ys.length (by omega) P ys
          (fun zs hz => h zs ((hz.trans hy).cons x)) rfl)
      simp only [partialWick_cons]
      exact M.add_mem hu hc

variable {l : α → α → R}

theorem alternates_map (skew : ∀ x y, l y x = -l x y) (diag : ∀ x, l x x = 0)
    (c : Mode r → α) (ys : List α) :
    Alternates (fun xs => wick l (xs.map c ++ ys)) := by
  constructor
  · intro p x y s
    simpa using wick_swap skew (p.map c) (s.map c ++ ys) (c y) (c x)
  · intro p q s x
    simpa using wick_repeat skew diag (p.map c) (q.map c) (s.map c ++ ys) (c x)

/-- A cluster in a kernel with an internal and a residual part factors
through finitely many basis wedges. Each spectator list may be chosen
after the coefficients have been fixed. -/
theorem wick_factor (k : α → α → R) (skew : ∀ x y, l y x = -l x y)
    (diag : ∀ x, l x x = 0) (c : Mode r → α) (xs : List α)
    (rows : ∀ x ∈ xs, ∃ (s : Finset ℕ) (q : ℕ → R) (g : ℕ → Mode r),
      ∀ y, l x y = ∑ i ∈ s, q i * l (c (g i)) y) :
    ∃ v : Wedge r →₀ R, ∀ ys : List α, (∀ x y, y ∈ ys → k x y = 0) →
      wick (fun x y => k x y + l x y) (xs ++ ys) =
        ∑ z ∈ v.support, v z * wick l (z.val.map c ++ ys) := by
  classical
  let W (u : Wedge r) (ys : List α) := wick l (u.val.map c ++ ys)
  let M := (Finsupp.linearCombination R W).range
  have residual (s : List α) (hs : s ⊆ xs) (p : List (Mode r)) :
      (fun ys => wick l (p.map c ++ s ++ ys)) ∈ M := by
    induction s generalizing p with
    | nil =>
      obtain ⟨v, _, hv⟩ := normalize R p
      refine ⟨v, funext fun ys => ?_⟩
      simpa [W, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply]
        using (hv _ (alternates_map skew diag c ys)).symm
    | cons x s ih =>
      obtain ⟨t, q, g, he⟩ := rows x (hs (by simp))
      have hs' : s ⊆ xs := fun y hy => hs (by simp [hy])
      have hv := M.sum_mem (fun i (_ : i ∈ t) => M.smul_mem (q i) (ih hs' (p ++ [g i])))
      convert hv using 1
      funext ys
      simpa [Finset.sum_apply] using wick_linear skew he (p.map c) (s ++ ys)
  obtain ⟨v, hv⟩ := partial_mem M k (fun ys s => wick l (s ++ ys)) xs
    (fun s hs => residual s hs.subset [])
  refine ⟨v, fun ys h => ?_⟩
  rw [wick_add_append k l xs ys h]
  simpa [W, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply] using
    (congrFun hv ys).symm

end OAI.LinearAlgebra.MatrixExponent.Sphere
end

section
/-!
# Changing generators in a wedge

The expansion in the ordered basis is independent of all spectator
insertions. It preserves length and respects additive energy bounds.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Sphere

variable {R α β : Type*} [CommRing R] {r : ℕ} {k : α → α → R}

theorem wick_alternates (skew : ∀ x y, k y x = -k x y) (diag : ∀ x, k x x = 0)
    (label : Mode r → α) (a b : List α) :
    Alternates (fun xs => wick k (a ++ xs.map label ++ b)) := by
  constructor
  · intro p x y s
    simpa using wick_swap skew (a ++ p.map label) (s.map label ++ b) (label y) (label x)
  · intro p q s x
    simpa using wick_repeat skew diag (a ++ p.map label) (q.map label) (s.map label ++ b) (label x)

theorem substitute_modes (skew : ∀ x y, k y x = -k x y) (diag : ∀ x, k x x = 0)
    (source : β → α) (target : Mode r → α) (bound : β → ℕ)
    (rows : ∀ x, ∃ (s : Finset ℕ) (q : ℕ → R) (g : ℕ → Mode r),
      (∀ i ∈ s, 2 * (g i).2 + 1 ≤ bound x) ∧
      ∀ y, k (source x) y = ∑ i ∈ s, q i * k (target (g i)) y)
    (xs : List β) (p : List (Mode r)) :
    ∃ v : Wedge r →₀ R,
      (∀ y ∈ v.support, energy y.val ≤ energy p + (xs.map bound).sum ∧
        y.val.length = p.length + xs.length) ∧
      ∀ a b : List α, wick k (a ++ p.map target ++ xs.map source ++ b) =
        Finsupp.linearCombination R (fun y : Wedge r => wick k (a ++ y.val.map target ++ b)) v := by
  classical
  induction xs generalizing p with
  | nil =>
    obtain ⟨v, hv, he⟩ := normalize R p
    refine ⟨v, ?_, fun a b => ?_⟩
    · intro y hy
      have h := (hv y hy).symm
      exact ⟨(h.map (fun i => 2 * i.2 + 1)).sum_eq.le, h.length_eq⟩
    · simpa using he _ (wick_alternates skew diag target a b)
  | cons x xs ih =>
    obtain ⟨s, q, g, hb, hrow⟩ := rows x
    choose v hv he using fun i => ih (p ++ [g i])
    refine ⟨∑ i ∈ s, q i • v i, ?_, ?_⟩
    · intro y hy
      rw [Finsupp.mem_support_iff, Finsupp.finsetSum_apply] at hy
      obtain ⟨i, hi, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
      have hiy : y ∈ (v i).support := by
        rw [Finsupp.mem_support_iff]
        intro hy'
        simp [hy'] at hy
      obtain ⟨h₁, h₂⟩ := hv i y hiy
      have := hb i hi
      simp only [energy, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, List.length_append, List.length_cons, List.length_nil] at h₁ h₂ ⊢
      omega
    · intro a b
      have hl := wick_linear skew hrow (a ++ p.map target) (xs.map source ++ b)
      simp only [map_sum, map_smul, smul_eq_mul, ← he]
      simpa using hl

end OAI.LinearAlgebra.MatrixExponent.Sphere
end

/-! # Preparing a coefficient tensor at one auxiliary site -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor

variable {F A : Type} [Field F] [Fintype A] [DecidableEq A] [Nonempty A]

private theorem place_single (U : Tensor F A) (s : A ⊕ Unit) :
    place (fun _ => s) U ≤ 1 := by
  obtain ⟨n, hn⟩ := exists_bound U
  have bound := place_mono (fun _ : A => s) (hn.trans (natCast_le (Nat.le_succ n)))
  have hs : Finset.univ.image (fun _ : A => s) = {s, s} := by
    ext t
    simp [eq_comm]
  rw [← shared_all F (n + 1), place_shared, hs, ← wire, wire_self F s (Nat.succ_pos n)] at bound
  exact bound

variable {g : Tensor F (A ⊕ Unit) →+* ℝ}

theorem preparation (hg : Monotone g) (U : Raw F A) :
    Real.log (g (pad Unit (ofRaw U))) ≤
      ∑ i, dist g (.inl i) (.inr ()) * Real.log (Fintype.card (U.leg i)) := by
  by_cases h : ofRaw U = 0
  · rw [h, (padding Unit).zero, map_zero, Real.log_zero]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (dist_nonneg g hg _ _) (by positivity)
  let p : A → A ⊕ Unit := fun _ => .inr ()
  have h0 := hg (place_single (ofRaw U) (.inr ()))
  have hcost : Real.log (g (place p (ofRaw U))) ≤ 0 :=
    Real.log_nonpos (price_place_pos g hg p h).le (by simpa using h0)
  have hs := (abs_sub_le_iff.mp (price_transport g hg U h Sum.inl p)).1
  rw [place_inl] at hs
  exact (le_sub_iff_add_le.mpr (add_le_of_nonpos_right hcost)).trans hs

/-- Sending all legs of a common binary label costs at least one bit. -/
theorem preparation_lower (hg : Monotone g) {f : Tensor F A →+* ℝ}
    (he : ∀ T, g (pad Unit T) = f T) :
    1 ≤ ∑ i, dist g (.inl i) (.inr ()) := by
  have h := preparation hg (Raw.diag F A (Fin 2))
  rw [he, diag_fin, map_natCast] at h
  change Real.log (2 : ℕ) ≤ ∑ i, dist g (.inl i) (.inr ()) * Real.log (Fintype.card (Fin 2)) at h
  rw [Fintype.card_fin, ← Finset.sum_mul] at h
  exact (le_mul_iff_one_le_left (Real.log_pos (by norm_num))).mp h

end OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor
end

/-! unit 1: OAI.LinearAlgebra.MatrixExponent.Sphere.Seam -/

section
/-! # Scaling, restriction and change of coefficients for pairing sums -/

namespace OAI.LinearAlgebra.MatrixExponent.Sphere

variable {α R S : Type*} [CommRing R] [CommRing S]

private theorem contract_scale_rows (c : R) (f g : α → R) (P : List α → R) (xs : List α) :
    contract (fun x => c * f x * g x) (fun t => (t.map f).prod * P t) xs =
      c * (xs.map f).prod * contract g P xs := by
  induction xs generalizing P with
  | nil => simp
  | cons x xs ih =>
    simp only [contract_cons, List.map_cons, List.prod_cons]
    simp only [mul_assoc (f x)]
    rw [contract_scale, ih (fun t => P (x :: t))]
    ring

/-- Every generator occurs exactly once in each Wick monomial. -/
theorem wick_scale_rows (k : α → α → R) (f : α → R) (xs : List α) :
    wick (fun x y => f x * f y * k x y) xs = (xs.map f).prod * wick k xs := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | h n ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      simp only [List.length_cons] at hn
      rw [wick_cons, wick_cons, List.map_cons, List.prod_cons, ← contract_scale_rows]
      apply contract_congr
      intro ys hy
      exact ih ys.length (by omega) ys rfl

private theorem contract_eq_on (f g : α → R) (P : List α → R) (xs : List α)
    (h : ∀ x ∈ xs, f x = g x) : contract f P xs = contract g P xs := by
  induction xs generalizing P with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at h
    rw [contract_cons, contract_cons, h.1, ih _ h.2]

theorem wick_eq_on (k l : α → α → R) (xs : List α)
    (h : ∀ x ∈ xs, ∀ y ∈ xs, k x y = l x y) : wick k xs = wick l xs := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | h n ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [List.length_cons] at hn
      have head (z : α) (hz : z ∈ xs) : k x z = l x z := h x (by simp) z (by simp [hz])
      rw [wick_cons, wick_cons, contract_eq_on _ _ _ _ head]
      apply contract_sublist_congr
      intro ys hy he
      apply ih ys.length (by omega) ys _ rfl
      intro y h₁ z h₂
      exact h y (List.mem_cons_of_mem _ (hy.subset h₁)) z (List.mem_cons_of_mem _ (hy.subset h₂))

private theorem contract_hom (f : R →+* S) (g : α → R) (P : List α → R) (xs : List α) :
    f (contract g P xs) = contract (fun x => f (g x)) (fun t => f (P t)) xs := by
  induction xs generalizing P with
  | nil => simp
  | cons x xs ih => rw [contract_cons, contract_cons, map_sub, map_mul, ih]

theorem wick_hom (f : R →+* S) (k : α → α → R) (xs : List α) :
    f (wick k xs) = wick (fun x y => f (k x y)) xs := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | h n ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      simp only [List.length_cons] at hn
      rw [wick_cons, wick_cons, contract_hom]
      apply contract_congr
      intro ys hy
      exact ih ys.length (by omega) ys rfl

end OAI.LinearAlgebra.MatrixExponent.Sphere
end

section
/-!
# Number of states at bounded energy

Energy is doubled. Distinct modes give a finite subset of a rectangle.
Bounding the generating function of its powerset avoids infinite products.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Sphere

open Finset Real

abbrev LevelLE (r e : ℕ) := {w : Wedge r // energy w.val ≤ e}

variable {r e : ℕ}

private def modes (r e : ℕ) : Finset (Mode r) := univ ×ˢ range e

private def used (w : LevelLE r e) := w.val.val.toFinset

private theorem used_mem (w : LevelLE r e) : used w ∈ (modes r e).powerset := by
  rw [mem_powerset]
  intro i hi
  have h : 2 * i.2 + 1 ≤ energy w.val.val :=
    List.le_sum_of_mem (List.mem_map_of_mem (List.mem_toFinset.mp hi))
  have := w.property
  simp only [modes, mem_product, mem_univ, true_and, mem_range]
  omega

theorem Wedge.toFinset_injective : Function.Injective (fun w : Wedge r => w.val.toFinset) := by
  intro x y h
  apply Subtype.ext
  apply List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ => (asymm h₁ h₂).elim) x.property y.property
  apply (List.perm_ext_iff_of_nodup x.nodup y.nodup).mpr
  intro i
  exact List.mem_toFinset.symm.trans ((congrArg (i ∈ ·) h).to_iff.trans List.mem_toFinset)

private theorem used_inj : Function.Injective (used (r := r) (e := e)) :=
  fun _ _ h => Subtype.ext (Wedge.toFinset_injective h)

noncomputable instance (r e : ℕ) : Fintype (LevelLE r e) :=
  Fintype.ofInjective (fun w => (⟨used w, used_mem w⟩ : ↥(modes r e).powerset))
    (fun _ _ h => used_inj (congrArg Subtype.val h))

private noncomputable def weightFromDimension (t : ℝ) (j : ℕ) := exp (-t * (2 * j + 1))

private theorem weight_prod (t : ℝ) (w : LevelLE r e) :
    ∏ i ∈ used w, weightFromDimension t i.2 = exp (-t * energy w.val.val) := by
  unfold weightFromDimension
  rw [← exp_sum, ← mul_sum]
  have he := List.sum_toFinset (fun i : Mode r => 2 * i.2 + 1) w.val.nodup
  change ∑ i ∈ used w, (2 * i.2 + 1) = energy w.val.val at he
  rw [← he]
  push_cast
  rfl

private theorem partition_bound (r e : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Fintype.card (LevelLE r e) * exp (-t * e) ≤
      ∏ i ∈ modes r e, (1 + weightFromDimension t i.2) := by
  classical
  let g (a : Finset (Mode r)) := ∏ i ∈ a, weightFromDimension t i.2
  calc
    _ = ∑ _w : LevelLE r e, exp (-t * e) := by simp
    _ ≤ ∑ w : LevelLE r e, g (used w) := by
      apply sum_le_sum
      intro w _
      rw [show g (used w) = _ from weight_prod t w]
      exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr w.property) (neg_nonpos.mpr ht))
    _ = ∑ a ∈ (univ : Finset (LevelLE r e)).image used, g a :=
      (sum_image used_inj.injOn).symm
    _ ≤ ∑ a ∈ (modes r e).powerset, g a := by
      apply sum_le_sum_of_subset_of_nonneg
      · rintro _ ha
        obtain ⟨w, _, rfl⟩ := mem_image.mp ha
        exact used_mem w
      · intro a _ _
        exact prod_nonneg (fun _ _ => exp_nonneg _)
    _ = _ := (prod_one_add _).symm

/-- The exponential weights for one species are bounded by a telescoping sum. -/
private theorem sum_weight (e : ℕ) {t : ℝ} (ht : 0 < t) :
    ∑ j ∈ range e, weightFromDimension t j ≤ 1 / t := by
  apply (le_div_iff₀ ht).mpr
  rw [sum_mul]
  let f (j : ℕ) := exp (-t * j)
  calc
    _ ≤ ∑ j ∈ range e, (f j - f (j + 1)) := by
      apply sum_le_sum
      intro j _
      have h₁ : weightFromDimension t j ≤ f (j + 1) := by
        apply exp_le_exp.mpr
        apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr ht.le)
        push_cast
        linarith
      have h₂ : f (j + 1) * exp t = f j := by
        unfold f
        rw [← exp_add]
        congr 1
        push_cast
        ring
      calc
        _ ≤ f (j + 1) * t := mul_le_mul_of_nonneg_right h₁ ht.le
        _ ≤ f (j + 1) * (exp t - 1) :=
          mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr (add_one_le_exp t)) (exp_nonneg _)
        _ = _ := by rw [mul_sub, h₂, mul_one]
    _ = f 0 - f e := sum_range_sub' _ _
    _ ≤ 1 := by simp [f, exp_nonneg]

private theorem card_bound (r e : ℕ) {t : ℝ} (ht : 0 < t) :
    Fintype.card (LevelLE r e) ≤ exp (r / t + t * e) := by
  rw [exp_add, ← div_le_iff₀ (exp_pos _), div_eq_mul_inv, ← exp_neg, ← neg_mul]
  calc
    _ ≤ ∏ i ∈ modes r e, (1 + weightFromDimension t i.2) := partition_bound r e ht.le
    _ ≤ exp (∑ i ∈ modes r e, weightFromDimension t i.2) := by
      rw [exp_sum]
      apply Finset.prod_le_prod
      · intro i _; unfold weightFromDimension; positivity
      · intro i _; rw [add_comm]; exact add_one_le_exp _
    _ ≤ _ := by
      apply exp_le_exp.mpr
      rw [modes, sum_product]
      simpa [div_eq_mul_inv] using
        mul_le_mul_of_nonneg_left (sum_weight e ht) (Nat.cast_nonneg (α := ℝ) r)

/-- A uniform dimension bound for the direct sum through doubled energy `e`. -/
theorem card_levelLE (r e : ℕ) :
    Fintype.card (LevelLE r e) ≤ exp (2 * sqrt ((r : ℝ) * e)) := by
  rcases eq_or_ne r 0 with rfl | hr
  · simpa [modes] using partition_bound 0 e (le_refl 0)
  rcases eq_or_ne e 0 with rfl | he
  · simpa [modes] using partition_bound r 0 (le_refl 0)
  let z := sqrt ((r : ℝ) * e)
  have hz : 0 < z := by unfold z; positivity
  have he' : (0 : ℝ) < e := by positivity
  have hsq : z ^ 2 = (r : ℝ) * e := sq_sqrt (by positivity)
  have h : (r : ℝ) / (z / e) = z := by
    rw [div_div_eq_mul_div, ← hsq, pow_two, mul_div_cancel_right₀ _ hz.ne']
  simpa only [h, div_mul_cancel₀ _ he'.ne', ← two_mul] using
    card_bound r e (div_pos hz he')

abbrev Level (r e : ℕ) := {w : Wedge r // energy w.val = e}

def Level.include (r e : ℕ) : Level r e ↪ LevelLE r e :=
  ⟨fun w => ⟨w.val, w.property.le⟩,
    fun _ _ h => Subtype.ext (congrArg (fun x : LevelLE r e => x.val) h)⟩

noncomputable instance (r e : ℕ) : Fintype (Level r e) :=
  Fintype.ofInjective (Level.include r e) (Level.include r e).injective

theorem card_level (r e : ℕ) :
    Fintype.card (Level r e) ≤ exp (2 * sqrt ((r : ℝ) * e)) :=
  (Nat.cast_le.mpr (Fintype.card_le_of_injective _ (Level.include r e).injective)).trans
    (card_levelLE r e)

end OAI.LinearAlgebra.MatrixExponent.Sphere
end

section
/-!
# Interleaving copies of one level

Put the modes of each copy in their own residue class. Reversing the
class assignment makes the two total energies add to twice the target.
Keeping the lower one and one orientation bit is an injective encoding.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Sphere
open Finset

private def ordered (s : Finset ℕ) : Wedge 1 :=
  ⟨(s.sort (· ≤ ·)).map (fun k => (0, k)), by
    rw [List.pairwise_map]
    simpa only [Prod.Lex.toLex_lt_toLex, lt_self_iff_false, true_and, false_or] using
      s.sortedLT_sort.pairwise⟩

private theorem ordered_injective : Function.Injective ordered := by
  intro x y h
  simpa [ordered, Function.comp_def] using
    congrArg (fun w : Wedge 1 => (w.val.map Prod.snd).toFinset) h

private theorem energy_ordered (s : Finset ℕ) : energy (ordered s).val = ∑ i ∈ s, (2 * i + 1) := by
  simp only [energy, ordered, List.map_map, Function.comp_def]
  rw [← List.sum_toFinset _ (s.sort_nodup _), sort_toFinset]

variable {m e : ℕ}

private abbrev Index (m : ℕ) := Sigma (fun _ : Fin m => Mode 1)

private def code (π : Equiv.Perm (Fin m)) (i : Index m) := m * i.2.2 + (π i.1).val

private theorem code_injective (π : Equiv.Perm (Fin m)) : Function.Injective (code π) := by
  rintro ⟨i, k⟩ ⟨j, l⟩ h
  change m * k.2 + (π i).val = m * l.2 + (π j).val at h
  have hi := (π i).isLt
  have hj := (π j).isLt
  have hij : i = j := π.injective (Fin.ext (by
    simpa only [Nat.mul_add_mod, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using
      congrArg (· % m) h))
  have hkl : k = l := Prod.ext (Subsingleton.elim _ _) (by
    simpa only [Nat.mul_add_div (by omega : 0 < m), Nat.div_eq_of_lt hi, Nat.div_eq_of_lt hj,
      add_zero] using congrArg (· / m) h)
  rw [hij, hkl]

private def positions (x : Fin m → Level 1 e) : Finset (Index m) :=
  univ.sigma fun i => (x i).val.val.toFinset

private def pack (π : Equiv.Perm (Fin m)) (x : Fin m → Level 1 e) : Wedge 1 :=
  ordered ((positions x).image (code π))

private theorem pack_injective (π : Equiv.Perm (Fin m)) : Function.Injective (pack (e := e) π) := by
  intro x y h
  have hp := image_injective (code_injective π) (ordered_injective h)
  funext i
  apply Subtype.ext
  apply Wedge.toFinset_injective
  ext k
  simpa only [positions, mem_sigma, mem_univ, true_and] using
    (congrArg (fun s : Finset (Index m) => ⟨i, k⟩ ∈ s) hp).to_iff

private theorem energy_pack (x : Fin m → Level 1 e) :
    energy (pack (.refl _) x).val + energy (pack Fin.revPerm x).val = 2 * (m ^ 2 * e) := by
  simp only [pack, energy_ordered, sum_image (code_injective _).injOn, ← sum_add_distrib]
  have he (j : Index m) : 2 * code (.refl _) j + 1 + (2 * code Fin.revPerm j + 1) =
      2 * m * (2 * j.2.2 + 1) := by
    have h : j.1.val + (Fin.revPerm j.1).val + 1 = m := by
      change j.1.val + (m - (j.1.val + 1)) + 1 = m
      have := j.1.isLt
      omega
    unfold code
    simp only [Equiv.refl_apply]
    nlinarith only [h]
  simp_rw [he]
  rw [← mul_sum, positions, sum_sigma]
  have h (i : Fin m) : ∑ k ∈ (x i).val.val.toFinset, (2 * k.2 + 1) = e := by
    rw [List.sum_toFinset _ (x i).val.nodup]
    exact (x i).property
  simp only [h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  ring

private def store (x : Fin m → Level 1 e) : Bool × LevelLE 1 (m ^ 2 * e) :=
  if h : energy (pack (.refl _) x).val ≤ m ^ 2 * e then (false, ⟨pack (.refl _) x, h⟩)
  else (true, ⟨pack Fin.revPerm x, by have := energy_pack x; omega⟩)

private theorem store_injective : Function.Injective (store (m := m) (e := e)) := by
  intro x y h
  unfold store at h
  split_ifs at h
  · exact pack_injective _ (congrArg (fun s => s.2.val) h)
  · cases congrArg Prod.fst h
  · cases congrArg Prod.fst h
  · exact pack_injective _ (congrArg (fun s => s.2.val) h)

theorem largest_level (b : ℕ) :
    ∃ g ≤ b, Fintype.card (LevelLE 1 b) ≤ (b + 1) * Fintype.card (Level 1 g) := by
  let f : LevelLE 1 b → (Σ i : Fin (b + 1), Level 1 i) :=
    fun x => ⟨⟨energy x.val.val, Nat.lt_succ_of_le x.property⟩, ⟨x.val, rfl⟩⟩
  have hf : Function.Injective f :=
    fun _ _ h => Subtype.ext (congrArg (fun x : (Σ i : Fin (b + 1), Level 1 i) => x.2.val) h)
  obtain ⟨j, _, hj⟩ := univ.exists_max_image (fun i : Fin (b + 1) => Fintype.card (Level 1 i))
    univ_nonempty
  refine ⟨j.val, by have := j.isLt; omega, (Fintype.card_le_of_injective f hf).trans ?_⟩
  rw [Fintype.card_sigma]
  simpa using sum_le_card_nsmul univ _ _ hj

/-- Amplification with a loss polynomial in the target energy. -/
theorem interleave_level (m e : ℕ) :
    ∃ g ≤ m ^ 2 * e, Fintype.card (Level 1 e) ^ m ≤ 2 * (m ^ 2 * e + 1) * Fintype.card (Level 1 g) := by
  obtain ⟨g, hg, hb⟩ := largest_level (m ^ 2 * e)
  refine ⟨g, hg, ?_⟩
  have hs := Fintype.card_le_of_injective _ (store_injective (m := m) (e := e))
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, Fintype.card_bool] at hs
  rw [mul_assoc]
  exact hs.trans (Nat.mul_le_mul_left 2 hb)

end OAI.LinearAlgebra.MatrixExponent.Sphere
end

section
/-!
# Fixed-energy codes for station bits

For each bit use either the inner or outer pair of four consecutive modes.
The two choices have equal energy. This gives a quadratic energy bound at
a single integer level without partition asymptotics.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Sphere

private theorem lex_one (a b : Mode 1) : toLex a < toLex b ↔ a.2 < b.2 := by
  rw [Prod.Lex.toLex_lt_toLex, Subsingleton.elim a.1 b.1]
  simp

private theorem length_bound (xs : List (Mode 1)) (n : ℕ)
    (h : xs.Pairwise fun a b => toLex a < toLex b) (hn : ∀ a ∈ xs, n ≤ a.2) :
    xs.length ^ 2 + 2 * n * xs.length ≤ energy xs := by
  induction xs generalizing n with
  | nil => simp [energy]
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.pairwise_cons.mp h
    have h₀ := hn a (by simp)
    have h₁ := ih (n + 1) hl (fun b hb => Nat.succ_le_of_lt
      (lt_of_le_of_lt h₀ ((lex_one a b).mp (ha b hb))))
    change (l.length + 1) ^ 2 + 2 * n * (l.length + 1) ≤ 2 * a.2 + 1 + energy l
    nlinarith only [h₀, h₁]

theorem Wedge.length_sq_le (w : Wedge 1) : w.val.length ^ 2 ≤ energy w.val := by
  simpa using length_bound w.val 0 w.property (by simp)

private def encode : ℕ → List Bool → List (Mode 1)
  | _, [] => []
  | j, b :: l =>
    (0, 4 * j + b.toNat) :: (0, 4 * j + 2 + (!b).toNat) :: encode (j + 1) l

private theorem encode_order (j : ℕ) (l : List Bool) :
    (∀ a ∈ encode j l, 4 * j ≤ a.2) ∧ (encode j l).Pairwise (fun a b => toLex a < toLex b) := by
  induction l generalizing j with
  | nil => simp [encode]
  | cons b l ih =>
    obtain ⟨hl, hp⟩ := ih (j + 1)
    have h₁ : b.toNat ≤ 1 := by cases b <;> decide
    have h₂ : (!b).toNat ≤ 1 := by cases b <;> decide
    simp only [encode, List.forall_mem_cons, List.pairwise_cons]
    refine ⟨⟨by omega, by omega, fun a ha => ?_⟩,
      ⟨by rw [lex_one]; omega, fun a ha => ?_⟩, fun a ha => ?_, hp⟩
    all_goals have := hl a ha
    · omega
    · rw [lex_one]; omega
    · rw [lex_one]; omega

private theorem encode_energy (j : ℕ) (l : List Bool) :
    energy (encode j l) = 8 * l.length ^ 2 + 16 * j * l.length := by
  induction l generalizing j with
  | nil => simp [encode, energy]
  | cons b l ih =>
    change 2 * (4 * j + b.toNat) + 1 + (2 * (4 * j + 2 + (!b).toNat) + 1 + energy (encode (j + 1) l)) = _
    rw [ih, List.length_cons]
    cases b <;> simp <;> ring

private theorem encode_injective (j : ℕ) : Function.Injective (encode j) := by
  intro l l' he
  induction l generalizing j l' with
  | nil => cases l' <;> simp_all [encode]
  | cons b l ih =>
    cases l' with
    | nil => simp [encode] at he
    | cons c l' =>
      simp only [encode, List.cons.injEq, Prod.mk.injEq, true_and] at he
      have : b = c := by cases b <;> cases c <;> simp_all
      rw [this, ih _ he.2.2]

/-- An explicit injection of `n` bits into a single-species level of
physical energy `4n²` (doubled energy `8n²`). -/
def bitCode (n : ℕ) : (Fin n → Bool) ↪ {w : Wedge 1 // energy w.val = 8 * n ^ 2} where
  toFun x := ⟨⟨encode 0 (List.ofFn x), (encode_order _ _).2⟩, by simp [encode_energy]⟩
  inj' _ _ h := List.ofFn_inj.mp (encode_injective 0 (congrArg (fun x => x.val.val) h))

private theorem encode_length (k : ℕ) (xs : List Bool) : (encode k xs).length = 2 * xs.length := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih => simp only [encode, List.length_cons, ih]; omega

theorem bitCode_length {n : ℕ} (x : Fin n → Bool) : (bitCode n x).val.val.length = 2 * n := by
  change (encode 0 (List.ofFn x)).length = _
  rw [encode_length, List.length_ofFn]

private theorem encode_support (k : ℕ) (xs : List Bool) (j : Mode 1) (h : j ∈ encode k xs) :
    j.2 < 4 * (k + xs.length) := by
  induction xs generalizing k with
  | nil => simp [encode] at h
  | cons x xs ih =>
    simp only [encode, List.mem_cons] at h
    rcases h with rfl | rfl | h
    · cases x <;> simp; omega
    · cases x <;> simp <;> omega
    · have := ih _ h
      simp only [List.length_cons]
      omega

theorem bitCode_support {n : ℕ} (x : Fin n → Bool) (j : Mode 1) (h : j ∈ (bitCode n x).val.val) :
    j.2 < 4 * n := by
  simpa using encode_support 0 (List.ofFn x) j h

end OAI.LinearAlgebra.MatrixExponent.Sphere
end

/-!
# Weighted input and output positions for two-site fusion

At doubled energies `e,g` the positions have total weight
`√e + √g`. A slot of weight `t` can be isolated with a test
of doubled energy at most `(√e + √g) * t + 1`.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Width

abbrev Slot := Bool × Mode 1

/-- Input in wedge order, output in dual order. -/
def slots (a b : Wedge 1) : List Slot :=
  a.val.map (false, ·) ++ b.val.reverse.map (true, ·)

private theorem eq_wedge {a b : Wedge 1} (h : ∀ i, i ∈ a.val ↔ i ∈ b.val) : a = b := by
  apply Subtype.ext
  apply List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ => (asymm h₁ h₂).elim) a.property b.property
  exact (List.perm_ext_iff_of_nodup a.nodup b.nodup).mpr h

theorem slots_inj {a b a' b' : Wedge 1} (h : (slots a b).Perm (slots a' b')) :
    a = a' ∧ b = b' := by
  constructor
  · apply eq_wedge
    intro i
    simpa [slots] using h.mem_iff (a := (false, i))
  · apply eq_wedge
    intro i
    simpa [slots] using h.mem_iff (a := (true, i))

theorem slots_nodup (a b : Wedge 1) : (slots a b).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨a.nodup.map (fun _ _ h => congrArg Prod.snd h),
    (List.nodup_reverse.mpr b.nodup).map (fun _ _ h => congrArg Prod.snd h), ?_⟩
  simp

variable (w : Bool → ℝ)

def weight (x : Slot) : ℝ := (2 * (x.2.2 : ℝ) + 1) / w x.1

def other (x : Slot) := ⌊(weight w x * w (!x.1) + 1) / 2⌋₊

def start (x : Slot) := if x.1 then x.2.2 else other w x

def order (x : Slot) := if x.1 then other w x else x.2.2

def cost (x : Slot) := 2 * (start w x + order w x) + 1

theorem weight_pos {x : Slot} (h : 0 < w x.1) : 0 < weight w x :=
  div_pos (by positivity) h

private theorem weight_mul {x : Slot} (h : 0 < w x.1) :
    weight w x * w x.1 = 2 * (x.2.2 : ℝ) + 1 := div_mul_cancel₀ _ h.ne'

theorem same {x y : Slot} (hx : 0 < w x.1) (hs : y.1 = x.1) (h : weight w y ≤ weight w x) :
    y.2.2 ≤ x.2.2 := by
  simp only [weight, hs, div_le_div_iff_of_pos_right hx] at h
  exact_mod_cast (show (y.2.2 : ℝ) ≤ x.2.2 by linarith)

theorem different {x y : Slot} (hy : 0 < w y.1) (hs : y.1 = !x.1)
    (h : weight w y ≤ weight w x) : y.2.2 < other w x := by
  have hl := mul_le_mul_of_nonneg_right h hy.le
  rw [weight_mul w hy, hs] at hl
  have hu := Nat.lt_floor_add_one ((weight w x * w (!x.1) + 1) / 2)
  unfold other
  exact_mod_cast (show (y.2.2 : ℝ) < ⌊(weight w x * w (!x.1) + 1) / 2⌋₊ by linarith)

private theorem cost_le (hw : ∀ i, 0 ≤ w i) {x : Slot} (hx : 0 < w x.1) :
    (cost w x : ℝ) ≤ (w false + w true) * weight w x + 1 := by
  have hother : (other w x : ℝ) ≤ (weight w x * w (!x.1) + 1) / 2 :=
    Nat.floor_le (by have := hw (!x.1); have := weight_pos w hx; positivity)
  have h := weight_mul w hx
  obtain ⟨_ | _, x⟩ := x <;> simp [cost, start, order] at * <;> linarith

private theorem cost_sum (hw : ∀ i, 0 ≤ w i) (xs : List Slot) (hx : ∀ x ∈ xs, 0 < w x.1) :
    ((xs.map (cost w)).sum : ℝ) ≤ (w false + w true) * (xs.map (weight w)).sum + xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at hx
    have h := add_le_add (cost_le w hw hx.1) (ih hx.2)
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, List.length_cons, Nat.cast_one, mul_add]
    linarith

private theorem side_sum (i : Bool) (xs : List (Mode 1)) :
    ((xs.map (i, ·)).map (weight w)).sum = energy xs / w i := by
  induction xs with
  | nil => simp [energy]
  | cons x xs ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, ih]
    simp [weight, energy, add_div]

variable (a b : Wedge 1) (ha : w false = Real.sqrt (energy a.val))
    (hb : w true = Real.sqrt (energy b.val))

include ha hb

theorem slots_valid (x : Slot) (hx : x ∈ slots a b) : 0 < w x.1 := by
  have pos (s : List (Mode 1)) (i : Mode 1) (hi : i ∈ s) : 0 < Real.sqrt (energy s) := by
    have hm : 2 * i.2 + 1 ≤ energy s := List.le_sum_of_mem (List.mem_map_of_mem hi)
    exact Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  simp only [slots, List.mem_append, List.mem_map, List.mem_reverse] at hx
  rcases hx with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · rw [ha]; exact pos _ _ hi
  · rw [hb]; exact pos _ _ hi

theorem slots_weight : ((slots a b).map (weight w)).sum = w false + w true := by
  have he (x : ℕ) : (x : ℝ) / Real.sqrt x = Real.sqrt x := by
    by_cases h : x = 0
    · simp [h]
    · rw [div_eq_iff (by positivity)]
      exact (Real.mul_self_sqrt (by positivity)).symm
  simp only [slots, List.map_append, List.sum_append, side_sum, ha, hb,
    show energy b.val.reverse = energy b.val by simp [energy], he]

theorem slots_cost : (((slots a b).map (cost w)).sum : ℝ) ≤
    (w false + w true) ^ 2 + (w false + w true) := by
  have hp (i : Bool) : 0 ≤ w i := by cases i <;> simp [ha, hb]
  have h := cost_sum w hp _ (slots_valid w a b ha hb)
  rw [slots_weight w a b ha hb, ← pow_two] at h
  refine h.trans (add_le_add_right ?_ _)
  have len (z : Wedge 1) : (z.val.length : ℝ) ≤ Real.sqrt (energy z.val) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    exact_mod_cast z.length_sq_le
  simpa [slots, ha, hb] using add_le_add (len a) (len b)

end OAI.LinearAlgebra.MatrixExponent.Sphere.Width
end

section
/-!
# Sharp common growth rate for one-species levels

The supremum of the normalized log dimensions is finite and positive.
Interleaving a fixed level approaching this supremum works at every
sufficiently large target width, with only logarithmic loss.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Sphere
open Real Filter

private noncomputable def rate (e : ℕ) : ℝ := log (Fintype.card (Level 1 e)) / sqrt e

noncomputable def entropy : ℝ := sSup (Set.range rate)

private theorem coarse (e : ℕ) : log (Fintype.card (Level 1 e)) ≤ 2 * sqrt e := by
  by_cases h : Fintype.card (Level 1 e) = 0
  · simp [h]
  · apply (log_le_iff_le_exp (by exact_mod_cast Nat.pos_of_ne_zero h)).mpr
    simpa using card_level 1 e

private theorem rate_bdd : BddAbove (Set.range rate) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨e, rfl⟩
  by_cases h : e = 0
  · simp [rate, h]
  · exact (div_le_iff₀ (by positivity)).mpr (coarse e)

theorem entropy_pos : 0 < entropy := by
  have h : 1 < Fintype.card (Level 1 8) := by
    have hb := Fintype.card_le_of_injective (bitCode 1) (bitCode 1).injective
    change 2 ≤ Fintype.card (Level 1 8)
    simpa [Fintype.card_fun] using hb
  have hr : 0 < rate 8 := div_pos (log_pos (by exact_mod_cast h)) (by positivity)
  exact hr.trans_le (le_csSup rate_bdd (Set.mem_range_self 8))

theorem entropy_bound (e : ℕ) : log (Fintype.card (Level 1 e)) ≤ entropy * sqrt e := by
  by_cases h : e = 0
  · simpa [h] using coarse e
  · exact (div_le_iff₀ (by positivity)).mp (le_csSup rate_bdd (Set.mem_range_self e))

theorem card_levelLE_exp (e : ℕ) :
    (Fintype.card (LevelLE 1 e) : ℝ) ≤ (e + 1) * exp (entropy * sqrt e) := by
  obtain ⟨g, hg, hb⟩ := largest_level e
  calc
    _ ≤ ((e : ℝ) + 1) * Fintype.card (Level 1 g) := by exact_mod_cast hb
    _ ≤ ((e : ℝ) + 1) * exp (entropy * sqrt g) := by
      gcongr
      exact le_exp_of_log_le (entropy_bound g)
    _ ≤ _ := by have := entropy_pos; gcongr

private theorem negligible (C ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, C + log (2 * (t ^ 2 + 1)) ≤ ε * t := by
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (2 * (C + log 4) / ε),
    isLittleO_log_id_atTop.bound (by positivity : 0 < ε / 4)] with t ht hc hl
  rw [div_le_iff₀ hε] at hc
  have h : log (2 * (t ^ 2 + 1)) ≤ log 4 + 2 * log t := by
    calc
      _ ≤ log (4 * t ^ 2) := log_le_log (by positivity) (by nlinarith)
      _ = _ := by rw [log_mul (by norm_num) (by positivity), log_pow]; norm_num
  simp only [id_eq, norm_eq_abs, abs_of_nonneg (log_nonneg ht), abs_of_nonneg (by linarith : 0 ≤ t)]
    at hl
  linarith

private theorem entropy_reaches {a : ℝ} (ha : 0 < a) (ha' : a < entropy) :
    ∀ᶠ t : ℝ in atTop, ∃ e : ℕ, (e : ℝ) ≤ t ^ 2 ∧ a * t ≤ log (Fintype.card (Level 1 e)) := by
  obtain ⟨_, ⟨e, rfl⟩, he⟩ := exists_lt_of_lt_csSup (Set.range_nonempty rate) ha'
  have hpos : 0 < rate e := ha.trans he
  have he0 : e ≠ 0 := by rintro rfl; simp [rate] at hpos
  have hs : 0 < sqrt (e : ℝ) := by positivity
  have hrate : rate e * sqrt e = log (Fintype.card (Level 1 e)) := div_mul_cancel₀ _ hs.ne'
  have hn : 0 < Fintype.card (Level 1 e) := by
    by_contra! h
    have : Fintype.card (Level 1 e) = 0 := by omega
    simp [rate, this] at hpos
  filter_upwards [eventually_ge_atTop 0,
    negligible (log (Fintype.card (Level 1 e))) (rate e - a) (sub_pos.mpr he)] with t ht hl
  let m := ⌊t / sqrt e⌋₊
  have hu : (m : ℝ) * sqrt e ≤ t := (le_div_iff₀ hs).mp (Nat.floor_le (by positivity))
  have hv : t ≤ ((m : ℝ) + 1) * sqrt e := (div_le_iff₀ hs).mp (Nat.lt_floor_add_one _).le
  have hb : (m : ℝ) ^ 2 * e ≤ t ^ 2 := by
    rw [← sq_sqrt (Nat.cast_nonneg e), ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hu _
  obtain ⟨g, hg, hdim⟩ := interleave_level m e
  refine ⟨g, le_trans (by exact_mod_cast hg) hb, ?_⟩
  have hng : 0 < Fintype.card (Level 1 g) := by
    have := (pow_pos hn m).trans_le hdim
    exact Nat.pos_of_mul_pos_left this
  have hd : (Fintype.card (Level 1 e) : ℝ) ^ m ≤ 2 * (t ^ 2 + 1) * Fintype.card (Level 1 g) := by
    calc
      _ ≤ 2 * ((m : ℝ) ^ 2 * e + 1) * Fintype.card (Level 1 g) := by exact_mod_cast hdim
      _ ≤ _ := by gcongr
  have hlog := log_le_log (by positivity) hd
  rw [log_pow, log_mul (by positivity) (by positivity)] at hlog
  have hlow : rate e * t ≤ ((m : ℝ) + 1) * log (Fintype.card (Level 1 e)) := by
    rw [← hrate, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hv hpos.le
  linarith

/-- One level below any sufficiently large quadratic cutoff nearly attains
the common log-dimension bound at the scale of the cutoff. -/
theorem entropy_attained {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t : ℝ in atTop, ∃ e : ℕ, (e : ℝ) ≤ t ^ 2 ∧
      (entropy - δ) * t ≤ log (Fintype.card (Level 1 e)) := by
  let a := max (entropy - δ) (entropy / 2)
  have ha : 0 < a := (half_pos entropy_pos).trans_le (le_max_right _ _)
  have hb : a < entropy := max_lt (sub_lt_self _ hδ) (half_lt_self entropy_pos)
  filter_upwards [eventually_ge_atTop 0, entropy_reaches ha hb] with t ht h
  obtain ⟨e, he, hd⟩ := h
  exact ⟨e, he, (mul_le_mul_of_nonneg_right (le_max_left _ _) ht).trans hd⟩

end OAI.LinearAlgebra.MatrixExponent.Sphere
end

/-!
# Integral tests for the two-site fusion map

The test with parameters `a,d` represents the Laurent polynomial
`X^(-a-1) (1-X⁻¹)^d`. Its leading positions at zero and one have
indices `a` and `d` respectively.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Width

variable (R : Type*) [CommRing R]

def test (a d : ℕ) (y : Mark 1) : R :=
  ∑ f ∈ Finset.range (d + 1), (-1 : R) ^ f * d.choose f * pairing R (.origin, 0, a + f) y

theorem test_origin (a d : ℕ) (y : Mode 1) : test R a d (.origin, y) = 0 := by
  have he (m : ℕ) : pairing R (.origin, 0, m) (.origin, y) = 0 := by
    change (if 0 = y.1 then (0 : R) else 0) = _
    simp
  simp [test, he]

private theorem test_infinity (a d : ℕ) (y : Mode 1) (hy : y.2 ≤ a) :
    test R a d (.infinity, y) = if a = y.2 then 1 else 0 := by
  have he (m : ℕ) : pairing R (.origin, 0, m) (.infinity, y) =
      if m = y.2 then 1 else 0 := by
    change (if 0 = y.1 then (if m = y.2 then (1 : R) else 0) else 0) = _
    rw [if_pos (Subsingleton.elim _ _)]
  unfold test
  rw [Finset.sum_eq_single 0]
  · simp [he]
  · intro b _ hb
    rw [he, if_neg (by omega), mul_zero]
  · simp

private theorem test_middle (a d : ℕ) (y : Mode 1) (hy : y.2 ≤ d) :
    test R a d (.middle, y) = if d = y.2 then 1 else 0 := by
  have he (m : ℕ) : pairing R (.origin, 0, m) (.middle, y) =
      (-1 : R) ^ y.2 * (m + y.2).choose y.2 := by
    change (if 0 = y.1 then (-1 : R) ^ y.2 * (m + y.2).choose y.2 else 0) = _
    rw [if_pos (Subsingleton.elim _ _)]
  have e : test R a d (.middle, y) = (-1 : R) ^ y.2 * ((-1) ^ d * (a + y.2).choose (d + a)) := by
    unfold test
    rw [← binom_difference, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f _
    have h : (a + f + y.2).choose y.2 = (a + y.2 + f).choose (f + a) := by
      rw [← Nat.choose_symm (by omega : y.2 ≤ a + f + y.2)]
      congr 1 <;> omega
    rw [he, h]
    ring
  rw [e]
  by_cases h : d = y.2
  · rw [h, Nat.add_comm y.2 a, Nat.choose_self, Nat.cast_one, mul_one, ← mul_pow]
    simp
  · rw [if_neg h, Nat.choose_eq_zero_of_lt (by omega : a + y.2 < d + a)]
    simp

def mark (x : Slot) : Mark 1 := (if x.1 then .infinity else .middle, x.2)

private theorem mode_eq (x y : Mode 1) : x = y ↔ x.2 = y.2 :=
  ⟨fun h => congrArg _ h, fun h => Prod.ext (Subsingleton.elim _ _) h⟩

/-- At equal or smaller weight only the designated slot survives. -/
theorem test_pivot (w : Bool → ℝ) (x y : Slot) (hx : 0 < w x.1) (hy : 0 < w y.1)
    (h : weight w y ≤ weight w x) :
    test R (start w x) (order w x) (mark y) = if x = y then 1 else 0 := by
  obtain ⟨_ | _, i⟩ := x <;> obtain ⟨_ | _, j⟩ := y
  · have := same w (y := (false, j)) hx rfl h
    simp [start, order, mark, test_middle _ _ _ _ this, mode_eq]
  · have hl := different w hy rfl h
    simp [start, order, mark, test_infinity _ _ _ _ hl.le, ne_of_gt hl]
  · have hl := different w hy rfl h
    simp [start, order, mark, test_middle _ _ _ _ hl.le, ne_of_gt hl]
  · have := same w (y := (true, j)) hx rfl h
    simp [start, order, mark, test_infinity _ _ _ _ this, mode_eq]

end OAI.LinearAlgebra.MatrixExponent.Sphere.Width
end

/-!
# Transposition at a seam

Evaluate fusion in the ordinary wedge basis by placing the output modes
last, in reverse order. Inversion negates each pairing. Reversing the
entire Wick list then cancels the signs pair by pair. This gives a single
integral lowering operator, with scalar one in every characteristic.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere

variable (R : Type*) [CommRing R] {r : ℕ}

def marks (c : Chart) (x : List (Mode r)) : List (Mark r) := x.map (c, ·)

/-- Matrix entry of the two-site fusion at offsets zero and one.
Contractions to the output block are the two translation coefficients.
Its reversed order gives the ordinary dual wedge pairing. -/
def fusion (a x b : List (Mode r)) : R :=
  wick (pairing R) (marks .origin a ++ marks .middle x ++ marks .infinity b.reverse)

theorem fusion_reflect (a x b : List (Mode r)) :
    fusion R a x b =
      wick (pairing R) (marks .origin b ++ marks .dual x.reverse ++ marks .infinity a.reverse) := by
  let l := marks .origin a ++ marks .middle x ++ marks .infinity b.reverse
  have he : (l.map reflect).reverse =
      marks .origin b ++ marks .dual x.reverse ++ marks .infinity a.reverse := by
    simp [l, marks, List.map_map, Function.comp_def, reflect, Chart.reflect]
  rw [← he, wick_reverse (pairing_skew R), wick_map]
  simp only [pairing_reflect, neg_neg]
  rfl

private theorem transform (x p : List (Mode r)) :
    ∃ g : Wedge r →₀ R,
      (∀ y ∈ g.support, energy y.val ≤ energy p + energy x ∧
        y.val.length = p.length + x.length) ∧
      ∀ a b : List (Mark r),
        wick (pairing R) (a ++ marks .middle p ++ marks .dual x ++ b) =
          Finsupp.linearCombination R
            (fun y : Wedge r => wick (pairing R) (a ++ marks .middle y.val ++ b)) g := by
  refine substitute_modes (pairing_skew R) (pairing_self R)
    (fun i => (.dual, i)) (fun i => (.middle, i)) (fun i => 2 * i.2 + 1) ?_ x p
  intro z
  refine ⟨Finset.range (z.2 + 1), lower R z.2, fun f => (z.1, f), ?_, pairing_lower R z⟩
  simp only [Finset.mem_range]
  omega

/-- Matrix coefficient with a superposition of middle states. -/
def entry (a b : Wedge r) : (Wedge r →₀ R) →ₗ[R] R :=
  Finsupp.linearCombination R (fun x => fusion R a.val x.val b.val)

/-- The same operator transposes every fusion matrix. Each output of a
basis input preserves exterior degree and weakly lowers energy. -/
theorem seam (r : ℕ) :
    ∃ S : (Wedge r →₀ R) →ₗ[R] (Wedge r →₀ R),
      (∀ x y : Wedge r, y ∈ (S (Finsupp.single x 1)).support →
        energy y.val ≤ energy x.val ∧ y.val.length = x.val.length) ∧
      ∀ a b : Wedge r, entry R a b = (entry R b a).comp S := by
  choose g hg he using fun x : Wedge r => transform R x.val.reverse []
  refine ⟨Finsupp.linearCombination R g, ?_, ?_⟩
  · intro x y hy
    simp only [Finsupp.linearCombination_single, one_smul] at hy
    simpa [energy] using hg x y hy
  · intro a b
    apply Finsupp.lhom_ext
    intro x t
    simp only [entry, LinearMap.comp_apply, Finsupp.linearCombination_single, map_smul]
    rw [fusion_reflect]
    simpa only [marks, List.map_nil, List.append_nil, fusion] using
      congrArg (t • ·) (he x (marks .origin b.val) (marks .infinity a.val.reverse))

end OAI.LinearAlgebra.MatrixExponent.Sphere
end

section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere

/-- The empty wedge is the only state at zero energy. -/
def vac (r : ℕ) : Level r 0 := ⟨⟨[], by simp⟩, rfl⟩

theorem eq_vac {r : ℕ} (x : Level r 0) : x = vac r := by
  apply Subtype.ext
  apply Subtype.ext
  have h := x.2
  cases e : x.val.val with
  | nil => rfl
  | cons i s => simp [e, energy] at h

instance (r : ℕ) : Unique (Level r 0) where
  default := vac r
  uniq := eq_vac

end OAI.LinearAlgebra.MatrixExponent.Sphere
end

/-! unit 2: OAI.LinearAlgebra.MatrixExponent.Sphere.Block -/

section
/-!
# Weighted slot selection

A test can pair only with its target or a strictly heavier slot. If the
available weight cannot exceed the target weight, every test in a
nonzero Wick monomial must occupy its target.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Sphere

variable {α β R : Type*} [CommRing R]

theorem contract_skip (f : α → R) (P : List α → R) (s : β → α) (b : List β)
    (l : List α) (h : ∀ p y q, b = p ++ y :: q → f (s y) * P ((p ++ q).map s ++ l) = 0) :
    contract f P (b.map s ++ l) =
      (-1 : R) ^ b.length * contract f (fun xs => P (b.map s ++ xs)) l := by
  induction b generalizing P with
  | nil => simp
  | cons y b ih =>
    have hz := h [] y b rfl
    simp only [List.nil_append] at hz
    have e := ih (fun xs => P (s y :: xs))
      (fun p z q he => h (y :: p) z q (congrArg (y :: ·) he))
    simp only [List.map_cons, List.cons_append, contract_cons, hz, zero_sub, e,
      List.length_cons, pow_succ, mul_neg_one, neg_mul]

variable [DecidableEq β] (k : α → α → R) (t s : β → α) (w : β → ℝ) (valid : β → Prop)
    (hw : ∀ x, valid x → 0 < w x) (ht : ∀ x y, k (t x) (t y) = 0)
    (hp : ∀ x y, valid x → valid y → w y ≤ w x → k (t x) (s y) = if x = y then 1 else 0)

omit [DecidableEq β] in
include ht in
private theorem wick_test (x : β) (a b : List β) :
    wick k ((x :: a).map t ++ b.map s) =
      (-1 : R) ^ a.length * contract (k (t x)) (fun u => wick k (a.map t ++ u)) (b.map s) := by
  rw [List.map_cons, List.cons_append, wick_cons]
  exact contract_skip _ _ t a _ (fun _ _ _ _ => by rw [ht, zero_mul])

include hw ht hp in
private theorem nonzero_perm (a b : List β) (va : ∀ x ∈ a, valid x) (vb : ∀ x ∈ b, valid x)
    (le : (b.map w).sum ≤ (a.map w).sum) (ne : wick k (a.map t ++ b.map s) ≠ 0) :
    a.Perm b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons y b =>
      have hy := hw y (vb y (by simp))
      have h : 0 ≤ (b.map w).sum := List.sum_nonneg (by
        simp only [List.forall_mem_map]
        exact fun z hz => (hw z (vb _ (by simp [hz]))).le)
      simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil] at le
      linarith
  | cons x a ih =>
    by_contra hn
    apply ne
    rw [wick_test k t s ht]
    have v : ∀ p y q, b = p ++ y :: q →
        k (t x) (s y) * wick k (a.map t ++ (p ++ q).map s) = 0 := by
      intro p y q e
      have perm : b.Perm (y :: (p ++ q)) := by rw [e]; exact List.perm_middle
      have bound : w y + ((p ++ q).map w).sum ≤ w x + (a.map w).sum := by
        rw [(perm.map w).sum_eq] at le
        exact le
      have vx := va x (by simp)
      have vy := vb y (perm.mem_iff.mpr (by simp))
      by_cases h : w y < w x
      · have he : x ≠ y := by rintro rfl; exact h.false
        rw [hp x y vx vy h.le, if_neg he, zero_mul]
      by_cases h' : wick k (a.map t ++ (p ++ q).map s) = 0
      · rw [h', mul_zero]
      have e' : a.Perm (p ++ q) := ih _ (fun z hz => va z (by simp [hz]))
        (fun z hz => vb z (perm.mem_iff.mpr (by simp [hz]))) (by linarith) h'
      have he : x ≠ y := by
        rintro rfl
        exact hn ((e'.cons x).trans perm.symm)
      rw [hp x y vx vy (by linarith [(e'.map w).sum_eq]), if_neg he, zero_mul]
    have h := contract_skip (k (t x)) (fun u => wick k (a.map t ++ u)) s b []
      (by simpa only [List.append_nil] using v)
    simp only [List.append_nil, contract_nil, mul_zero] at h
    rw [h, mul_zero]

include hw ht hp in
private theorem wick_diag (a : List β) (va : ∀ x ∈ a, valid x) (ha : a.Nodup) :
    wick k (a.map t ++ a.reverse.map s) = 1 := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    rw [List.nodup_cons] at ha
    rw [List.forall_mem_cons] at va
    rw [wick_test k t s ht, List.reverse_cons, List.map_append, List.map_singleton]
    have v : ∀ p y q, a.reverse = p ++ y :: q →
        k (t x) (s y) * wick k (a.map t ++ ((p ++ q).map s ++ [s x])) = 0 := by
      intro p y q e
      have perm : a.Perm (y :: (p ++ q)) := by
        apply (List.reverse_perm a).symm.trans
        rw [e]
        exact List.perm_middle
      have hy : y ∈ a := perm.mem_iff.mpr (by simp)
      by_cases h : w y ≤ w x
      · have he : x ≠ y := fun e => ha.1 (e ▸ hy)
        rw [hp x y va.1 (va.2 y hy) h, if_neg he, zero_mul]
      let b := (p ++ q) ++ [x]
      have vb : ∀ z ∈ b, valid z := by
        intro z hz
        rcases List.mem_append.mp hz with h₁ | h₂
        · exact va.2 z (perm.mem_iff.mpr (.tail _ h₁))
        · exact (List.mem_singleton.mp h₂).symm ▸ va.1
      have bound : (b.map w).sum ≤ (a.map w).sum := by
        rw [(perm.map w).sum_eq]
        simp only [b, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
          List.map_nil, List.sum_nil]
        linarith
      have z : wick k (a.map t ++ b.map s) = 0 := by
        by_contra he
        have e' := nonzero_perm k t s w valid hw ht hp a b va.2 vb bound he
        exact ha.1 (e'.mem_iff.mpr (by simp [b]))
      simpa only [b, List.map_append, List.map_singleton, mul_zero] using congrArg (k (t x) (s y) * ·) z
    rw [contract_skip _ _ _ _ _ v, List.length_reverse, contract_cons, contract_nil,
      sub_zero, List.append_nil, hp x x va.1 va.1 le_rfl, if_pos rfl, ih va.2 ha.2]
    simp [← mul_pow]

include hw ht hp in
/-- Under a total weight budget, triangular pairings select precisely
the target slot list. Reversing the tests cancels the pairing signs. -/
theorem wick_pivot (a b : List β) (va : ∀ x ∈ a, valid x) (vb : ∀ x ∈ b, valid x)
    (ha : a.Nodup) (hc : a.Perm b → a = b) (le : (b.map w).sum ≤ (a.map w).sum) :
    wick k (a.reverse.map t ++ b.map s) = if a = b then 1 else 0 := by
  have vr : ∀ x ∈ a.reverse, valid x := by simpa using va
  by_cases he : a = b
  · subst b
    simpa using wick_diag k t s w valid hw ht hp a.reverse vr ((List.reverse_perm a).nodup_iff.mpr ha)
  rw [if_neg he]
  by_contra hn
  have e := nonzero_perm k t s w valid hw ht hp a.reverse b vr vb (by simpa using le) hn
  exact he (hc ((List.reverse_perm a).symm.trans e))

end OAI.LinearAlgebra.MatrixExponent.Sphere
end

section
/-!
# Wedge duality

Reversing the second list of modes gives the ordinary Kronecker pairing
on the ordered wedge basis.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Sphere

variable {α R : Type*} [CommRing R] {r : ℕ} {k : α → α → R}

private theorem contract_last (f : α → R) (P : List α → R) (p : List α) (y : α)
    (h : ∀ z ∈ p, f z = 0) :
    contract f P (p ++ [y]) = (-1 : R) ^ p.length * (f y * P p) := by
  induction p generalizing P with
  | nil => simp [contract_cons]
  | cons x p ih =>
    simp only [List.forall_mem_cons] at h
    rw [List.cons_append, contract_cons, h.1, zero_mul, zero_sub, ih _ h.2,
      List.length_cons, pow_succ, mul_neg_one, neg_mul]

/-- Only the last position can pair with the first. An odd residual
length contributes zero, so no sign survives. -/
theorem wick_last (x y : α) (p : List α) (h : ∀ z ∈ p, k x z = 0) :
    wick k (x :: (p ++ [y])) = k x y * wick k p := by
  rw [wick_cons, contract_last _ _ _ _ h]
  by_cases he : p.length % 2 = 1
  · rw [wick_odd he, mul_zero, mul_zero]
  · have e : Even p.length := ⟨p.length / 2, by omega⟩
    rw [e.neg_one_pow, one_mul]

theorem wick_unpaired (skew : ∀ x y, k y x = -k x y)
    (p s : List α) (x : α) (h : ∀ y ∈ p ++ s, k x y = 0) :
    wick k (p ++ x :: s) = 0 := by
  have e := wick_swap_blocks skew [] p [x] s
  simp only [List.nil_append, List.append_assoc, List.singleton_append] at e
  rw [e, List.cons_append, wick_cons, contract_vanish _ _ _ h, mul_zero]

theorem wick_dual (skew : ∀ x y, k y x = -k x y) (A B : Mode r → α)
    (hA : ∀ x y, k (A x) (A y) = 0) (hB : ∀ x y, k (B x) (B y) = 0)
    (hAB : ∀ x y, k (A x) (B y) = if x = y then 1 else 0)
    (a b : Wedge r) :
    wick k (a.val.map A ++ b.val.reverse.map B) = if a.val = b.val then 1 else 0 := by
  have left (x : Mode r) (a b : List (Mode r)) (hx : x ∉ b) :
      ∀ z ∈ a.map A ++ b.reverse.map B, k (A x) z = 0 := by
    simp only [List.forall_mem_append, List.forall_mem_map, List.mem_reverse]
    refine ⟨fun z _ => hA _ _, fun z hz => ?_⟩
    rw [hAB, if_neg (show x ≠ z from fun e => hx (e ▸ hz))]
  have right (y : Mode r) (a b : List (Mode r)) (hy : y ∉ a) :
      wick k (a.map A ++ (y :: b).reverse.map B) = 0 := by
    rw [List.reverse_cons, List.map_append, List.map_singleton, ← List.append_assoc]
    apply wick_unpaired skew
    simp only [List.append_nil, List.forall_mem_append, List.forall_mem_map, List.mem_reverse]
    refine ⟨fun z hz => ?_, fun z _ => hB _ _⟩
    rw [skew, hAB, if_neg (show z ≠ y from fun e => hy (e ▸ hz)), neg_zero]
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  change wick k (a.map A ++ b.reverse.map B) = if a = b then 1 else 0
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simp
    | cons y b => rw [right _ _ _ (by simp)]; simp
  | cons x a ih =>
    cases b with
    | nil =>
      rw [List.map_cons, List.cons_append, wick_cons, contract_vanish _ _ _ (left _ _ _ (by simp))]
      simp
    | cons y b =>
      rw [List.pairwise_cons] at ha hb
      rcases lt_trichotomy (toLex x) (toLex y) with h | h | h
      · have hx : x ∉ y :: b := by
          simp only [List.mem_cons, not_or]
          exact ⟨fun e => h.ne (congrArg toLex e), fun e => h.asymm (hb.1 _ e)⟩
        rw [List.map_cons, List.cons_append, wick_cons, contract_vanish _ _ _ (left _ _ _ hx)]
        simp [show x ≠ y from fun e => hx (by simp [e])]
      · have h' := toLex.injective h
        subst y
        have hx : x ∉ b := fun e => (hb.1 _ e).false
        rw [List.map_cons, List.cons_append, List.reverse_cons, List.map_append, ← List.append_assoc,
          List.map_singleton, wick_last _ _ _ (left _ _ _ hx), hAB, if_pos rfl, one_mul, ih ha.2 b hb.2]
        simp
      · have hy : y ∉ x :: a := by
          simp only [List.mem_cons, not_or]
          exact ⟨fun e => h.ne (congrArg toLex e), fun e => h.asymm (ha.1 _ e)⟩
        rw [right _ _ _ hy]
        simp [show x ≠ y from fun e => hy (by simp [e])]

theorem fusion_empty (R : Type*) [CommRing R] {r : ℕ} (a b : Wedge r) :
    fusion R a.val [] b.val = if a.val = b.val then 1 else 0 := by
  simp only [fusion, marks, List.map_nil, List.append_nil]
  apply wick_dual (pairing_skew R)
  · intro x y
    change (if x.1 = y.1 then (0 : R) else 0) = 0
    simp
  · intro x y
    change (if x.1 = y.1 then (0 : R) else 0) = 0
    simp
  · intro x y
    change (if x.1 = y.1 then (if x.2 = y.2 then (1 : R) else 0) else 0) = _
    simp only [Prod.ext_iff, ite_and]

end OAI.LinearAlgebra.MatrixExponent.Sphere
end

section
/-!
# Auxiliary marks of bounded weight

A probe is an even ordered subset of the auxiliary marks, with just the
lowest mode at each selected mark. Removing all probe-probe contractions
uses only shorter probe lists. Linear combinations then implement arbitrary
covectors. Kronecker covectors detect a longest nonzero word.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Sphere

open Finset

abbrev Probe (n d : ℕ) :=
  {w : Wedge n // (∀ x ∈ w.val, x.2 = 0) ∧ w.val.length ≤ d ∧ w.val.length % 2 = 0}

variable {F A I : Type*} [Field F] {n d : ℕ}

def mark (a : A → F × ℕ) (i : A) : Site F 1 := ((a i).1, 0, (a i).2)

def probeEval (a : A → F × ℕ) (z : Fin n → F) (w : Probe n d) (xs : List A) : F :=
  wick fieldKernel (w.val.val.map (fun j => (z j.1, 0, j.2)) ++ xs.map (mark a))

private theorem ordered_mem (a : A → F × ℕ) (z : Fin n → F) (xs : I → List A)
    (M : Submodule F (I → F)) (heven : ∀ i, (xs i).length % 2 = 0)
    (hM : ∀ w : Probe n d, (fun i => probeEval a z w (xs i)) ∈ M)
    (p : List (Fin n)) (hp : p.length ≤ d) :
    (fun i => wick fieldKernel (p.map (fun j => (z j, 0, 0)) ++ (xs i).map (mark a))) ∈ M := by
  classical
  by_cases ho : p.length % 2 = 0
  · let q := p.map (fun j => (j, 0))
    let g (j : Mode n) : Site F 1 := (z j.1, 0, j.2)
    obtain ⟨v, hv, h⟩ := normalize F q
    have ok (w : Wedge n) (hw : w ∈ v.support) :
        (fun i => wick fieldKernel (w.val.map g ++ (xs i).map (mark a))) ∈ M := by
      have hperm := hv w hw
      have hl : w.val.length = p.length := by rw [← hperm.length_eq]; simp [q]
      have hz (x) (hx : x ∈ w.val) : x.2 = 0 := by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp (hperm.mem_iff.mpr hx)
        rfl
      exact hM ⟨w, hz, hl.trans_le hp, by rw [hl, ho]⟩
    convert M.sum_mem (fun w hw => M.smul_mem (v w) (ok w hw)) using 1
    funext i
    simpa [q, g, Function.comp_def, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply]
      using h _ (alternates_map fieldKernel_skew fieldKernel_self g ((xs i).map (mark a)))
  · convert M.zero_mem using 1
    funext i
    apply wick_odd
    simp only [List.length_append, List.length_map]
    have := heven i
    omega

private abbrev Entry (A F : Type*) := (A → F) ⊕ A

private def test (a : A → F × ℕ) : Entry A F → Entry A F → F
  | .inl _, .inl _ => 0
  | .inl f, .inr j => -f j
  | .inr j, .inl f => f j
  | .inr i, .inr j => fieldKernel (mark a i) (mark a j)

private theorem test_skew (a : A → F × ℕ) (x y : Entry A F) :
    test a y x = - test a x y := by
  cases x <;> cases y <;> simp [test]
  exact fieldKernel_skew _ _

private def pole (a : A → F × ℕ) (z : F) (i : A) : F :=
  (z - (a i).1)⁻¹ ^ ((a i).2 + 1)

private theorem pole_eq (a : A → F × ℕ) (z : F) (i : A) :
    fieldKernel (mark a i) (z, 0, 0) = pole a z i := by
  simp [fieldKernel, coeff, mark, pole]

private theorem remove_pairs (a : A → F × ℕ) (z : Fin n → F) (xs : I → List A)
    (M : Submodule F (I → F)) (heven : ∀ i, (xs i).length % 2 = 0)
    (hM : ∀ w : Probe n d, (fun i => probeEval a z w (xs i)) ∈ M)
    (p : List (Fin n)) (hp : p.length ≤ d) :
    (fun i => wick (test a)
      (p.map (fun j => .inl (pole a (z j))) ++ (xs i).map .inr)) ∈ M := by
  let f : Fin n ⊕ A → Site F 1 := Sum.elim (fun j => (z j, 0, 0)) (mark a)
  let g : Fin n ⊕ A → Entry A F := Sum.elim (fun j => .inl (pole a (z j))) .inr
  let k x y := fieldKernel (f x) (f y)
  let l x y := test a (g x) (g y) - k x y
  let X (i : I) : List (Fin n ⊕ A) := (xs i).map .inr
  let Y : List (Fin n ⊕ A) := p.map .inl
  have skip (i : I) (x y : Fin n ⊕ A) (hy : y ∈ X i) : l x y = 0 := by
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hy
    cases x with
    | inl j =>
      change -pole a (z j) s - fieldKernel (z j, 0, 0) (mark a s) = 0
      rw [fieldKernel_skew, pole_eq, sub_self]
    | inr j => exact sub_self _
  have hv := partial_mem M l (fun i q => wick k (q ++ X i)) Y (by
    intro q hq
    obtain ⟨q, hqp, rfl⟩ := List.sublist_map_iff.mp hq
    have hw := ordered_mem a z xs M heven hM q (hqp.length_le.trans hp)
    convert hw using 1
    funext i
    unfold k
    rw [← wick_map fieldKernel f]
    simp [X, f, Function.comp_def])
  convert hv using 1
  funext i
  rw [← wick_add_append l k _ _ (skip i)]
  simp only [l, sub_add_cancel]
  rw [← wick_map (test a) g]
  simp [X, Y, g, Function.comp_def]

private theorem covectors_mem (a : A → F × ℕ) (z : Fin n → F) (xs : I → List A)
    (M : Submodule F (I → F)) (heven : ∀ i, (xs i).length % 2 = 0)
    (hM : ∀ w : Probe n d, (fun i => probeEval a z w (xs i)) ∈ M)
    (q : List (A → F)) (hc : ∀ f ∈ q, f ∈ Submodule.span F (Set.range (fun j => pole a (z j))))
    (p : List (Fin n)) (hp : p.length + q.length ≤ d) :
    (fun i => wick (test a) (p.map (fun j => .inl (pole a (z j))) ++ q.map .inl ++
      (xs i).map .inr)) ∈ M := by
  classical
  induction q generalizing p with
  | nil => simpa using remove_pairs a z xs M heven hM p hp
  | cons f q ih =>
    obtain ⟨hf, hq⟩ := List.forall_mem_cons.mp hc
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hf
    have he (s : Entry A F) :
        test a (.inl f) s = ∑ j, c j * test a (.inl (pole a (z j))) s := by
      cases s with
      | inl _ => simp [test]
      | inr i =>
        simpa [test, Finset.sum_apply] using congrArg Neg.neg (congrFun hc.symm i)
    have hj (j : Fin n) : (p ++ [j]).length + q.length ≤ d := by
      simp only [List.length_cons, List.length_append, List.length_nil] at hp ⊢
      omega
    convert M.sum_mem (fun j (_ : j ∈ univ) => M.smul_mem (c j) (ih hq _ (hj j))) using 1
    funext i
    simpa [Finset.sum_apply] using wick_linear (test_skew a) he
      (p.map (fun j => .inl (pole a (z j)))) (q.map .inl ++ (xs i).map .inr)

private def delta [DecidableEq A] (i j : A) : F := if i = j then -1 else 0

private def dualRow [DecidableEq A] (i : A) : Entry A F := .inl (delta i)

private theorem detect_self [DecidableEq A] (a : A → F × ℕ) (s : List A) (hs : s.Nodup) :
    wick (test a) (s.map dualRow ++ s.reverse.map .inr) = 1 := by
  induction s with
  | nil => simp
  | cons x s ih =>
    rw [List.nodup_cons] at hs
    rw [List.map_cons, List.cons_append, List.reverse_cons, List.map_append, ← List.append_assoc,
      List.map_singleton, wick_last, ih hs.2, mul_one]
    · simp [test, dualRow, delta]
    · simp only [List.forall_mem_append, List.forall_mem_map, List.mem_reverse]
      refine ⟨fun _ _ => rfl, fun b hb => ?_⟩
      have h : x ≠ b := fun e => hs.1 (e ▸ hb)
      simp [test, dualRow, delta, h]

private theorem detect_other [DecidableEq A] (a : A → F × ℕ) (s t : List A) (h : ¬s ⊆ t) :
    wick (test a) (s.reverse.map dualRow ++ t.map .inr) = 0 := by
  obtain ⟨x, hx, hy⟩ : ∃ x, x ∈ s ∧ x ∉ t := by simpa [List.subset_def, not_forall] using h
  obtain ⟨p, q, he⟩ := List.append_of_mem (List.mem_reverse.mpr hx)
  rw [he, List.map_append, List.map_cons, List.append_assoc, List.cons_append]
  apply wick_unpaired (test_skew a)
  simp only [List.forall_mem_append, List.forall_mem_map]
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun b hb => ?_⟩
  have hn : x ≠ b := fun e => hy (e ▸ hb)
  simp [test, dualRow, delta, hn]

private theorem probe_span [Fintype I]
    (a : A → F × ℕ) (z : Fin n → F) (xs : I → List A)
    (hc : Submodule.span F (Set.range (fun j => pole a (z j))) = ⊤)
    (heven : ∀ i, (xs i).length % 2 = 0) (hw : ∀ i, (xs i).length ≤ d)
    (hn : ∀ i, (xs i).Nodup) (hinj : ∀ i j, (xs i).Perm (xs j) → i = j) :
    Submodule.span F (Set.range (fun (w : Probe n d) i => probeEval a z w (xs i))) = ⊤ := by
  classical
  apply span_of_separates
  intro c h
  by_contra hne
  let s := univ.filter fun i => c i ≠ 0
  have hs : s.Nonempty := by
    contrapose! hne
    funext i
    have : i ∉ s := by rw [hne]; simp
    simpa [s] using this
  obtain ⟨i, hi, hmax⟩ := s.exists_max_image (fun j => (xs j).length) hs
  let L : (I → F) →ₗ[F] F :=
    { toFun := fun x => ∑ j, c j * x j
      map_add' := by intros; simp [mul_add, sum_add_distrib]
      map_smul' := by intros; simp [Finset.mul_sum, mul_left_comm] }
  have hM (w : Probe n d) : (fun j => probeEval a z w (xs j)) ∈ L.ker := h w
  have h' := covectors_mem a z xs L.ker heven hM ((xs i).reverse.map delta)
    (by rw [hc]; simp) []
    (by simpa using hw i)
  simp only [List.map_nil, List.nil_append, List.map_map, Function.comp_def] at h'
  change (∑ j, c j * wick (test a) ((xs i).reverse.map dualRow ++ (xs j).map .inr)) = 0 at h'
  have he : wick (test a) ((xs i).reverse.map dualRow ++ (xs i).map .inr) = 1 := by
    simpa using detect_self a (xs i).reverse (List.nodup_reverse.mpr (hn i))
  rw [Fintype.sum_eq_single i, he, mul_one] at h'
  · exact (mem_filter.mp hi).2 h'
  · intro j hj
    by_cases hz : c j = 0
    · simp [hz]
    · have hnsub : ¬ xs i ⊆ xs j := fun sub =>
        hj (hinj i j (((hn i).subperm sub).perm_of_length_le
          (hmax j (mem_filter.mpr ⟨mem_univ _, hz⟩)))).symm
      rw [detect_other a _ _ hnsub, mul_zero]

/-- One mode at each of the prescribed auxiliary positions suffices to
realize every even form on a family of distinct ordered monomials. -/
theorem auxiliary_marks [Fintype A] [Fintype I] (a : A ↪ F × ℕ) (z : Fin n ↪ F) (q : ℕ)
    (ha : ∀ i, (a i).2 < q) (hz : ∀ j i, z j ≠ (a i).1)
    (hcard : (1 + Fintype.card A) * q < n)
    (xs : I → List A) (hw : ∀ i, (xs i).length ≤ d)
    (hn : ∀ i, (xs i).Nodup) (hinj : ∀ i j, (xs i).Perm (xs j) → i = j)
    (v : I → F) (hv : ∀ i, (xs i).length % 2 = 1 → v i = 0) :
    ∃ c : Probe n d →₀ F, ∀ i, ∑ w ∈ c.support, c w * probeEval a z w (xs i) = v i := by
  classical
  let E := {i : I // (xs i).length % 2 = 0}
  have hc : Submodule.span F (Set.range (fun j => pole a (z j))) = ⊤ :=
    cauchy_span a z q ha hz (by simpa using hcard)
  let T (w : Probe n d) (j : E) := probeEval a z w (xs j.val)
  have h : (fun j : E => v j.val) ∈ (Finsupp.linearCombination F T).range := by
    rw [Finsupp.range_linearCombination, probe_span a z (fun j : E => xs j.val) hc
      (fun j => j.property) (fun j => hw j.val) (fun j => hn j.val)
      (fun i j he => Subtype.ext (hinj i.val j.val he))]
    trivial
  obtain ⟨c, hc⟩ := h
  refine ⟨c, fun i => ?_⟩
  by_cases hi : (xs i).length % 2 = 0
  · simpa [T, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply] using
      congrFun hc ⟨i, hi⟩
  · rw [hv i (by omega)]
    apply sum_eq_zero
    intro w _
    have he : probeEval a z w (xs i) = 0 := by
      apply wick_odd
      simp only [List.length_append, List.length_map]
      have := w.property.2.2
      omega
    rw [he, mul_zero]

/-- A triangular family of interpolated covectors detects one monomial
under a total weight budget. Values on heavier slots are unrestricted. -/
theorem weighted_probe [DecidableEq A] (a : A → F × ℕ) (z : Fin n → F) (w : A → ℝ)
    (hw : ∀ i, 0 < w i) (xs : List A) (hn : xs.Nodup) (hl : xs.length ≤ d)
    (he : xs.length % 2 = 0) (row : A → A → F)
    (hr : ∀ i j, w j ≤ w i → -row i j = if i = j then 1 else 0)
    (hc : ∀ i ∈ xs, ∃ c : Fin n → F, ∀ j, ∑ k, c k * (z k - (a j).1)⁻¹ ^ ((a j).2 + 1) = row i j) :
    ∃ c : Probe n d →₀ F, ∀ ys : List A, (xs.Perm ys → xs = ys) →
      (ys.map w).sum ≤ (xs.map w).sum →
      ∑ p ∈ c.support, c p * probeEval a z p ys = if xs = ys then 1 else 0 := by
  classical
  let E := {s : List A // s.length % 2 = 0}
  let T (p : Probe n d) (ys : E) := probeEval a z p ys.val
  let M := (Finsupp.linearCombination F T).range
  have hM (p : Probe n d) : T p ∈ M := by
    refine ⟨Finsupp.single p 1, ?_⟩
    simp
  have mem : ∀ f ∈ xs.reverse.map row, f ∈ Submodule.span F (Set.range (fun j => pole a (z j))) := by
    simp only [List.forall_mem_map, List.mem_reverse]
    intro i hi
    obtain ⟨c, he⟩ := hc i hi
    refine (Submodule.mem_span_range_iff_exists_fun F).mpr ⟨c, funext fun j => ?_⟩
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, pole] using he j
  obtain ⟨c, h⟩ := covectors_mem a z (fun y : E => y.val) M (fun y => y.property)
    hM (xs.reverse.map row) mem [] (by simpa using hl)
  refine ⟨c, fun ys hp hs => ?_⟩
  by_cases hy : ys.length % 2 = 0
  · have piv := wick_pivot (test a) (fun i => .inl (row i)) .inr w (fun _ => True)
      (fun i _ => hw i) (fun _ _ => rfl) (fun i j _ _ => hr i j)
      xs ys (by simp) (by simp) hn hp hs
    rw [← piv]
    simpa [T, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Function.comp_def]
      using congrFun h ⟨ys, hy⟩
  · have ne : xs ≠ ys := fun e => hy (e ▸ he)
    rw [if_neg ne]
    refine sum_eq_zero fun p _ => mul_eq_zero_of_right _ ?_
    apply wick_odd
    simp only [List.length_append, List.length_map]
    have := p.property.2.2
    omega

universe u

/-- A finite extension and one set of auxiliary marks work simultaneously
for all even forms and all prescribed length bounds on these modes. -/
theorem probe_extension {F : Type u} [Field F] [Fintype A] (a : A ↪ F × ℕ) (q n : ℕ)
    (ha : ∀ i, (a i).2 < q) (hcard : (1 + Fintype.card A) * q < n) :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra F K) (_ : Module.Finite F K)
      (z : Fin n ↪ K),
      (∀ j i, z j ≠ algebraMap F K (a i).1) ∧
      ∀ (I : Type*) (_ : Fintype I) (xs : I → List A) (d : ℕ),
        (∀ i, (xs i).length ≤ d) → (∀ i, (xs i).Nodup) →
        (∀ i j, (xs i).Perm (xs j) → i = j) → ∀ (v : I → K),
        (∀ i, (xs i).length % 2 = 1 → v i = 0) →
        ∃ c : Probe n d →₀ K, ∀ i, ∑ w ∈ c.support,
          c w * probeEval (fun j => (algebraMap F K (a j).1, (a j).2)) z w (xs i) = v i := by
  classical
  let poles : Set (AlgebraicClosure F) := Set.range (fun i => algebraMap F _ (a i).1)
  have h : polesᶜ.Infinite := (Set.finite_range _).infinite_compl
  let y : Fin n ↪ ↥polesᶜ := Fin.valEmbedding.trans (Set.Infinite.natEmbedding _ h)
  let t := Set.range (fun j => (y j).val)
  let K := IntermediateField.adjoin F t
  have : Finite t := Set.finite_coe_iff.mpr (Set.finite_range _)
  have hK : Module.Finite F K := IntermediateField.finiteDimensional_adjoin
    (fun x _ => Algebra.IsIntegral.isIntegral x)
  let z : Fin n ↪ K :=
    ⟨fun j => ⟨(y j).val, IntermediateField.subset_adjoin F t ⟨j, rfl⟩⟩,
      fun _ _ e => y.injective (Subtype.ext (congrArg (fun x : K => x.val) e))⟩
  have hz (j i) : z j ≠ algebraMap F K (a i).1 :=
    fun e => (y j).property ⟨i, (congrArg (fun x : K => x.val) e).symm⟩
  refine ⟨K, inferInstance, inferInstance, hK, z, hz, ?_⟩
  intro I _ xs d hw hn hinj v hv
  let k : F ↪ K := ⟨algebraMap F K, (algebraMap F K).injective⟩
  exact auxiliary_marks (a.trans (k.prodMap (.refl ℕ))) z q ha hz hcard xs hw hn hinj v hv

end OAI.LinearAlgebra.MatrixExponent.Sphere
end

section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere

/-- A pair of independent wires splits as a sum across the two other cuts. -/
def Crossing (K : Type*) [Field K] (a b p q : ℕ) : Prop :=
  ∃ (A B : Fin a → Fin b → Fin p → K) (C D : Fin a → Fin b → Fin q → K),
    ∀ i i' j j', (if i = i' ∧ j = j' then 1 else 0) =
      (∑ z, A i j z * B i' j' z) + (∑ z, C i j' z * D i' j z)

/-- The growth rates can trade off across the two cuts. -/
def ShiftedCrossing (K : Type*) [Field K] : Prop :=
  ∀ t u α β : ℝ, 0 < t → 0 < u → 0 < α → 0 < β → 2 * (t ^ 2 + u ^ 2) < α ^ 2 + β ^ 2 →
    ∀ N : ℝ, ∃ (n : ℝ) (a b p q : ℕ),
      N ≤ n ∧ 0 < p ∧ 0 < q ∧ Real.exp (t * n) ≤ a ∧ Real.exp (u * n) ≤ b ∧
      (p : ℝ) ≤ Real.exp (α * n) ∧ (q : ℝ) ≤ Real.exp (β * n) ∧ Crossing K a b p q

end OAI.LinearAlgebra.MatrixExponent.Sphere
end

section
/-! Simultaneous motion of marked points about cluster centers. -/

namespace OAI.LinearAlgebra.MatrixExponent.Sphere

variable {A F R : Type*} [CommRing R] [Field F] [Algebra F R] {r : ℕ}

open Classical in
noncomputable def clusterKernel (u : R) (N : ℕ) (center offset : A → F)
    (x y : A × Mode r) : R :=
  let Δ := center y.1 - center x.1
  let δ := offset y.1 - offset x.1
  coeff x.2 y.2 (if Δ = 0 then algebraMap F R δ⁻¹
    else u ^ 2 * shifted u (algebraMap F R Δ⁻¹) (algebraMap F R (-δ)) N)

end OAI.LinearAlgebra.MatrixExponent.Sphere
end

/-!
# A colliding cluster and its residual modes

Internal contractions use the site offsets. Every uncontracted generator
is translated to its center. Pairing with a reversed output wedge gives
the coefficient at that wedge.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere

variable {F R : Type*} [Field F] [CommRing R] [Algebra F R] {r : ℕ}

/-- Translation by the offset of a site. -/
def translate (x : Site F r) (y : Mode r) : F :=
  if x.2.1 = y.1 then y.2.choose x.2.2 * x.1 ^ (y.2 - x.2.2) else 0

def blockPair : Site F r ⊕ Mode r → Site F r ⊕ Mode r → F
  | .inl x, .inl y => fieldKernel x y
  | .inl x, .inr y => translate x y
  | .inr x, .inl y => -translate y x
  | .inr _, .inr _ => 0

def blockCoeff (xs : List (Site F r)) (b : Wedge r) : F :=
  wick blockPair (xs.map Sum.inl ++ b.val.reverse.map Sum.inr)

namespace Cluster

/-- A site still in motion, a fused generator, or a dual coordinate test. -/
inductive Leg (F : Type*) (r : ℕ) where
  | moving (c : F) (x : Site F r)
  | fused (x : Site F r)
  | test (center : F) (x : Mode r)

def weight (u : R) (x : Mode r) : R := u ^ (2 * x.2 + 1)

def sep (u : R) (N : ℕ) (c d a b : F) : R :=
  shifted u (algebraMap F R (d - c)⁻¹) (algebraMap F R (a - b)) N

open Classical in
def dualCoeff (x : Site F r) (c : F) (y : Mode r) : R :=
  if x.1 = c then (if x.2 = y then 1 else 0)
  else algebraMap F R (translate (x.1 - c, x.2) y)

open Classical in
def movingDual (u : R) (N : ℕ) (c : F) (x : Site F r) (d : F) (y : Mode r) : R :=
  if c = d then weight u y * algebraMap F R (translate x y)
  else ∑ f ∈ Finset.range N,
    (u ^ (2 * f + 1) * (f.choose x.2.2 : R) * algebraMap F R x.1 ^ (f - x.2.2)) *
      dualCoeff (c, x.2.1, f) d y

open Classical in
def pair (u : R) (N : ℕ) : Leg F r → Leg F r → R
  | .moving c x, .moving d y =>
      if c = d then algebraMap F R (fieldKernel x y) else
      weight u x.2 * weight u y.2 * coeff x.2 y.2 (sep u N c d x.1 y.1)
  | .moving c x, .fused y => weight u x.2 * coeff x.2 y.2 (sep u N c y.1 x.1 0)
  | .fused x, .moving d y => weight u y.2 * coeff x.2 y.2 (sep u N x.1 d 0 y.1)
  | .fused x, .fused y => algebraMap F R (fieldKernel x y)
  | .moving c x, .test d y => movingDual u N c x d y
  | .test d x, .moving c y => -movingDual u N c y d x
  | .fused x, .test d y => dualCoeff x d y
  | .test d x, .fused y => -dualCoeff y d x
  | .test _ _, .test _ _ => 0

variable (u : R) (N : ℕ)

private theorem sep_skew (c d a b : F) : sep u N d c b a = -sep u N c d a b := by
  unfold sep shifted
  rw [← neg_sub d c, ← neg_sub a b, inv_neg, map_neg, map_neg]
  simp only [neg_mul, mul_neg, neg_neg]

theorem pair_skew (x y : Leg F r) : pair u N y x = -pair u N x y := by
  classical
  rcases x with ⟨c, x⟩|x|⟨_, x⟩ <;> rcases y with ⟨d, y⟩|y|⟨_, y⟩ <;> simp only [pair, neg_neg, neg_zero]
  · by_cases h : c = d
    · simp only [if_pos h, if_pos h.symm, fieldKernel_skew x y, map_neg]
    · rw [if_neg h, if_neg (Ne.symm h), sep_skew u N c d, coeff_skew, mul_neg, mul_comm (weight u y.2)]
  · rw [sep_skew u N c y.1, coeff_skew, mul_neg]
  · rw [sep_skew u N x.1 d, coeff_skew, mul_neg]
  · rw [fieldKernel_skew x y, map_neg]

theorem pair_self (x : Leg F r) : pair u N x x = 0 := by
  cases x <;> simp [pair, fieldKernel_self]

private theorem field_map (x y : Site F r) :
    algebraMap F R (fieldKernel x y) = coeff x.2 y.2 (algebraMap F R (y.1 - x.1)⁻¹) := by
  unfold fieldKernel coeff
  split_ifs <;> simp only [map_mul, map_pow, map_neg, map_one, map_natCast, map_zero]

theorem pair_moving (c d : F) (x y : Site F r) :
    pair u N (.moving c x) (.moving d y) =
      clusterKernel u N Prod.fst Prod.snd ((c, x.1), x.2) ((d, y.1), y.2) := by
  classical
  simp only [pair, clusterKernel, sub_eq_zero, neg_sub]
  by_cases h : c = d
  · simp only [if_pos h, if_pos h.symm, field_map]
  · rw [if_neg h, if_neg (Ne.symm h)]
    unfold weight coeff sep
    split_ifs
    · rw [mul_pow, ← pow_mul, ← pow_add]
      have he : 2 * x.2.2 + 1 + (2 * y.2.2 + 1) = 2 * (x.2.2 + y.2.2 + 1) := by omega
      rw [he]
      ring
    · simp

variable (c : F)

def belongs : Leg F r → Prop
  | .moving d _ => c = d
  | _ => False

open Classical in
private def external (x y : Leg F r) :=
  if belongs c x ∧ belongs c y then 0 else pair u N x y

private theorem external_skew (x y : Leg F r) :
    external u N c y x = -external u N c x y := by
  by_cases h : belongs c x ∧ belongs c y
  · simp [external, h]
  · have ht : ¬ (belongs c y ∧ belongs c x) := fun hy => h hy.symm
    simp only [external, h, ht, ↓reduceIte, pair_skew u N x y]

private theorem external_self (x : Leg F r) : external u N c x x = 0 := by
  simp [external, pair_self]

private theorem translate_row (hu : u ^ N = 0) (x : Site F r) (y : Leg F r) :
    external u N c (.moving c x) y = ∑ f ∈ Finset.range N,
      (u ^ (2 * f + 1) * (f.choose x.2.2 : R) * algebraMap F R x.1 ^ (f - x.2.2)) *
        external u N c (.fused (c, x.2.1, f)) y := by
  classical
  cases y with
  | test d y =>
    by_cases hd : c = d
    swap
    · simp only [external, belongs, and_false, ↓reduceIte, pair, movingDual, if_neg hd]
    subst d
    obtain ⟨i, b⟩ := y
    simp only [external, belongs, and_false, ↓reduceIte, pair, movingDual, dualCoeff, translate, weight, Prod.mk.injEq]
    by_cases hi : x.2.1 = i
    · simp only [hi, ↓reduceIte, true_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_range, map_mul, map_pow, map_natCast]
      split_ifs with hb
      · exact (mul_assoc _ _ _).symm
      · rw [pow_eq_zero_of_le (by omega : N ≤ 2 * b + 1) hu, zero_mul]
    · simp [hi]
  | fused y =>
    simp only [external, belongs, and_false, ↓reduceIte, pair, field_map, sep, sub_zero, weight]
    exact coeff_shifted _ _ _ _ hu _ _
  | moving d y =>
    simp only [external, belongs, true_and, false_and, ↓reduceIte, pair]
    by_cases h : c = d
    · subst d
      simp [sep, shifted, coeff]
    · simp only [if_neg h]
      have sep_eq : sep u N c d x.1 y.1 =
          shifted u (sep u N c d 0 y.1) (algebraMap F R x.1) N := by
        unfold sep
        rw [shifted_add _ _ _ _ _ hu, ← map_add, zero_sub, neg_add_eq_sub]
      rw [sep_eq, mul_comm (weight u x.2), mul_assoc, weight, weight,
        coeff_shifted _ _ _ _ hu, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

private theorem weight_prod (xs : List (Mode r)) :
    (xs.map (weight u)).prod = u ^ energy xs := by
  induction xs with
  | nil => simp [energy]
  | cons x xs ih =>
    rw [List.map_cons, List.prod_cons, ih, weight, ← pow_add]
    rfl

private theorem probe (xs : List (Site F r)) (b : Wedge r) :
    wick (pair u N) (xs.map (Leg.moving c) ++ b.val.reverse.map (Leg.test c)) =
      u ^ energy b.val * algebraMap F R (blockCoeff xs b) := by
  let label : Site F r ⊕ Mode r → Leg F r := Sum.elim (Leg.moving c) (Leg.test c)
  let s : Site F r ⊕ Mode r → R := Sum.elim (fun _ => 1) (weight u)
  have e (x y : Site F r ⊕ Mode r) :
      pair u N (label x) (label y) = s x * s y * algebraMap F R (blockPair x y) := by
    cases x <;> cases y <;> simp [label, pair, movingDual, s, blockPair]
  let z := xs.map Sum.inl ++ b.val.reverse.map Sum.inr
  have he : z.map label = xs.map (Leg.moving c) ++ b.val.reverse.map (Leg.test c) := by
    simp [z, label, Function.comp_def]
  rw [← he, wick_map]
  simp only [e, wick_scale_rows, ← wick_hom]
  congr 1
  simpa [z, s, Function.comp_def] using weight_prod u b.val

private theorem center_probe (a b : Wedge r) :
    wick (pair u N) (a.val.map (fun i => .fused (c, i)) ++ b.val.reverse.map (Leg.test c)) =
      if a.val = b.val then 1 else 0 := by
  apply wick_dual (pair_skew u N)
  · intro x y
    simp [pair, fieldKernel, coeff]
  · intro x y; rfl
  · intro x y; simp only [pair, dualCoeff, ↓reduceIte]

private theorem factor (hu : u ^ N = 0) (xs : List (Site F r)) :
    ∃ v : Wedge r →₀ R,
      ∀ ys : List (Leg F r), (∀ y ∈ ys, ¬ belongs c y) →
      wick (pair u N) (xs.map (Leg.moving c) ++ ys) =
        ∑ b ∈ v.support, v b * wick (pair u N) (b.val.map (fun i => .fused (c, i)) ++ ys) := by
  let internal (x y : Leg F r) := pair u N x y - external u N c x y
  obtain ⟨v, hv⟩ := wick_factor internal (external_skew u N c) (external_self u N c)
    (fun i => .fused (c, i)) (xs.map (Leg.moving c)) (by
      simp only [List.forall_mem_map]
      intro x _
      exact ⟨Finset.range N, _, _, translate_row u N c hu x⟩)
  refine ⟨v, fun ys hy => ?_⟩
  have h := hv ys (fun x y h => by simp [internal, external, hy y h])
  have e (b : Wedge r) :
      wick (external u N c) (b.val.map (fun i => .fused (c, i)) ++ ys) =
        wick (pair u N) (b.val.map (fun i => .fused (c, i)) ++ ys) := by
    apply wick_eq_on
    have hm : ∀ z ∈ b.val.map (fun i => Leg.fused (c, i)) ++ ys, ¬ belongs c z := by
      simp only [List.forall_mem_append, List.forall_mem_map]
      exact ⟨fun _ _ => not_false, hy⟩
    exact fun x hx y _ => by simp [external, hm x hx]
  simpa only [internal, sub_add_cancel, e] using h

private theorem block_front (hu : u ^ N = 0) (xs : List (Site F r))
    (ys : List (Leg F r)) (hy : ∀ y ∈ ys, ¬ belongs c y) :
    wick (pair u N) (xs.map (Leg.moving c) ++ ys) =
      ∑ b : LevelLE r N, u ^ energy b.val.val * algebraMap F R (blockCoeff xs b.val) *
        wick (pair u N) (b.val.val.map (fun i => .fused (c, i)) ++ ys) := by
  classical
  obtain ⟨v, hv⟩ := factor u N c hu xs
  have val (b : Wedge r) : v b = u ^ energy b.val * algebraMap F R (blockCoeff xs b) := by
    have h := hv (b.val.reverse.map (Leg.test c)) (by simp only [List.forall_mem_map, belongs, not_false_eq_true, implies_true])
    simp only [probe, center_probe] at h
    have eq (z : Wedge r) : z.val = b.val ↔ z = b := Subtype.ext_iff.symm
    simp only [eq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq'] at h
    by_cases hb : b ∈ v.support <;> simpa [hb, Finsupp.notMem_support_iff.mp] using h.symm
  have sub : v.support ⊆ Finset.univ.image (fun b : LevelLE r N => b.val) := by
    intro b hb
    have he : energy b.val ≤ N := by
      by_contra hn
      rw [Finsupp.mem_support_iff, val, pow_eq_zero_of_le (by omega : N ≤ energy b.val) hu,
        zero_mul] at hb
      exact hb rfl
    exact Finset.mem_image_of_mem _ (Finset.mem_univ (⟨b, he⟩ : LevelLE r N))
  rw [hv ys hy, Finset.sum_subset sub (fun b _ hb => by rw [Finsupp.notMem_support_iff.mp hb, zero_mul]),
    Finset.sum_image Subtype.val_injective.injOn]
  simp only [val]

theorem blockCoeff_parity (xs : List (Site F r)) (b : Wedge r)
    (h : blockCoeff xs b ≠ 0) : xs.length % 2 = b.val.length % 2 := by
  by_contra hn
  apply h
  apply wick_odd
  simp only [List.length_append, List.length_map, List.length_reverse]
  omega

/-- Fuse one cluster in place. Only equal-parity output blocks contribute,
so moving the cluster past the preceding sites creates no net sign. -/
theorem block (hu : u ^ N = 0) (xs : List (Site F r)) (pre post : List (Leg F r))
    (hpre : ∀ y ∈ pre, ¬ belongs c y) (hpost : ∀ y ∈ post, ¬ belongs c y) :
    wick (pair u N) (pre ++ xs.map (Leg.moving c) ++ post) =
      ∑ b : LevelLE r N, u ^ energy b.val.val * algebraMap F R (blockCoeff xs b.val) *
        wick (pair u N) (pre ++ b.val.val.map (fun i => .fused (c, i)) ++ post) := by
  classical
  have move (s : List (Leg F r)) :
      wick (pair u N) (pre ++ s ++ post) =
        (-1 : R) ^ (s.length * pre.length) * wick (pair u N) (s ++ (pre ++ post)) := by
    simpa only [List.nil_append, List.append_assoc, Nat.mul_comm] using
      wick_swap_blocks (pair_skew u N) [] pre s post
  rw [move, block_front u N c hu xs _ (List.forall_mem_append.mpr ⟨hpre, hpost⟩), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb : blockCoeff xs b.val = 0
  · simp [hb]
  · have sign : (-1 : R) ^ xs.length = (-1 : R) ^ b.val.val.length := by
      rw [neg_one_pow_eq_pow_mod_two xs.length, blockCoeff_parity xs b.val hb,
        ← neg_one_pow_eq_pow_mod_two]
    rw [move]
    simp only [List.length_map, pow_mul, sign]
    exact mul_left_comm _ _ _

end Cluster
end OAI.LinearAlgebra.MatrixExponent.Sphere
end

/-! unit 3: OAI.LinearAlgebra.MatrixExponent.Routing.GeometryJets -/

/-!
# Selecting fusion terms by a common functional

After clearing poles a family is a polynomial of degree at most `N`.
The order at infinity is then `N - P.natDegree`. A single functional
annihilating the span of cheap tensors keeps the total order of the
first surviving coefficients over all collision charts at most `N`.
Energies are recorded in half-integer units.
-/

noncomputable section

namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Finset Polynomial
open scoped Classical

variable {F B : Type*} [Field F]

def jetAt (N : ℕ) (d : Option F) (i : ℕ) : F[X] →ₗ[F] F :=
  match d with
  | none => lcoeff F (N - i)
  | some s => (lcoeff F i).comp (taylor (-s))

private def firstOrder (N : ℕ) (P : F[X]) : Option F → ℕ
  | none => N - P.natDegree
  | some s => P.rootMultiplicity (-s)

private theorem jet_first (P : F[X]) {N : ℕ} (hP : P ≠ 0) (hN : P.natDegree ≤ N)
    (d : Option F) : jetAt N d (firstOrder N P d) P ≠ 0 := by
  cases d with
  | none =>
    change P.coeff (N - (N - P.natDegree)) ≠ 0
    rw [Nat.sub_sub_self hN, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hP
  | some s =>
    change ((taylor (-s)) P).coeff (P.rootMultiplicity (-s)) ≠ 0
    rw [rootMultiplicity_eq_natTrailingDegree, ← taylor_apply, coeff_natTrailingDegree_ne_zero]
    simpa using hP

private theorem sum_first (P : F[X]) {N : ℕ} (hN : P.natDegree ≤ N)
    (D : Finset (Option F)) : ∑ d ∈ D, firstOrder N P d ≤ N := by
  have hs : D ⊆ insertNone (eraseNone D) := by
    intro d hd
    cases d <;> simp [hd]
  let S := (eraseNone D).image Neg.neg
  have h : ∑ z ∈ S, P.roots.count z ≤ P.natDegree := calc
    _ ≤ ∑ z ∈ S ∪ P.roots.toFinset, P.roots.count z := sum_le_sum_of_subset subset_union_left
    _ = P.roots.card := Multiset.sum_count_eq_card (fun _ hz => mem_union_right _ (Multiset.mem_toFinset.mpr hz))
    _ ≤ _ := card_roots' _
  rw [show S = _ from rfl, sum_image neg_injective.injOn] at h
  simp_rw [count_roots] at h
  apply le_trans (sum_le_sum_of_subset hs)
  rw [sum_insertNone]
  change N - P.natDegree + (∑ z ∈ eraseNone D, P.rootMultiplicity (-z)) ≤ N
  omega

variable [Fintype B]

private theorem scalarize (f : (B → F) →ₗ[F] F) (P : B → F[X]) {N : ℕ}
    (hn : ∀ b, (P b).natDegree ≤ N) :
    ∃ Q : F[X], Q.natDegree ≤ N ∧ ∀ g : F[X] →ₗ[F] F, g Q = f (fun b => g (P b)) := by
  let c (b : B) := f (Pi.single b 1)
  refine ⟨∑ b, c b • P b, ?_, fun g => ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun b _ => ?_
    exact (natDegree_smul_le _ _).trans (hn b)
  rw [map_sum, ← univ_sum_single (fun b => g (P b)), map_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm, ← smul_eq_mul]
  dsimp only [c]
  rw [← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]

/-- Each local jet lies in the span of candidates costing at most twice
its order. If one value survives modulo `W`, select a surviving candidate
in every chart with a *joint* budget of twice the degree bound. -/
theorem select_fusions {T : Option F → Type*} [∀ d, Nonempty (T d)] (D : Finset (Option F)) (P : B → F[X]) (N : ℕ)
    (term : ∀ d, T d → B → F) (cost : ∀ d, T d → ℕ)
    (hn : ∀ b, (P b).natDegree ≤ N)
    (hjet : ∀ d ∈ D, ∀ i ≤ N, (fun b => jetAt N d i (P b)) ∈
      Submodule.span F {v | ∃ t : T d, cost d t ≤ 2 * i ∧ term d t = v})
    (W : Submodule F (B → F)) (s : F) (he : (fun b => (P b).eval s) ∉ W) :
    ∃ t : ∀ d, T d, (∀ d ∈ D, term d (t d) ∉ W) ∧
      ∑ d ∈ D, cost d (t d) ≤ 2 * N := by
  have h := mt (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W _).mp he
  push Not at h
  obtain ⟨f, hf, hval⟩ := h
  obtain ⟨Q, hN, hQ⟩ := scalarize f P hn
  have hne : Q ≠ 0 := by
    intro hz
    apply hval
    simpa [hz] using (hQ (leval s)).symm
  have hsum := sum_first Q hN D
  have ex (d : Option F) (hd : d ∈ D) :
      ∃ t, cost d t ≤ 2 * firstOrder N Q d ∧ term d t ∉ W := by
    have hm : firstOrder N Q d ≤ N :=
      (single_le_sum (fun _ _ => Nat.zero_le _) hd).trans hsum
    by_contra! hall
    have hw : (fun b => jetAt N d (firstOrder N Q d) (P b)) ∈ W := by
      apply (Submodule.span_le.mpr ?_) (hjet d hd _ hm)
      rintro _ ⟨t, ht, rfl⟩
      exact hall t ht
    apply jet_first Q hne hN d
    rw [hQ]
    exact (Submodule.mem_dualAnnihilator f).mp hf _ hw
  choose! t ht ht' using ex
  refine ⟨t, ht', (sum_le_sum ht).trans ?_⟩
  rw [← mul_sum]
  exact Nat.mul_le_mul_left _ hsum

end OAI.LinearAlgebra.MatrixExponent.Routing
end

section
/-!
# Secant widths and incidence energy

The unit-mass transport inequality in the proof of the secant bound gives a
width for each line, with a bound on the sum of their squares. Transport along
a short segment, followed by squared distance comparison, lets us use those
widths directly, without introducing angles or first variation.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Finset

variable {Y : Type*} [MetricSpace Y]

/-- The transport bound controls the loss in the law of cosines, summed
over the points incident with a line. -/
theorem secant_comparison {E : Type*} (C : Comparison Y) (S : Finset E)
    (x : E → Y) (o z : Y) (b : ℝ)
    (h : ∀ m : Y, (∑ i ∈ S, dist o (x i) ^ 2) ≤
      b * dist o m + ∑ i ∈ S, dist o (x i) * dist m (x i)) :
    (∑ i ∈ S, dist o (x i) ^ 2) + S.card * dist o z ^ 2 ≤
      (∑ i ∈ S, dist (x i) z ^ 2) + 2 * b * dist o z := by
  let B := (S.card : ℝ) * dist o z ^ 2
  have hB : 0 ≤ B := by positivity
  apply le_of_forall_pos_le_add
  intro ε hε
  let t := min 1 (ε / (1 + B))
  have ht : 0 < t := lt_min zero_lt_one (by positivity)
  have he : t * B ≤ ε := calc
    _ ≤ t * (1 + B) := mul_le_mul_of_nonneg_left (by linarith) ht.le
    _ ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨m, hm, hcmp⟩ := C o z t ht.le (min_le_left _ _)
  have hl := h m
  rw [hm] at hl
  have hu : ∑ i ∈ S, 2 * (dist o (x i) * dist m (x i)) ≤
      ∑ i ∈ S, ((2 - t) * dist o (x i) ^ 2 + t * dist (x i) z ^ 2 -
        t * (1 - t) * dist o z ^ 2) := by
    apply sum_le_sum
    intro i _
    rw [dist_comm (x i) z]
    nlinarith only [hcmp (x i), sq_nonneg (dist o (x i) - dist m (x i))]
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at hu
  have hh : (∑ i ∈ S, dist o (x i) ^ 2) + B ≤
      (∑ i ∈ S, dist (x i) z ^ 2) + 2 * b * dist o z + t * B := by
    refine le_of_mul_le_mul_left ?_ ht
    dsimp [B]
    linarith only [hu, hl]
  exact hh.trans (add_le_add_right he _)

variable {A L E : Type*} [Fintype L] [Fintype E] [DecidableEq L]

/-- Raw sums over flags. In a biregular graph the normalized left hand
side uses the uniform distribution on each class of vertices. -/
theorem incidence_of_widths (C : Comparison Y) (p : E → A) (l : E → L)
    (x : A → Y) (y : L → Y) (o : Y) (b : L → ℝ) {s : ℕ} (hs : 0 < s)
    (hc : ∀ k, #{i | l i = k} = s)
    (transport : ∀ k m, (∑ i with l i = k, dist o (x (p i)) ^ 2) ≤
      b k * dist o m + ∑ i with l i = k, dist o (x (p i)) * dist m (x (p i)))
    {t : ℝ} (ht : 0 ≤ t)
    (budget : t ^ 2 * ∑ k, b k ^ 2 ≤ (s : ℝ) * ∑ i, dist o (x (p i)) ^ 2) :
    (t - 1) * (∑ i, (dist o (x (p i)) ^ 2 + dist o (y (l i)) ^ 2)) ≤
      t * ∑ i, dist (x (p i)) (y (l i)) ^ 2 := by
  have hs' : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
  have step (k : L) :
      (s : ℝ) * ((t - 1) *
        ∑ i with l i = k, (dist o (x (p i)) ^ 2 + dist o (y (l i)) ^ 2)) +
        s * (∑ i with l i = k, dist o (x (p i)) ^ 2) ≤
      s * (t * ∑ i with l i = k, dist (x (p i)) (y (l i)) ^ 2) + t ^ 2 * b k ^ 2 := by
    have eqn (f : E → L → ℝ) :
        ∑ i with l i = k, f i (l i) = ∑ i with l i = k, f i k :=
      sum_congr rfl (fun i hi => congrArg (f i) (mem_filter.mp hi).2)
    rw [eqn (fun i v => dist o (x (p i)) ^ 2 + dist o (y v) ^ 2),
      eqn (fun i v => dist (x (p i)) (y v) ^ 2), sum_add_distrib, sum_const, hc, nsmul_eq_mul]
    have h := secant_comparison C {i | l i = k} (fun i => x (p i)) o (y k) (b k) (transport k)
    rw [hc] at h
    linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg hs'.le ht),
      sq_nonneg ((s : ℝ) * dist o (y k) - t * b k)]
  have htotal := sum_le_sum (s := univ) (fun k _ => step k)
  simp only [sum_add_distrib, ← mul_sum, sum_fiberwise] at htotal
  refine le_of_mul_le_mul_left ?_ hs'
  rw [sum_add_distrib]
  linarith only [htotal, budget]

variable [Fintype A]

/-- The fused widths on the retained lines, after dropping the nonnegative
contributions of omitted secants. Here `n + 1` counts *all* secants
through each point. This is the input from the spectral spaces argument. -/
def SecantBound (p : E → A) (l : E → L) (x : A → Y) (o : Y) (n : ℕ) : Prop :=
  ∃ b : L → ℝ, (∑ k, b k ^ 2) ≤ n * ∑ a, dist o (x a) ^ 2 ∧
    ∀ k m, (∑ i with l i = k, dist o (x (p i)) ^ 2) ≤
      b k * dist o m + ∑ i with l i = k, dist o (x (p i)) * dist m (x (p i))

variable [DecidableEq A]

theorem uniform_sum (p : E → A) {j : ℕ} (hp : ∀ a, #{i | p i = a} = j) (f : A → ℝ) :
    ∑ i, f (p i) = j * ∑ a, f a := by
  rw [← sum_fiberwise univ p, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  calc
    _ = ∑ i with p i = a, f a :=
      sum_congr rfl (fun i hi => congrArg f (mem_filter.mp hi).2)
    _ = _ := by rw [sum_const, hp, nsmul_eq_mul]

/-- The projective degrees are `s = q+1`, `j = n+1`. For affine points
of order `Q` with `q+1` retained directions they are `s = n = Q`,
`j = q+1`. In both cases `q*n ≤ j*s`. -/
theorem regular_incidence (C : Comparison Y) (p : E → A) (l : E → L)
    (x : A → Y) (y : L → Y) (o : Y) {j s n q : ℕ} (hs : 0 < s)
    (hp : ∀ a, #{i | p i = a} = j) (hl : ∀ k, #{i | l i = k} = s)
    (hd : q * n ≤ j * s) (h : SecantBound p l x o n) :
    (Real.sqrt q - 1) * (∑ i, (dist o (x (p i)) ^ 2 + dist o (y (l i)) ^ 2)) ≤
      Real.sqrt q * ∑ i, dist (x (p i)) (y (l i)) ^ 2 := by
  obtain ⟨b, hb, htrans⟩ := h
  apply incidence_of_widths C p l x y o b hs hl htrans (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (Nat.cast_nonneg _), uniform_sum p hp (fun a => dist o (x a) ^ 2)]
  calc
    _ ≤ q * (n * ∑ a, dist o (x a) ^ 2) := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
    _ ≤ (j : ℝ) * s * (∑ a, dist o (x a) ^ 2) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (by positivity)
    _ = _ := by ring

theorem incidence_bound (C : Comparison Y) (p : E → A) (l : E → L)
    (x : A → Y) (y : L → Y) (o : Y) {j s n : ℕ} (hs : 0 < s)
    (hp : ∀ a, #{i | p i = a} = j) (hl : ∀ k, #{i | l i = k} = s)
    (hd : 100 * n ≤ j * s) (h : SecantBound p l x o n) :
    9 * (∑ i, (dist o (x (p i)) ^ 2 + dist o (y (l i)) ^ 2)) ≤
      10 * ∑ i, dist (x (p i)) (y (l i)) ^ 2 := by
  have e := regular_incidence C p l x y o hs hp hl hd h
  have hr : Real.sqrt 100 = 10 := by
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [hr] at e
  exact e

end OAI.LinearAlgebra.MatrixExponent.Routing
end

section
/-! A slope in the base field, or the vertical direction. -/

namespace OAI.LinearAlgebra.MatrixExponent.Routing

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def projection (a : Fin 2 → V) : Option K → V
  | none => a 0
  | some t => a 1 - t • a 0

def affineGraph (i : (Fin 2 → V) × Option K) : Option K × V :=
  (i.2, projection i.1 i.2)

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-! Finite arrangements of affine points and their secants. -/

noncomputable section

namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Finset
open scoped Classical

variable {F : Type*} [Field F]

def through (a b : Fin 2 → F) : Option F × F :=
  if a 0 = b 0 then (none, a 0)
  else
    let d := (a 1 - b 1) / (a 0 - b 0)
    (some d, a 1 - d * a 0)

theorem through_left (a b : Fin 2 → F) :
    projection a (through a b).1 = (through a b).2 := by
  unfold through
  split <;> rfl

theorem through_right (a b : Fin 2 → F) :
    projection b (through a b).1 = (through a b).2 := by
  unfold through
  split
  · rename_i h
    exact h.symm
  · rename_i h
    simp only [projection, smul_eq_mul]
    linear_combination div_mul_cancel₀ (a 1 - b 1) (sub_ne_zero.mpr h)

theorem eq_through {a b : Fin 2 → F} {k : Option F × F} (h : a ≠ b)
    (ha : projection a k.1 = k.2) (hb : projection b k.1 = k.2) : k = through a b := by
  obtain ⟨_ | d, z⟩ := k
  · change a 0 = z at ha
    change b 0 = z at hb
    simp [through, ha, hb]
  · change a 1 - d * a 0 = z at ha
    change b 1 - d * b 0 = z at hb
    have h₀ : a 0 ≠ b 0 := by
      intro he
      rw [he] at ha
      have h₁ := sub_left_inj.mp (ha.trans hb.symm)
      apply h
      funext i
      fin_cases i <;> assumption
    have hd : d = (a 1 - b 1) / (a 0 - b 0) := by
      apply (eq_div_iff (sub_ne_zero.mpr h₀)).mpr
      linear_combination hb - ha
    simp [through, h₀, ← hd, ha]

variable {A : Type*} [Fintype A]

def secantLines (a : A → Fin 2 → F) : Finset (Option F × F) :=
  ({i : A × A | i.1 ≠ i.2} : Finset _).image (fun i => through (a i.1) (a i.2))

theorem mem_secantLines {a : A → Fin 2 → F} (ha : Function.Injective a) (k : Option F × F) :
    k ∈ secantLines a ↔ ∃ i j, i ≠ j ∧ projection (a i) k.1 = k.2 ∧
      projection (a j) k.1 = k.2 := by
  constructor
  · intro h
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := mem_image.mp h
    exact ⟨i, j, (mem_filter.mp hij).2, through_left _ _, through_right _ _⟩
  · rintro ⟨i, j, hij, hi, hj⟩
    exact mem_image.mpr ⟨(i, j), mem_filter.mpr ⟨mem_univ _, hij⟩,
      (eq_through (ha.ne hij) hi hj).symm⟩

def pointSecants (a : A → Fin 2 → F) (i : A) : Finset (Option F × F) :=
  (secantLines a).filter fun k => projection (a i) k.1 = k.2

/-- Unit-mass conclusion of the secant argument, expressed with the
transport bounds for fused widths. `n+1` bounds the number of secants
through each marked point. -/
def Secants (F Y : Type*) [Field F] [MetricSpace Y] : Prop :=
  ∀ {A : Type} [Fintype A] (a : A → Fin 2 → F), Function.Injective a →
    ∀ n : ℕ, (∀ i, (pointSecants a i).card ≤ n + 1) →
    ∀ (x : A → Y) (o : Y), Bary x o →
    ∃ b : Option F × F → ℝ, (∑ k ∈ secantLines a, b k ^ 2) ≤ n * ∑ i, dist o (x i) ^ 2 ∧
      ∀ k ∈ secantLines a, ∀ m : Y, (∑ i with projection (a i) k.1 = k.2, dist o (x i) ^ 2) ≤
        b k * dist o m + ∑ i with projection (a i) k.1 = k.2, dist o (x i) * dist m (x i)

theorem Secants.widths {A L E : Type} [Fintype A] [Fintype L] [Fintype E] [DecidableEq L]
    {Y : Type*} [MetricSpace Y] (S : Secants F Y)
    (a : A → Fin 2 → F) (k : L → Option F × F)
    (ha : Function.Injective a) (hk : Function.Injective k)
    {n : ℕ} (hn : ∀ i, (pointSecants a i).card ≤ n + 1)
    (hmem : ∀ t, k t ∈ secantLines a) (p : E → A) (l : E → L)
    (he : Function.Injective fun i => (p i, l i))
    (hi : ∀ j t, projection (a j) (k t).1 = (k t).2 ↔ ∃ i, p i = j ∧ l i = t)
    (x : A → Y) (o : Y) (ho : Bary x o) : SecantBound p l x o n := by
  obtain ⟨b, hb, ht⟩ := S a ha n hn x o ho
  refine ⟨fun t => b (k t), ?_, fun t m => ?_⟩
  · refine le_trans ?_ hb
    rw [← sum_image (s := univ) (f := fun q => b q ^ 2) hk.injOn]
    exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr fun t _ => hmem t)
      (fun _ _ _ => sq_nonneg _)
  · have eqn (f : A → ℝ) :
        ∑ i with l i = t, f (p i) = ∑ j with projection (a j) (k t).1 = (k t).2, f j := by
      refine sum_bij (fun i _ => p i) ?_ ?_ ?_ (fun _ _ => rfl)
      · exact fun i h => mem_filter.mpr ⟨mem_univ _, (hi _ _).mpr ⟨i, rfl, (mem_filter.mp h).2⟩⟩
      · exact fun i h j h' e => he (Prod.ext e ((mem_filter.mp h).2.trans (mem_filter.mp h').2.symm))
      · intro j h
        obtain ⟨i, hp, hl⟩ := (hi _ _).mp (mem_filter.mp h).2
        exact ⟨i, mem_filter.mpr ⟨mem_univ _, hl⟩, hp⟩
    rw [eqn (fun j => dist o (x j) ^ 2), eqn (fun j => dist o (x j) * dist m (x j))]
    exact ht _ (hmem t) m

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-!
# Deleting singleton blocks

The collision parameters are the secant directions and infinity.
For a singleton block testing its own site in the transport inequality
shows that its width pays at least the distance from the center.
-/

noncomputable section

namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Finset
open scoped Classical

variable {F Y : Type*} [Field F] [MetricSpace Y] {A : Type} [Fintype A]

def directions (a : A → Fin 2 → F) : Finset (Option F) :=
  insert none ((secantLines a).image Prod.fst)

def blocks (a : A → Fin 2 → F) : Finset (Option F × F) :=
  (directions a ×ˢ univ).image (fun i => (i.1, projection (a i.2) i.1))

def pointsOn (a : A → Fin 2 → F) (k : Option F × F) : Finset A :=
  {i | projection (a i) k.1 = k.2}

theorem mem_blocks {a : A → Fin 2 → F} {k : Option F × F} :
    k ∈ blocks a ↔ k.1 ∈ directions a ∧ (pointsOn a k).Nonempty := by
  constructor
  · intro hk
    obtain ⟨⟨d, i⟩, hd, rfl⟩ := mem_image.mp hk
    exact ⟨(mem_product.mp hd).1, i, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  · rintro ⟨hd, i, hi⟩
    exact mem_image.mpr ⟨(k.1, i), mem_product.mpr ⟨hd, mem_univ _⟩,
      Prod.ext rfl (mem_filter.mp hi).2⟩

theorem secants_subset_blocks (a : A → Fin 2 → F) (ha : Function.Injective a) :
    secantLines a ⊆ blocks a := by
  intro k hk
  obtain ⟨i, _, _, hi, _⟩ := (mem_secantLines ha k).mp hk
  exact mem_blocks.mpr ⟨mem_insert_of_mem (mem_image_of_mem Prod.fst hk),
    i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩

private theorem blocks_per_point (a : A → Fin 2 → F) (i : A) :
    #((blocks a).filter (fun k => projection (a i) k.1 = k.2)) = (directions a).card := by
  let f (d : Option F) := (d, projection (a i) d)
  have hf : Function.Injective f := fun _ _ e => congrArg Prod.fst e
  rw [← card_image_of_injective _ hf]
  congr 1
  ext k
  simp only [mem_filter, mem_image]
  constructor
  · rintro ⟨hk, hi⟩
    exact ⟨k.1, (mem_blocks.mp hk).1, Prod.ext rfl hi⟩
  · rintro ⟨d, hd, rfl⟩
    exact ⟨mem_blocks.mpr ⟨hd, i, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩, rfl⟩

private theorem total_on_lines (a : A → Fin 2 → F) (r : A → ℝ)
    (s : Finset (Option F × F)) :
    ∑ k ∈ s, ∑ i ∈ pointsOn a k, r i =
      ∑ i, #({k ∈ s | projection (a i) k.1 = k.2}) * r i := by
  unfold pointsOn
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]

/-- Input from the rational-function fusion argument for sphere forms.
Finite collision parameters use the negative of the slope. -/
def CollisionBound (F Y : Type*) [Field F] [MetricSpace Y] : Prop :=
  ∀ {A : Type} [Fintype A] (a : A → Fin 2 → F), Function.Injective a → 1 < Fintype.card A →
    ∀ (x : A → Y) (o : Y), Bary x o →
    ∃ b : Option F × F → ℝ,
      (∑ k ∈ blocks a, b k ^ 2) ≤ ((directions a).card - 1 : ℝ) * ∑ i, dist o (x i) ^ 2 ∧
      ∀ k ∈ blocks a, ∀ m : Y, (∑ i ∈ pointsOn a k, dist o (x i) ^ 2) ≤
        b k * dist o m + ∑ i ∈ pointsOn a k, dist o (x i) * dist m (x i)

theorem CollisionBound.secants (H : CollisionBound F Y) : Secants F Y := by
  intro A _ a ha n hn x o ho
  rcases (secantLines a).eq_empty_or_nonempty with hempty | ⟨k, hk⟩
  · refine ⟨fun _ => 0, ?_, ?_⟩
    · rw [hempty, sum_empty]
      positivity
    · simp [hempty]
  obtain ⟨i, j, hij, _⟩ := (mem_secantLines ha k).mp hk
  have hcard : 1 < Fintype.card A := one_lt_card.mpr ⟨i, mem_univ _, j, mem_univ _, hij⟩
  obtain ⟨b, hbudget, ht⟩ := H a ha hcard x o ho
  have hsub := secants_subset_blocks a ha
  refine ⟨b, ?_, fun k hk => ht k (hsub hk)⟩
  let r (i : A) := dist o (x i) ^ 2
  let mass (k : Option F × F) := ∑ i ∈ pointsOn a k, r i
  have hall : ∑ k ∈ blocks a, mass k = (directions a).card * ∑ i, r i := by
    simp [mass, total_on_lines, blocks_per_point, ← mul_sum]
  have hsec : ∑ k ∈ secantLines a, mass k ≤ ((n : ℝ) + 1) * ∑ i, r i := by
    simp only [mass, total_on_lines, mul_sum]
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact_mod_cast hn i
  have hsing : ∑ k ∈ blocks a \ secantLines a, mass k ≤
      ∑ k ∈ blocks a \ secantLines a, b k ^ 2 := by
    refine sum_le_sum fun k hk => ?_
    obtain ⟨hb, hs⟩ := mem_sdiff.mp hk
    obtain ⟨i, hi⟩ := (mem_blocks.mp hb).2
    have he : pointsOn a k = {i} := by
      refine eq_singleton_iff_unique_mem.mpr ⟨hi, fun j hj => ?_⟩
      by_contra hne
      exact hs ((mem_secantLines ha k).mpr ⟨j, i, hne, (mem_filter.mp hj).2, (mem_filter.mp hi).2⟩)
    have hc := ht k hb (x i)
    simp only [he, sum_singleton, dist_self, mul_zero, add_zero] at hc
    simp only [mass, he, sum_singleton, r]
    nlinarith only [hc, sq_nonneg (b k - dist o (x i))]
  rw [← sum_sdiff hsub] at hall hbudget
  change _ ≤ (n : ℝ) * ∑ i, r i
  change _ ≤ _ * ∑ i, r i at hbudget
  linarith only [hall, hsec, hsing, hbudget]

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-!
# Clearing all poles of the moving sphere form

A marked point (a,b) has moving position aX+bY. For each
pair of points remove its vanishing linear factor from the common
denominator. This gives a polynomial contraction kernel and works
over any coefficient algebra, including truncated local rings.
-/

noncomputable section

namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Finset Polynomial Sphere
open scoped Classical

variable {F R : Type*} [Field F] [CommRing R] [Algebra F R]
variable {A : Type} [Fintype A] {r : ℕ}

def linearFactor (X Y : R) : Option F → R
  | none => Y
  | some s => X + algebraMap F R s * Y

def collisionOffset (a : Fin 2 → F) : Option F → F
  | none => a 1
  | some _ => a 0

def position (a : Fin 2 → F) (X Y : R) : R :=
  algebraMap F R (a 0) * X + algebraMap F R (a 1) * Y

def denominator (D : Finset (Option F)) (X Y : R) : R :=
  ∏ d ∈ D, linearFactor X Y d

def pole (a b : Fin 2 → F) := (through a b).1

def reciprocalPoly (D : Finset (Option F)) (a b : Fin 2 → F) (X Y : R) : R :=
  let d := pole a b
  algebraMap F R (collisionOffset b d - collisionOffset a d)⁻¹ * denominator (D.erase d) X Y

def polynomialKernel (a : A → Fin 2 → F) (X Y : R) (i j : A × Mode r) : R :=
  Sphere.coeff i.2 j.2 (reciprocalPoly (directions a) (a i.1) (a j.1) X Y)

def correlatorPoly (a : A → Fin 2 → F) (X Y : R) (xs : List (A × Mode r)) : R :=
  wick (polynomialKernel a X Y) xs

private theorem pole_comm (a b : Fin 2 → F) : pole b a = pole a b := by
  by_cases h : a = b
  · rw [h]
  exact congrArg Prod.fst (eq_through h (through_right b a) (through_left b a))

theorem polynomial_skew (a : A → Fin 2 → F) (x y : A × Mode r) :
    polynomialKernel a (Polynomial.X : Polynomial F) 1 y x =
      -polynomialKernel a Polynomial.X 1 x y := by
  unfold polynomialKernel reciprocalPoly
  rw [pole_comm (a x.1) (a y.1)]
  dsimp only
  rw [← neg_sub (collisionOffset (a y.1) _) (collisionOffset (a x.1) _), inv_neg, map_neg, neg_mul, coeff_skew]

theorem pole_mem (a : A → Fin 2 → F) (i j : A) : pole (a i) (a j) ∈ directions a := by
  by_cases h : i = j
  · simp [h, pole, through, directions]
  · exact mem_insert_of_mem (mem_image_of_mem Prod.fst
      (mem_image.mpr ⟨(i, j), mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩))

private theorem form_factor (d : Option F) :
    BinaryForm 1 (linearFactor (X : F[X]) 1 d) (linearFactor 1 X d) := by
  cases d with
  | none => simp [linearFactor, BinaryForm, reflect_one]
  | some s =>
    simp [linearFactor, BinaryForm, reflect_add, reflect_C]

private theorem form_denominator (D : Finset (Option F)) :
    BinaryForm D.card (denominator D (X : F[X]) 1) (denominator D 1 X) := by
  induction D using Finset.induction_on with
  | empty => simpa [denominator] using BinaryForm.const (1 : F)
  | @insert d D hd ih =>
    simpa [denominator, hd, Nat.add_comm] using (form_factor d).mul ih

theorem correlator_form (a : A → Fin 2 → F) (xs : List (A × Mode r)) :
    BinaryForm (((directions a).card - 1) * (weight xs / 2))
      (correlatorPoly a (X : F[X]) 1 xs) (correlatorPoly a 1 X xs) := by
  apply wick_form
  intro i j
  let D := directions a
  let d := pole (a i.1) (a j.1)
  let c := (collisionOffset (a j.1) d - collisionOffset (a i.1) d)⁻¹
  have hr := (BinaryForm.const c).mul (form_denominator (D.erase d))
  rw [zero_add, card_erase_of_mem (pole_mem a _ _)] at hr
  unfold polynomialKernel Sphere.coeff
  split
  · have ht := (BinaryForm.const
      ((-1 : F) ^ j.2.2 * (i.2.2 + j.2.2).choose j.2.2)).mul (hr.pow (i.2.2 + j.2.2 + 1))
    simpa [reciprocalPoly, c, d, D] using ht
  · exact BinaryForm.zero _

theorem correlator_map {S : Type*} [CommRing S] [Algebra F S] (f : R →ₐ[F] S)
    (a : A → Fin 2 → F) (X Y : R) (xs : List (A × Mode r)) :
    f (correlatorPoly a X Y xs) = correlatorPoly a (f X) (f Y) xs := by
  have hf (d : Option F) : f (linearFactor X Y d) = linearFactor (f X) (f Y) d := by
    cases d <;> simp [linearFactor]
  unfold correlatorPoly
  change f.toRingHom (wick _ _) = _
  rw [wick_hom]
  apply wick_eq_on
  intro i _ j _
  change f (polynomialKernel a X Y i j) = _
  simp only [polynomialKernel, Sphere.coeff]
  split <;> simp [reciprocalPoly, denominator, hf]

private theorem offset_ne (a b : Fin 2 → F) (h : a ≠ b) :
    collisionOffset b (pole a b) - collisionOffset a (pole a b) ≠ 0 := by
  by_cases h₀ : a 0 = b 0
  · have h₁ : a 1 ≠ b 1 := by
      intro he
      apply h
      funext j
      fin_cases j <;> assumption
    simpa [collisionOffset, pole, through, h₀] using sub_ne_zero.mpr h₁.symm
  · simpa [collisionOffset, pole, through, h₀] using sub_ne_zero.mpr (Ne.symm h₀)

private theorem factorization (a b : Fin 2 → F) (X Y : R) :
    let d := pole a b
    position b X Y - position a X Y =
      algebraMap F R (collisionOffset b d - collisionOffset a d) * linearFactor X Y d := by
  have eq : projection b (pole a b) = projection a (pole a b) :=
    (through_right a b).trans (through_left a b).symm
  generalize pole a b = d at *
  cases d with
  | none =>
    change b 0 = a 0 at eq
    simp only [collisionOffset, position, linearFactor, map_sub, eq]
    ring
  | some s =>
    change b 1 - s * b 0 = a 1 - s * a 0 at eq
    have e := congrArg (algebraMap F R) eq
    simp only [map_sub, map_mul] at e
    simp only [collisionOffset, position, linearFactor, map_sub]
    linear_combination Y * e

private theorem reciprocal_mul (D : Finset (Option F)) (a b : Fin 2 → F) (X Y : R)
    (h : a ≠ b) (hd : pole a b ∈ D) :
    reciprocalPoly D a b X Y * (position b X Y - position a X Y) = denominator D X Y := by
  rw [factorization]
  unfold reciprocalPoly
  dsimp only
  rw [mul_mul_mul_comm, ← map_mul, inv_mul_cancel₀ (offset_ne a b h), map_one, one_mul]
  exact prod_erase_mul _ _ hd

private theorem coeff_scale (x y : Mode r) (u v : R) :
    Sphere.coeff x y (u * v) = u ^ (x.2 + y.2 + 1) * Sphere.coeff x y v := by
  unfold Sphere.coeff
  split <;> simp [mul_pow, mul_left_comm, mul_assoc]

theorem correlator_specialize {E : Type*} [Field E] [Algebra F E] (a : A → Fin 2 → F) (X Y : E)
    (hD : denominator (directions a) X Y ≠ 0) (xs : List (A × Mode r)) :
    correlatorPoly a X Y xs = denominator (directions a) X Y ^ (weight xs / 2) *
      wick (fun i j => fieldKernel (position (a i.1) X Y, i.2) (position (a j.1) X Y, j.2)) xs := by
  rw [← wick_scale_energy]
  unfold correlatorPoly
  apply wick_eq_on
  intro i _ j _
  unfold polynomialKernel fieldKernel
  rw [← coeff_scale]
  congr 1
  by_cases h : a i.1 = a j.1
  · simp [h, reciprocalPoly]
  · have hm := reciprocal_mul (directions a) _ _ X Y h (pole_mem a _ _)
    have hn : position (a j.1) X Y - position (a i.1) X Y ≠ 0 := by
      intro hz
      exact hD (by rw [← hm, hz, mul_zero])
    exact (eq_mul_inv_iff_mul_eq₀ hn).mpr hm

def localX (z : R) : Option F → R
  | none => 1
  | some d => z - algebraMap F R d

def localY (z : R) : Option F → R
  | none => z
  | some _ => 1

theorem local_position (a : Fin 2 → F) (d : Option F) (z : R) :
    position a (localX z d) (localY z d) =
      algebraMap F R (projection a d) + z * algebraMap F R (collisionOffset a d) := by
  cases d <;> simp [position, projection, localX, localY, collisionOffset] <;> ring

private theorem shifted_inverse (u : R) (N : ℕ) (hu : u ^ N = 0) (δ Δ : F) (h : Δ ≠ 0) :
    (algebraMap F R Δ + u ^ 2 * algebraMap F R δ) *
      shifted u (algebraMap F R Δ⁻¹) (algebraMap F R (-δ)) N = 1 := by
  have he : algebraMap F R Δ⁻¹ * algebraMap F R Δ = 1 := by
    rw [← map_mul, inv_mul_cancel₀ h, map_one]
  rw [mul_comm, show algebraMap F R Δ + u ^ 2 * algebraMap F R δ =
    (1 - algebraMap F R (-δ) * u ^ 2 * algebraMap F R Δ⁻¹) * algebraMap F R Δ by
      rw [sub_mul, mul_assoc _ (algebraMap F R Δ⁻¹), he, map_neg]
      ring, ← mul_assoc, shifted_mul _ _ _ N hu, he]

private theorem local_reciprocal (D : Finset (Option F)) (a b : Fin 2 → F)
    (d : Option F) (hd : d ∈ D) (hp : pole a b ∈ D) (u : R) (N : ℕ) (hu : u ^ N = 0) :
    let X := localX (u ^ 2) d
    let Y := localY (u ^ 2) d
    let Δ := projection b d - projection a d
    let δ := collisionOffset b d - collisionOffset a d
    reciprocalPoly D a b X Y = denominator (D.erase d) X Y *
      (if Δ = 0 then algebraMap F R δ⁻¹
        else u ^ 2 * shifted u (algebraMap F R Δ⁻¹) (algebraMap F R (-δ)) N) := by
  intro X Y Δ δ
  by_cases he : a = b
  · simp [he, reciprocalPoly, Δ, δ]
  by_cases h : Δ = 0
  · rw [if_pos h]
    have hpole : d = pole a b := congrArg Prod.fst
      (eq_through (k := (d, projection a d)) he rfl (sub_eq_zero.mp h))
    simp [reciprocalPoly, ← hpole, δ, mul_comm]
  · rw [if_neg h]
    have eq : position b X Y - position a X Y =
        algebraMap F R Δ + u ^ 2 * algebraMap F R δ := by
      simp only [X, Y, Δ, δ, local_position, map_sub]
      ring
    have hm := reciprocal_mul D a b X Y he hp
    rw [eq, show denominator D X Y = denominator (D.erase d) X Y * u ^ 2 by
      rw [denominator, ← prod_erase_mul D _ hd]
      congr 1
      cases d <;> simp [linearFactor, X, Y, localX, localY]] at hm
    rw [← mul_assoc, ← hm, mul_assoc, shifted_inverse u N hu _ _ h, mul_one]

/-- After factoring a common scalar, the local polynomial is the
normalized motion kernel at every finite order. -/
theorem local_correlator (a : A → Fin 2 → F) (d : Option F) (hd : d ∈ directions a)
    (u : R) (N : ℕ) (hu : u ^ N = 0) (xs : List (A × Mode r)) :
    let X := localX (u ^ 2) d
    let Y := localY (u ^ 2) d
    correlatorPoly a X Y xs = denominator ((directions a).erase d) X Y ^ (weight xs / 2) *
      wick (clusterKernel u N (fun i => projection (a i) d) (fun i => collisionOffset (a i) d)) xs := by
  intro X Y
  rw [← wick_scale_energy]
  unfold correlatorPoly
  apply wick_eq_on
  intro i _ j _
  unfold polynomialKernel clusterKernel
  rw [local_reciprocal (directions a) _ _ d hd (pole_mem a _ _) u N hu, coeff_scale]

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-! Reading polynomial coefficients from truncated local fusion identities. -/

noncomputable section

namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Polynomial Sphere Finset
open scoped Classical

variable {F : Type*} [Field F] {A : Type} [Fintype A] {r : ℕ}

private theorem jet_local (a : A → Fin 2 → F) (d : Option F) (xs : List (A × Mode r))
    {i N : ℕ} (hi : i ≤ N) (hN : ((directions a).card - 1) * (weight xs / 2) = N) :
    jetAt N d i (correlatorPoly a (X : F[X]) 1 xs) =
      (correlatorPoly a (localX (X ^ 2 : F[X]) d) (localY (X ^ 2) d) xs).coeff (2 * i) := by
  have he := correlator_map (expand F 2) a (localX (X : F[X]) d) (localY X d) xs
  have he' : expand F 2 (correlatorPoly a (localX (X : F[X]) d) (localY X d) xs) =
      correlatorPoly a (localX (X ^ 2 : F[X]) d) (localY (X ^ 2) d) xs := by
    cases d <;> simpa [localX, localY] using he
  rw [← he', coeff_expand_mul' (by decide : 0 < 2)]
  cases d with
  | none =>
    change _ = (correlatorPoly a 1 X xs).coeff i
    rw [← (correlator_form a xs).2, hN, coeff_reflect, revAt_le hi]
    rfl
  | some s =>
    change ((taylor (-s)) (correlatorPoly a X 1 xs)).coeff i = _
    have hc := correlator_map (aeval (X - C s)) a X 1 xs
    simp only [aeval_X, map_one] at hc
    rw [taylor_apply, map_neg, ← sub_eq_add_neg]
    exact congrArg (fun P : F[X] => P.coeff i) hc

abbrev JetRing (F : Type*) [Field F] (M : ℕ) := AdjoinRoot (X ^ M : F[X])
def jetVar (F : Type*) [Field F] (M : ℕ) : JetRing F M := AdjoinRoot.mk (X ^ M) X

theorem jetVar_pow (F : Type*) [Field F] (M : ℕ) : jetVar F M ^ M = 0 := by
  rw [jetVar, ← map_pow, AdjoinRoot.mk_eq_zero]

private theorem jetRing_coeff {M i : ℕ} (hi : i < M) (P Q : F[X])
    (h : AdjoinRoot.mkₐ (X ^ M) P = AdjoinRoot.mkₐ (X ^ M) Q) : P.coeff i = Q.coeff i := by
  have e := X_pow_dvd_iff.mp (AdjoinRoot.mk_eq_mk.mp h) i hi
  rwa [coeff_sub, sub_eq_zero] at e

variable {B T : Type*} [Fintype T]

/-- The same scalar multiplies all coordinates, so after clearing the
denominator the jet still lies in the span of low energy terms. -/
theorem jets_of_fusion (a : A → Fin 2 → F) (xs : B → List (A × Mode r))
    (d : Option F) (hd : d ∈ directions a) (H N M : ℕ)
    (hw : ∀ b, weight (xs b) / 2 = H) (hN : ((directions a).card - 1) * H = N)
    (hM : 2 * N < M) (term : T → B → F) (cost : T → ℕ)
    (hf : ∀ b, wick (clusterKernel (jetVar F M) M
        (fun i => projection (a i) d) (fun i => collisionOffset (a i) d)) (xs b) =
      ∑ t, jetVar F M ^ cost t * algebraMap F (JetRing F M) (term t b))
    (i : ℕ) (hi : i ≤ N) :
    (fun b => jetAt N d i (correlatorPoly a (X : F[X]) 1 (xs b))) ∈
      Submodule.span F {v | ∃ t, cost t ≤ 2 * i ∧ term t = v} := by
  let f := AdjoinRoot.mkₐ (X ^ M : F[X])
  let u := jetVar F M
  let x := localX (X ^ 2 : F[X]) d
  let y := localY (X ^ 2 : F[X]) d
  let Q := denominator ((directions a).erase d) x y ^ H
  have hX : f X = u := rfl
  have hC (z : F) : f (C z) = AdjoinRoot.of (X ^ M) z := rfl
  have hx : f x = localX (u ^ 2) d := by cases d <;> simp [x, localX, hX, hC]
  have hy : f y = localY (u ^ 2) d := by cases d <;> simp [y, localY, hX]
  have hq : f Q = denominator ((directions a).erase d) (localX (u ^ 2) d) (localY (u ^ 2) d) ^ H := by
    have hl (k : Option F) : f (linearFactor x y k) = linearFactor (f x) (f y) k := by
      cases k <;> simp [linearFactor, hC]
    simp only [Q, denominator, map_pow, map_prod, hl, hx, hy]
  have he (b : B) : f (correlatorPoly a x y (xs b)) =
      f (∑ t, Q * X ^ (cost t) * C (term t b)) := by
    rw [correlator_map, hx, hy, local_correlator a d hd u M (jetVar_pow F M), hw, hf b,
      ← hq, mul_sum, map_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [map_mul, map_mul, map_pow f X, hX, mul_assoc]
    rfl
  have eqn : (fun b => jetAt N d i (correlatorPoly a (X : F[X]) 1 (xs b))) =
      ∑ t, (Q * X ^ (cost t)).coeff (2 * i) • term t := by
    funext b
    rw [jet_local a d (xs b) hi (by rw [hw, hN]), jetRing_coeff (by omega : 2 * i < M) _ _ (he b)]
    simp only [finsetSum_coeff, coeff_mul_C, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [eqn]
  refine Submodule.sum_mem _ fun t _ => ?_
  by_cases h : cost t ≤ 2 * i
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, h, rfl⟩)
  · rw [coeff_mul_X_pow', if_neg h, zero_smul]
    exact Submodule.zero_mem _

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-! unit 4: OAI.LinearAlgebra.MatrixExponent.Routing.GeometrySector -/

section
/-!
# The metric consequence of shifted crossing

The two original wires connect opposite terminals. On either cut we
may move terminals to a pair of centers and connect those centers.
At least one cut must pay the full cost of the original wires.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Routing

def CutBound {S : Type*} (d : S → S → ℝ) : Prop :=
  ∀ (x x' y y' z z' w w' : S) (t u α β : ℝ),
    0 < t → 0 < u → 0 < α → 0 < β → 2 * (t ^ 2 + u ^ 2) < α ^ 2 + β ^ 2 →
    t * (d x x' - d x z - d x' z') + u * (d y y' - d y z - d y' z') ≤ α * d z z' ∨
    t * (d x x' - d x w - d x' w') + u * (d y y' - d y w' - d y' w) ≤ β * d w w'

end OAI.LinearAlgebra.MatrixExponent.Routing
end

section
/-!
# The parallelogram law from shifted crossing

There is no regularity assumption on the seminorm. The directional
savings on two cuts are estimated using a finite difference at an
approximate minimizer of `p (r • (z+w) + z) - r * p (z+w)`.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Routing

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (p : Seminorm ℝ V)

private theorem scale {r : ℝ} (hr : 0 ≤ r) (x : V) : p (r • x) = r * p x := by
  rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg hr]

/-- The sum of the two directional savings approaches the norm of
the sum of the directions. -/
private theorem gain (z w : V) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : V, p (z + w) - ε ≤ 2 * p x - p (x - z) - p (x - w) := by
  let f (r : ℝ) := p (r • (z + w) + z) - r * p (z + w)
  let S := f '' Set.Ici 0
  have hne : S.Nonempty := ⟨_, 0, by simp, rfl⟩
  have hbd : BddBelow S := by
    refine ⟨-p z, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    have h := map_add_le_add p (r • (z + w) + z) (-z)
    rw [add_neg_cancel_right, map_neg_eq_map, scale p hr] at h
    unfold f
    linarith
  obtain ⟨_, ⟨r, hr, rfl⟩, he⟩ := exists_lt_of_csInf_lt hne
    (show sInf S < sInf S + ε / 2 by linarith)
  let s := 2 * r + 1
  have hs : 0 ≤ s := by change 0 ≤ r at hr; dsimp [s]; linarith
  have h := csInf_le hbd (show f s ∈ S from ⟨s, hs, rfl⟩)
  let x := s • (z + w) + z
  refine ⟨x, ?_⟩
  have eq : x - w = (2 : ℝ) • (r • (z + w) + z) := by unfold x s; module
  rw [eq, scale p (by norm_num), show x - z = s • (z + w) by unfold x; abel, scale p hs]
  unfold f at h he
  unfold x s at *
  linarith

private theorem tradeoff {t u X Y a b : ℝ}
    (ha : a ≤ (t + u) * X) (hb : b ≤ (t + u) * Y)
    (hc : ∀ α β : ℝ, 0 < α → 0 < β → 2 * (t ^ 2 + u ^ 2) < α ^ 2 + β ^ 2 →
      a ≤ α * X ∨ b ≤ β * Y) :
    a + b ≤ (t ^ 2 + u ^ 2) / 2 + X ^ 2 + Y ^ 2 := by
  let s := (t ^ 2 + u ^ 2) / 2
  have hA : a - X ^ 2 ≤ s := by
    unfold s
    linarith only [ha, sq_nonneg (t - X), sq_nonneg (u - X)]
  have hB : b - Y ^ 2 ≤ s := by
    unfold s
    linarith only [hb, sq_nonneg (t - Y), sq_nonneg (u - Y)]
  change a + b ≤ s + X ^ 2 + Y ^ 2
  by_contra! bad
  let δ := (a + b - s - X ^ 2 - Y ^ 2) / 3
  have hd : 0 < δ := by unfold δ; linarith
  let A := a - X ^ 2 - δ
  let B := b - Y ^ 2 - δ
  have h₁ : 0 < A := by unfold A δ; linarith
  have h₂ : 0 < B := by unfold B δ; linarith
  have h₃ : s < A + B := by unfold A B δ; linarith
  have h₄ := Real.sq_sqrt h₁.le
  have h₅ := Real.sq_sqrt h₂.le
  obtain h | h := hc (2 * Real.sqrt A) (2 * Real.sqrt B) (by positivity) (by positivity)
    (by unfold s at h₃; linarith only [h₃, h₄, h₅])
  · have he : A + X ^ 2 < a := by unfold A; linarith
    linarith only [h, he, h₄, sq_nonneg (Real.sqrt A - X)]
  · have he : B + Y ^ 2 < b := by unfold B; linarith
    linarith only [h, he, h₅, sq_nonneg (Real.sqrt B - Y)]

private theorem gain_bound (hc : CutBound (fun x y => p (x - y))) (x y z w : V)
    {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    t * (2 * p x - p (x - z) - p (x - w)) + u * (2 * p y - p (y - z) - p (y + w)) ≤
      (t ^ 2 + u ^ 2) / 2 + p z ^ 2 + p w ^ 2 := by
  let f := fun a b : V => p a - p (a - b)
  have hf (a b : V) : f a b ≤ p b := by
    have h := map_add_le_add p (a - b) b
    rw [sub_add_cancel] at h
    unfold f
    linarith
  have hsum (z w : V) (hw : p w = p z) : t * f x z + u * f y w ≤ (t + u) * p z := by
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hf _ _) ht.le)
      (mul_le_mul_of_nonneg_left ((hf _ _).trans_eq hw) hu.le)
  have h := tradeoff (hsum z z rfl) (hsum w (-w) (map_neg_eq_map _ _)) (by
    intro α β hα hβ h
    have h' := hc x (-x) y (-y) z (-z) w (-w) t u α β ht hu hα hβ h
    have hd (a : V) : p (a - -a) = 2 * p a := by
      rw [sub_neg_eq_add, ← two_smul ℝ, scale p (by norm_num)]
    have hm (a b : V) : p (-a - -b) = p (a - b) := by
      rw [show -a - -b = -(a - b) by abel, map_neg_eq_map]
    have hm' : p (-y - w) = p (y - -w) := by simpa using hm y (-w)
    simp only [hd, hm, hm'] at h'
    rcases h' with h' | h'
    · left; unfold f; linarith only [h']
    · right; unfold f; linarith only [h'])
  simp only [f, sub_neg_eq_add] at h
  linarith only [h]

private theorem parallelogram_le (hc : CutBound (fun x y => p (x - y))) (z w : V) :
    p (z + w) ^ 2 + p (z - w) ^ 2 ≤ 2 * (p z ^ 2 + p w ^ 2) := by
  let t := p (z + w)
  let u := p (z - w)
  have h (x y : V) : p (x + y) ^ 2 ≤ 2 * (p x ^ 2 + p y ^ 2) := by
    have he := pow_le_pow_left₀ (apply_nonneg p _) (map_add_le_add p x y) 2
    linarith only [he, sq_nonneg (p x - p y)]
  rcases (apply_nonneg p (z + w)).eq_or_lt with ht | ht
  · simpa [← ht, sub_eq_add_neg] using h z (-w)
  rcases (apply_nonneg p (z - w)).eq_or_lt with hu | hu
  · simpa [← hu] using h z w
  apply le_of_forall_pos_le_add
  intro ε hε
  have hd : 0 < ε / (2 * (t + u)) := div_pos hε (by unfold t u; positivity)
  obtain ⟨x, hx⟩ := gain p z w hd
  obtain ⟨y, hy⟩ := gain p z (-w) hd
  rw [← sub_eq_add_neg, sub_neg_eq_add] at hy
  have he := div_mul_cancel₀ ε (show 2 * (t + u) ≠ 0 by unfold t u; positivity)
  dsimp only [t, u] at hx hy he
  linarith only [he, mul_le_mul_of_nonneg_left hx ht.le, mul_le_mul_of_nonneg_left hy hu.le,
    gain_bound p hc x y z w ht hu]

theorem parallelogram_of_cuts (hc : CutBound (fun x y => p (x - y))) (z w : V) :
    p (z + w) ^ 2 + p (z - w) ^ 2 = 2 * (p z ^ 2 + p w ^ 2) := by
  refine le_antisymm (parallelogram_le p hc z w) ?_
  have h := parallelogram_le p hc (z + w) (z - w)
  rw [show z + w + (z - w) = (2 : ℝ) • z by module, show z + w - (z - w) = (2 : ℝ) • w by module,
    scale p (by norm_num), scale p (by norm_num)] at h
  linarith

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-!
# Geodesic sectors

Two rays from a common origin whose equal-time distances grow linearly
span an affine quadrant. Only Busemann convexity is used here.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

variable {Y : Type*} [PseudoMetricSpace Y]

def Divides (t : Fraction) (x y z : Y) : Prop :=
  dist x z = t.val * dist x y ∧ dist z y = (1 - t.val) * dist x y

def Busemann (Y : Type*) [PseudoMetricSpace Y] : Prop :=
  ∀ (t : Fraction) (x y m a b n : Y), Divides t x y m → Divides t a b n →
    dist m n ≤ (1 - t.val) * dist x a + t.val * dist y b

def Segments (Y : Type*) [PseudoMetricSpace Y] : Prop :=
  ∀ (t : Fraction) (x y : Y), ∃ m, Divides t x y m

theorem Divides.of_le {t : Fraction} {x y z : Y} (hx : dist x z ≤ t.val * dist x y)
    (hy : dist z y ≤ (1 - t.val) * dist x y) : Divides t x y z := by
  have h := dist_triangle x z y
  constructor <;> linarith

theorem Divides.same (t : Fraction) (x : Y) : Divides t x x x := by simp [Divides]

theorem Busemann.unique (h : Busemann Y) {t : Fraction} {x y z w : Y}
    (hz : Divides t x y z) (hw : Divides t x y w) : dist z w = 0 := by
  refine le_antisymm ?_ dist_nonneg
  simpa using h t _ _ _ _ _ _ hz hw

theorem Divides.replace {t : Fraction} {x y z w : Y} (h : Divides t x y z)
    (he : dist z w = 0) : Divides t x y w := by
  apply Divides.of_le
  · linarith [h.1, dist_triangle x z w]
  · rw [dist_comm] at he
    linarith [h.2, dist_triangle w z y]

def mix {V : Type*} [AddCommGroup V] [Module ℝ V] (t : Fraction) (x y : V) : V :=
  (1 - t.val) • x + t.val • y

abbrev Coord := ℝ × ℝ

def AffineSector (F : Coord → Y) : Prop :=
  ∀ (t : Fraction) (x y : Coord), 0 ≤ x → 0 ≤ y → Divides t (F x) (F y) (F (mix t x y))

def Ray (f : ℝ → Y) (A : ℝ) : Prop :=
  ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → dist (f s) (f t) = |s - t| * A

theorem Ray.divides {f : ℝ → Y} {A s t : ℝ} (hf : Ray f A)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (u : Fraction) : Divides u (f s) (f t) (f (mix u s t)) := by
  have hm : 0 ≤ mix u s t := add_nonneg (mul_nonneg (sub_nonneg.mpr u.2.2) hs)
    (mul_nonneg u.2.1 ht)
  rw [Divides, hf _ _ hs hm, hf _ _ hm ht, hf _ _ hs ht]
  have eq : s - mix u s t = u.val * (s - t) := by unfold mix; simp only [smul_eq_mul]; ring
  have eq' : mix u s t - t = (1 - u.val) * (s - t) := by unfold mix; simp only [smul_eq_mul]; ring
  rw [eq, eq', abs_mul, abs_mul, abs_of_nonneg u.2.1, abs_of_nonneg (sub_nonneg.mpr u.2.2)]
  exact ⟨mul_assoc _ _ _, mul_assoc _ _ _⟩

private def weight (v : Coord) : ℝ := v.1 + v.2

private theorem mix_pos (t : Fraction) {x y : Coord} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ mix t x y :=
  add_nonneg (smul_nonneg (sub_nonneg.mpr t.2.2) hx) (smul_nonneg t.2.1 hy)

/-- Boundary values are preserved up to zero distance, since the
ambient metric need not separate points. -/
theorem exists_sector (h : Busemann Y) (hs : Segments Y)
    {a b : ℝ → Y} {A B c : ℝ} (ha : Ray a A) (hb : Ray b B)
    (he : ∀ r, 0 ≤ r → dist (a r) (b r) = r * c) :
    ∃ F : Coord → Y, AffineSector F ∧
      ∀ r, 0 ≤ r → dist (F (r, 0)) (a r) = 0 ∧ dist (F (0, r)) (b r) = 0 := by
  have hw (v : Coord) (hv : 0 ≤ v) : 0 ≤ weight v := add_nonneg hv.1 hv.2
  have hn (v : Coord) (hv : 0 ≤ v) : ∃ t : Fraction, t.val * weight v = v.2 := by
    rcases (hw v hv).eq_or_lt with hz | hp
    · have hv₁ : 0 ≤ v.1 := hv.1
      have hv₂ : 0 ≤ v.2 := hv.2
      exact ⟨⟨0, by norm_num, by norm_num⟩, by unfold weight at hz; dsimp; linarith⟩
    refine ⟨⟨v.2 / weight v, div_nonneg hv.2 hp.le, (div_le_one hp).mpr ?_⟩,
      div_mul_cancel₀ _ hp.ne'⟩
    exact le_add_of_nonneg_left hv.1
  let s := fun v : Coord => if hv : 0 ≤ v then (hn v hv).choose else ⟨0, by norm_num, by norm_num⟩
  let F := fun v => (hs (s v) (a (weight v)) (b (weight v))).choose
  have hF (v : Coord) : Divides (s v) (a (weight v)) (b (weight v)) (F v) :=
    (hs _ _ _).choose_spec
  have he' (v : Coord) (hv : 0 ≤ v) :
      dist (a (weight v)) (F v) = v.2 * c ∧ dist (F v) (b (weight v)) = v.1 * c := by
    have heq : (s v).val * weight v = v.2 := by
      simp only [s, dif_pos hv]
      exact (hn v hv).choose_spec
    have hh := hF v
    unfold Divides at hh
    rw [he _ (hw _ hv)] at hh
    constructor
    · rw [hh.1, ← mul_assoc, heq]
    · rw [hh.2, ← mul_assoc, sub_mul, one_mul, heq, weight, add_sub_cancel_right]
  refine ⟨F, ?_, ?_⟩
  · intro t x y hx hy
    let v := mix t x y
    have hv := mix_pos t hx hy
    have eq : weight v = mix t (weight x) (weight y) := by
      change (1 - t.val) * x.1 + t.val * y.1 + ((1 - t.val) * x.2 + t.val * y.2) =
        (1 - t.val) * (x.1 + x.2) + t.val * (y.1 + y.2)
      ring
    obtain ⟨m, hm⟩ := hs t (F x) (F y)
    have h₁ := h t _ _ _ _ _ _ (ha.divides (hw _ hx) (hw _ hy) t) hm
    have h₂ := h t _ _ _ _ _ _ hm (hb.divides (hw _ hx) (hw _ hy) t)
    rw [← eq, (he' x hx).1, (he' y hy).1] at h₁
    rw [← eq, (he' x hx).2, (he' y hy).2] at h₂
    apply hm.replace
    apply h.unique _ (hF v)
    apply Divides.of_le
    · rw [← (hF v).1, (he' _ hv).1]
      change _ ≤ ((1 - t.val) * x.2 + t.val * y.2) * c
      linarith
    · rw [← (hF v).2, (he' _ hv).2]
      change _ ≤ ((1 - t.val) * x.1 + t.val * y.1) * c
      linarith
  · intro r hr
    constructor
    · simpa [weight, dist_comm] using (he' (r, 0) ⟨hr, le_rfl⟩).1
    · simpa [weight] using (he' (0, r) ⟨le_rfl, hr⟩).2

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-!
# Four-terminal wire prices from shifted crossings

Each summand of the crossing moves to the two centers of its cut.
There its separated factorization costs a single wire. All placements
allow coincidences, including at the two centers.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Spectral

private abbrev Role := Bool ⊕ Bool
private abbrev leg (a b : ℕ) : Role → Type := Sum.elim (fun _ => Fin a) (fun _ => Fin b)
private instance (a b : ℕ) : ∀ s, Fintype (leg a b s) :=
  Sum.rec (fun _ => inferInstanceAs (Fintype (Fin a))) (fun _ => inferInstanceAs (Fintype (Fin b)))

variable {K : Type} [Field K] {a b r : ℕ}

private abbrev Row (a b : ℕ) := ∀ s, leg a b s

private def ind (i i' : Fin a) (j j' : Fin b) : K :=
  if i = i' ∧ j = j' then 1 else 0

private def matchRow (a b : ℕ) (x : Row a b) : K :=
  ind (a := a) (b := b) (x (.inl true)) (x (.inl false)) (x (.inr true)) (x (.inr false))

private abbrev pairWire (K : Type) [Field K] (a b : ℕ) : Raw K Role where
  leg := leg a b
  term := Fin a × Fin b
  factor i s := match s with
    | .inl _ => fun (x : Fin a) => if x = i.1 then 1 else 0
    | .inr _ => fun (x : Fin b) => if x = i.2 then 1 else 0

private theorem pairWire_coeff (x : Row a b) : (pairWire K a b).coeff x = matchRow a b x := by
  unfold Raw.coeff
  erw [Fintype.sum_prod_type]
  simp only [Fintype.prod_sum_type, Fintype.prod_bool]
  have key (i i' : Fin a) (j j' : Fin b) :
      (∑ p : Fin a, ∑ q : Fin b,
        ((if i = p then (1 : K) else 0) * (if i' = p then 1 else 0)) *
          ((if j = q then 1 else 0) * (if j' = q then 1 else 0))) = ind i i' j j' := by
    rw [← Finset.sum_mul_sum]
    by_cases h : i = i' <;> simp [mul_ite, ind, h]
  exact key _ _ _ _

private theorem crossing_pair :
    Tensor.wire K (.inl true : Role) (.inl false) a *
      Tensor.wire K (.inr true) (.inr false) b ≤
        Tensor.ofRaw (Raw.ofTable (leg a b) (matchRow a b)) := by
  have e : pairWire K a b ≈ Raw.ofTable (leg a b) (matchRow a b) :=
    Raw.equiv_coeff (fun _ => Equiv.refl _) fun x =>
      (pairWire_coeff x).trans (Raw.coeff_ofTable _ _ x).symm
  rw [← Tensor.ofRaw_eq e]
  refine Raw.Restricts.rows (Equiv.refl _) ?_
  intro s x
  change Fin a × Fin b at x
  cases s with
  | inl s =>
    by_cases h : x.2.val = 0
    · refine .inl ⟨x.1, fun i => ?_⟩
      change Fin a × Fin b at i
      change (if x.1 = Raw.port {Sum.inl true, Sum.inl false} (.inl s : Role) i.1 then (1 : K) else 0) *
        (if x.2 = Raw.port {Sum.inr true, Sum.inr false} (.inl s : Role) i.2 then 1 else 0) =
        if x.1 = i.1 then 1 else 0
      cases s <;> simp [Raw.port, Fin.ext_iff, h]
    · refine .inr (fun i => ?_)
      change Fin a × Fin b at i
      change _ * (if x.2 = Raw.port {Sum.inr true, Sum.inr false} (.inl s : Role) i.2 then (1 : K) else 0) = 0
      simp [Raw.port, Fin.ext_iff, h]
  | inr s =>
    by_cases h : x.1.val = 0
    · refine .inl ⟨x.2, fun i => ?_⟩
      change Fin a × Fin b at i
      change (if x.1 = Raw.port {Sum.inl true, Sum.inl false} (.inr s : Role) i.1 then (1 : K) else 0) *
        (if x.2 = Raw.port {Sum.inr true, Sum.inr false} (.inr s : Role) i.2 then 1 else 0) =
        if x.2 = i.2 then 1 else 0
      cases s <;> simp [Raw.port, Fin.ext_iff, h]
    · refine .inr (fun i => ?_)
      change Fin a × Fin b at i
      change (if x.1 = Raw.port {Sum.inl true, Sum.inl false} (.inr s : Role) i.1 then (1 : K) else 0) * _ = 0
      simp [Raw.port, Fin.ext_iff, h]

private def cut (σ : Bool) (A B : Fin a → Fin b → Fin r → K) (x : Row a b) : K :=
  ∑ j, A (x (.inl true)) (x (.inr σ)) j * B (x (.inl false)) (x (.inr (!σ))) j

variable {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]

private theorem cut_price (f : Tensor K S →+* ℝ) (hf : Monotone f) (s : Role → S)
    (σ : Bool) (A B : Fin a → Fin b → Fin r → K) (z z' : S) :
    f (Tensor.place s (Tensor.ofRaw (Raw.ofTable (leg a b) (cut σ A B)))) ≤
      f (Tensor.wire K z z' r) *
        (f (Tensor.wire K (s (.inl true)) z a) * f (Tensor.wire K (s (.inl false)) z' a) *
          (f (Tensor.wire K (s (.inr σ)) z b) * f (Tensor.wire K (s (.inr (!σ))) z' b))) := by
  let X := Raw.ofTable (leg a b) (cut σ A B)
  let G (s : Role) := s = .inl true ∨ s = .inr σ
  let c (s : Role) := if G s then z else z'
  have h : Tensor.place c (Tensor.ofRaw X) ≤ Tensor.wire K z z' r := by
    let L j (x : Row a b) := A (x (.inl true)) (x (.inr σ)) j
    let R j (x : Row a b) := B (x (.inl false)) (x (.inr (!σ))) j
    have hL j x y (h : ∀ i, G i → x i = y i) : L j x = L j y := by
      unfold L
      rw [h _ (Or.inl rfl), h _ (Or.inr rfl)]
    have hR j x y (h : ∀ i, ¬ G i → x i = y i) : R j x = R j y := by
      unfold R
      rw [h (.inl false) (by simp [G]), h (.inr (!σ)) (by cases σ <;> simp [G])]
    simpa only [Fintype.card_fin] using
      Tensor.separated_le (leg a b) (cut σ A B) G L R (fun _ => rfl) hL hR z z'
  let W := ∏ i, Tensor.wire K (c i) (s i) (Fintype.card (X.leg i))
  have hm := hf (Tensor.transport X c s)
  change f (Tensor.place s (Tensor.ofRaw X)) ≤ f (Tensor.place c (Tensor.ofRaw X) * W) at hm
  rw [map_mul] at hm
  have hW : 0 ≤ f W := by simpa using hf (Tensor.zero_le W)
  refine (hm.trans (mul_le_mul_of_nonneg_right (hf h) hW)).trans_eq ?_
  congr 1
  unfold W
  rw [map_prod, Fintype.prod_sum_type, Fintype.prod_bool, Fintype.prod_bool]
  have hl (i : Bool) : Fintype.card (X.leg (.inl i)) = a := Fintype.card_fin _
  have hr (i : Bool) : Fintype.card (X.leg (.inr i)) = b := Fintype.card_fin _
  simp only [hl, hr]
  cases σ <;> simp [c, G, Tensor.wire_comm, mul_comm]

private def pairValue (f : Tensor K S →+* ℝ) (x x' y y' z z' : S) (a b r : ℕ) :=
  f (Tensor.wire K z z' r) *
    (f (Tensor.wire K x z a) * f (Tensor.wire K x' z' a) *
      (f (Tensor.wire K y z b) * f (Tensor.wire K y' z' b)))

private theorem crossing_price (f : Tensor K S →+* ℝ) (hf : Monotone f)
    (x x' y y' z z' w w' : S) {p q : ℕ} (h : Sphere.Crossing K a b p q) :
    f (Tensor.wire K x x' a) * f (Tensor.wire K y y' b) ≤
      pairValue f x x' y y' z z' a b p + pairValue f x x' y' y w w' a b q := by
  obtain ⟨A, B, C, D, hab⟩ := h
  let s : Role → S := Sum.elim (fun i => if i then x else x') (fun j => if j then y else y')
  let V := fun i : Bool => if i then cut true A B else cut false C D
  have he (u : Row a b) : matchRow a b u = ∑ i : Bool, (1 : K) * V i u := by
    rw [Fintype.sum_bool, one_mul, one_mul]
    exact hab _ _ _ _
  have hv := Tensor.span_le (leg a b) (matchRow a b) V (fun _ => 1) he
  rw [Fintype.sum_bool] at hv
  have H := hf ((Tensor.place_mono s (crossing_pair.trans hv)).trans (Tensor.place_add_le s _ _))
  rw [Tensor.place_mul, Tensor.place_wire, Tensor.place_wire, f.map_mul, f.map_add] at H
  exact H.trans (add_le_add (cut_price f hf s true A B z z') (cut_price f hf s false C D w w'))

private theorem crossing_trim {p q a' b' : ℕ} (h : Sphere.Crossing K a b p q)
    (ha : a' ≤ a) (hb : b' ≤ b) : Sphere.Crossing K a' b' p q := by
  obtain ⟨A, B, C, D, H⟩ := h
  let L {r : ℕ} (M : Fin a → Fin b → Fin r → K) (i : Fin a') (j : Fin b') :=
    M (Fin.castLE ha i) (Fin.castLE hb j)
  refine ⟨L A, L B, L C, L D, fun i i' j j' => ?_⟩
  simpa [L] using H (Fin.castLE ha i) (Fin.castLE ha i') (Fin.castLE hb j) (Fin.castLE hb j')

private theorem log_bound {v : ℝ} (hv : 0 ≤ v) :
    let a := ⌈Real.exp v⌉₊
    v ≤ Real.log (a : ℝ) ∧ Real.log (a : ℝ) ≤ v + 1 := by
  have hp := Real.exp_pos v
  have ha := Nat.le_ceil (Real.exp v)
  constructor
  · simpa using Real.log_le_log hp ha
  · apply (Real.log_le_iff_le_exp (hp.trans_le ha)).mpr
    rw [Real.exp_add]
    have h := Nat.ceil_lt_add_one hp.le
    have h₁ := Real.add_one_le_exp v
    have h₂ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) hp.le
    linarith

omit [Nonempty S] in
private theorem finite_cut (f : Tensor K S →+* ℝ) (hf : Monotone f)
    (x x' y y' z z' : S) {t u α n : ℝ} (ht : 0 ≤ t * n) (hu : 0 ≤ u * n)
    (ha : a = ⌈Real.exp (t * n)⌉₊) (hb : b = ⌈Real.exp (u * n)⌉₊)
    (hr : 0 < r) (hr' : (r : ℝ) ≤ Real.exp (α * n))
    (h : f (Tensor.wire K x x' a) * f (Tensor.wire K y y' b) ≤
      2 * pairValue f x x' y y' z z' a b r) :
    let d := Tensor.dist f
    n * (t * (d x x' - d x z - d x' z') + u * (d y y' - d y z - d y' z') - α * d z z') ≤ 5 := by
  have ha' : 0 < a := by rw [ha]; positivity
  have hb' : 0 < b := by rw [hb]; positivity
  have pos (v w : S) (m : ℕ) (hm : 0 < m) : 0 < f (Tensor.wire K v w m) := by
    rw [Tensor.price_wire f hf v w hm]
    exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm) _
  have H := Real.log_le_log (mul_pos (pos _ _ _ ha') (pos _ _ _ hb')) h
  unfold pairValue at H
  have h₀ := pos z z' _ hr
  have h₁ := pos x z _ ha'
  have h₂ := pos x' z' _ ha'
  have h₃ := pos y z _ hb'
  have h₄ := pos y' z' _ hb'
  have h₅ := pos x x' _ ha'
  have h₆ := pos y y' _ hb'
  simp (disch := positivity) only [Real.log_mul] at H
  have L (v w : S) (m : ℕ) (hm : 0 < m) :
      Real.log (f (Tensor.wire K v w m)) = Tensor.dist f v w * Real.log m := by
    rw [Tensor.price_wire f hf v w hm, Real.log_rpow (Nat.cast_pos.mpr hm)]
  have cost (v w : S) {m : ℕ} {l : ℝ} (hl : 0 ≤ l) (hm : m = ⌈Real.exp l⌉₊) :
      Tensor.dist f v w * l ≤ Real.log (f (Tensor.wire K v w m)) ∧
      Real.log (f (Tensor.wire K v w m)) ≤ Tensor.dist f v w * l + 1 := by
    rw [L _ _ _ (by rw [hm]; positivity), hm]
    obtain ⟨hl, hu⟩ := log_bound hl
    have hpos := Tensor.dist_nonneg f hf v w
    refine ⟨mul_le_mul_of_nonneg_left hl hpos, ?_⟩
    linarith only [mul_le_mul_of_nonneg_left hu hpos, Tensor.dist_le_one f hf v w]
  have h₇ : Real.log (f (Tensor.wire K z z' r)) ≤ Tensor.dist f z z' * (α * n) := by
    rw [L _ _ _ hr]
    exact mul_le_mul_of_nonneg_left ((Real.log_le_iff_le_exp (Nat.cast_pos.mpr hr)).mpr hr')
      (Tensor.dist_nonneg f hf _ _)
  dsimp only
  linarith only [H, h₇, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2),
    (cost x x' ht ha).1, (cost y y' hu hb).1, (cost x z ht ha).2,
    (cost x' z' ht ha).2, (cost y z hu hb).2, (cost y' z' hu hb).2]

/-- Remove the constant loss by using arbitrarily large shifted crossings. -/
theorem shifted_metric (H : Sphere.ShiftedCrossing K) (f : Tensor K S →+* ℝ)
    (hf : Monotone f) : CutBound (Tensor.dist f) := by
  intro x x' y y' z z' w w' t u α β ht hu hα hβ hquad
  by_contra! h
  let d := Tensor.dist f
  let v := t * (d x x' - d x z - d x' z') + u * (d y y' - d y z - d y' z') - α * d z z'
  let v' := t * (d x x' - d x w - d x' w') + u * (d y y' - d y w' - d y' w) - β * d w w'
  have hv : 0 < v := sub_pos.mpr h.1
  have hv' : 0 < v' := sub_pos.mpr h.2
  obtain ⟨n, a, b, p, q, hn, hp, hq, ha, hb, hp', hq', hx⟩ :=
    H t u α β ht hu hα hβ hquad (max (6 / v) (6 / v'))
  have h₁ := (div_le_iff₀ hv).mp ((le_max_left _ _).trans hn)
  have h₂ := (div_le_iff₀ hv').mp ((le_max_right _ _).trans hn)
  have hn' : 0 ≤ n := (div_pos (by norm_num : (0 : ℝ) < 6) hv).le.trans ((le_max_left _ _).trans hn)
  have ht' := mul_nonneg ht.le hn'
  have hu' := mul_nonneg hu.le hn'
  have h₃ := crossing_price f hf x x' y y' z z' w w'
    (crossing_trim hx (Nat.ceil_le.mpr ha) (Nat.ceil_le.mpr hb))
  have split (a b c : ℝ) (h : a ≤ b + c) : a ≤ 2 * b ∨ a ≤ 2 * c := by
    by_contra! he
    linarith
  rcases split _ _ _ h₃ with hl | hr
  · have hu := finite_cut f hf x x' y y' z z' ht' hu' rfl rfl hp hp' hl
    change n * v ≤ 5 at hu
    linarith
  · rw [Tensor.wire_comm K y y'] at hr
    have hu := finite_cut f hf x x' y' y w w' ht' hu' rfl rfl hq hq' hr
    dsimp only at hu
    rw [Tensor.dist_comm f y' y] at hu
    unfold v' d at h₂
    linarith only [hu, h₂]

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-! unit 5: OAI.LinearAlgebra.MatrixExponent.Sphere.Coupled -/

/-!
# Laurent reconstruction for moving insertions

Use a common denominator. At a point with pole bound `d`, remove
`(X-z)^d` from the denominator. Coefficient `i` of the resulting regular
quotient is Laurent coefficient `i-d`. The reconstruction weights do not
depend on the numerator, so they act simultaneously on every tensor entry.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Motion

open Polynomial
variable {K : Type*} [Field K]

/-- Polynomial denominator for the specified bounds at distinct marks. -/
def poles (s : Finset K) (d : K → ℕ) : K[X] := ∏ z ∈ s, (X - C z) ^ d z

theorem degree_poles (s : Finset K) (d : K → ℕ) :
    (poles s d).natDegree = ∑ z ∈ s, d z := by
  unfold poles
  rw [natDegree_prod_of_monic _ _ (fun z _ => (monic_X_sub_C z).pow _)]
  simp

theorem poles_eval {s : Finset K} {z : K} (d : K → ℕ) (h : z ∉ s) :
    (poles s d).eval z ≠ 0 := by
  rw [poles, eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro t ht
  simp only [eval_pow, eval_sub, eval_X, eval_C]
  exact pow_ne_zero _ (sub_ne_zero.mpr (fun he => h (he ▸ ht)))

theorem poles_split [DecidableEq K] {s : Finset K} {z : K} (d : K → ℕ) (h : z ∈ s) :
    poles s d = (X - C z) ^ d z * poles (s.erase z) d :=
  (Finset.mul_prod_erase _ _ h).symm

/-- Coefficient of degree `i` in the regular quotient `p(z + X) / q(z + X)`. -/
def jet (z : K) (q : K[X]) (i : ℕ) : K[X] →ₗ[K] K where
  toFun p := PowerSeries.coeff i ((taylor z p : PowerSeries K) * (taylor z q : PowerSeries K)⁻¹)
  map_add' p p' := by simp only [map_add, Polynomial.coe_add, add_mul]
  map_smul' c p := by simp only [map_smul, Polynomial.coe_smul, smul_mul_assoc, RingHom.id_apply]

theorem jet_zero (z : K) (q p : K[X]) : jet z q 0 p = p.eval z / q.eval z := by
  unfold jet
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, taylor_coeff_zero, div_eq_mul_inv]

/-- Formal expansion of the quotient `p/q` at `z`. -/
def laurent (z : K) (p q : K[X]) : LaurentSeries K :=
  HahnSeries.ofPowerSeries ℤ K (taylor z p) / HahnSeries.ofPowerSeries ℤ K (taylor z q)

private theorem shifted_laurent (z : K) (p q : K[X]) (d : ℕ) (hq : q.eval z ≠ 0) :
    laurent z p ((X - C z) ^ d * q) = HahnSeries.single (-(d : ℤ)) 1 *
      HahnSeries.ofPowerSeries ℤ K ((taylor z p : PowerSeries K) * (taylor z q : PowerSeries K)⁻¹) := by
  let f := HahnSeries.ofPowerSeries ℤ K
  let a : PowerSeries K := taylor z p
  let b : PowerSeries K := taylor z q
  have hb : PowerSeries.constantCoeff b ≠ 0 := by simpa [b, taylor_coeff_zero] using hq
  have inv : f b⁻¹ = (f b)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← map_mul, PowerSeries.inv_mul_cancel b hb, map_one])
  have den : (taylor z ((X - C z) ^ d * q) : PowerSeries K) = PowerSeries.X ^ d * b := by
    simp [b]
  change laurent z p _ = _ * f (a * b⁻¹)
  unfold laurent
  rw [den, map_mul, HahnSeries.ofPowerSeries_X_pow, div_eq_mul_inv, mul_inv_rev,
    HahnSeries.inv_single, inv_one, map_mul, inv]
  change f a * ((f b)⁻¹ * _) = _
  ac_rfl

theorem coeff_below (z : K) (p q : K[X]) (d : ℕ) (hq : q.eval z ≠ 0) (j : ℤ) (hj : j < -(d : ℤ)) :
    (laurent z p ((X - C z) ^ d * q)).coeff j = 0 := by
  rw [shifted_laurent _ _ _ _ hq, HahnSeries.coeff_single_mul, one_mul,
    PowerSeries.coeff_coe, if_pos (by omega)]

theorem coeff_laurent (z : K) (p q : K[X]) (d : ℕ) (hq : q.eval z ≠ 0) (i : ℕ) :
    (laurent z p ((X - C z) ^ d * q)).coeff ((i : ℤ) - d) = jet z q i p := by
  rw [shifted_laurent _ _ _ _ hq, sub_eq_add_neg, HahnSeries.coeff_single_mul_add, one_mul,
    HahnSeries.ofPowerSeries_apply_coeff]
  rfl

/-- Multiplying by the invertible regular denominator preserves vanishing
of the first `n` coefficients. -/
theorem dvd_of_jet {z : K} {p q : K[X]} (hq : q.eval z ≠ 0) {n : ℕ}
    (hv : ∀ i < n, jet z q i p = 0) : (X - C z) ^ n ∣ p := by
  let a : PowerSeries K := taylor z p
  let b : PowerSeries K := taylor z q
  have hb : PowerSeries.constantCoeff b ≠ 0 := by simpa [b, taylor_coeff_zero] using hq
  have h : PowerSeries.X ^ n ∣ a * b⁻¹ := PowerSeries.X_pow_dvd_iff.mpr hv
  have ha : PowerSeries.X ^ n ∣ a := by
    simpa only [mul_assoc, PowerSeries.inv_mul_cancel b hb, mul_one] using dvd_mul_of_dvd_left h b
  have hp : X ^ n ∣ taylor z p := by
    simpa only [X_pow_dvd_iff, PowerSeries.X_pow_dvd_iff, a, coeff_coe] using ha
  obtain ⟨w, hw⟩ := hp
  refine ⟨taylor (-z) w, ?_⟩
  simpa [taylor_taylor, sub_eq_add_neg] using congrArg (taylor (-z)) hw

theorem zero_of_jets (s : Finset K) (n : K → ℕ) (q : K → K[X]) (hq : ∀ z ∈ s, (q z).eval z ≠ 0)
    {p : K[X]} (hp : p.natDegree < ∑ z ∈ s, n z)
    (hv : ∀ z ∈ s, ∀ i < n z, jet z (q z) i p = 0) : p = 0 := by
  by_contra h
  have hd : poles s n ∣ p := by
    apply Finset.prod_dvd_of_coprime
    · exact fun _ _ _ _ he => (pairwise_coprime_X_sub_C Function.injective_id he).pow
    · exact fun z hz => dvd_of_jet (hq z hz) (hv z hz)
  exact (hp.not_ge (by simpa only [degree_poles] using natDegree_le_of_dvd hd h))

private theorem reconstruct {ι : Type*} [Fintype ι] (f : ι → K[X] →ₗ[K] K) (D : ℕ)
    (h : ∀ p : K[X], p.natDegree ≤ D → (∀ i, f i p = 0) → p = 0) (l : K[X] →ₗ[K] K) :
    ∃ c : ι → K, ∀ p : K[X], p.natDegree ≤ D → l p = ∑ i, c i * f i p := by
  classical
  let V := degreeLE K (D : WithBot ℕ)
  let e := LinearMap.pi (fun i => (f i).comp V.subtype)
  have hi : e.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    apply Subtype.ext
    exact h x (natDegree_le_iff_degree_le.mpr (mem_degreeLE.mp x.property)) (congrFun hx)
  obtain ⟨g, hg⟩ := e.exists_leftInverse_of_injective hi
  let a := (l.comp V.subtype).comp g
  refine ⟨fun i => a (Pi.single i 1), fun p hp => ?_⟩
  let x : V := ⟨p, mem_degreeLE.mpr (natDegree_le_iff_degree_le.mp hp)⟩
  have hx : g (e x) = x := DFunLike.congr_fun hg x
  calc
    l p = a (e x) := by change l p = l (g (e x)); rw [hx]
    _ = ∑ i, a (Pi.single i (e x i)) := by rw [← map_sum, Finset.univ_sum_single]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      have eqn : Pi.single i (e x i) = f i p • (Pi.single i (1 : K) : ι → K) := by
        ext j
        simp [Pi.single_apply, e, x, mul_ite]
      rw [eqn, map_smul, smul_eq_mul, mul_comm]

/-- More regular evaluations than the numerator degree suffice to recover
every linear coefficient, including every Laurent jet. -/
theorem reconstruct_regular (s : Finset K) (q : K[X]) (hq : ∀ z ∈ s, q.eval z ≠ 0)
    (D : ℕ) (hD : D < s.card) (l : K[X] →ₗ[K] K) :
    ∃ c : s → K, ∀ p : K[X], p.natDegree ≤ D →
      l p = ∑ z : s, c z * (p.eval z.val / q.eval z.val) := by
  have h (p : K[X]) (hp : p.natDegree ≤ D) (hv : ∀ z : s, jet z.val q 0 p = 0) : p = 0 := by
    apply zero_of_jets s (fun _ => 1) (fun _ => q) hq (by simpa using hp.trans_lt hD)
    intro z hz i hi
    have : i = 0 := by omega
    subst i
    exact hv ⟨z, hz⟩
  simpa only [jet_zero] using reconstruct (fun z : s => jet z.val q 0) D h l

/-- Regular evaluations recover even a specified coefficient at a pole. -/
theorem recover_coefficient (s : Finset K) (q : K[X]) (hq : ∀ z ∈ s, q.eval z ≠ 0)
    (D : ℕ) (hD : D < s.card) (y : K) (i : ℤ) :
    ∃ c : s → K, ∀ p : K[X], p.natDegree ≤ D →
      (laurent y p q).coeff i = ∑ z : s, c z * (p.eval z.val / q.eval z.val) := by
  let l : K[X] →ₗ[K] K :=
    { toFun := fun p => (laurent y p q).coeff i
      map_add' := by intros; simp [laurent, add_div]
      map_smul' := by
        intro c p
        simp only [laurent, taylor_mul, taylor_C, Polynomial.smul_eq_C_mul, Polynomial.coe_mul,
          Polynomial.coe_C, map_mul, HahnSeries.ofPowerSeries_C, HahnSeries.C_apply, mul_div_assoc,
          HahnSeries.coeff_single_mul, sub_zero, smul_eq_mul, RingHom.id_apply] }
  exact reconstruct_regular s q hq D hD l

/-- The initial jets jointly determine any bounded-degree numerator
when their total length exceeds the degree bound. -/
theorem reconstruct_jets (s : Finset K) (n : K → ℕ) (q : K → K[X])
    (hq : ∀ z ∈ s, (q z).eval z ≠ 0) (D : ℕ) (hD : D < ∑ z ∈ s, n z) (l : K[X] →ₗ[K] K) :
    ∃ c : (Σ z : s, Fin (n z.val)) → K, ∀ p : K[X], p.natDegree ≤ D →
      l p = ∑ i, c i * jet i.1.val (q i.1.val) i.2.val p := by
  apply reconstruct
  intro p hp hv
  exact zero_of_jets s n q hq (hp.trans_lt hD) (fun z hz i hi => hv ⟨⟨z, hz⟩, ⟨i, hi⟩⟩)

/-- At seams keep orders through `-L`, at insertion marks through `-1`,
and at the designated collector through `g*L`. -/
def orders [DecidableEq K] (seams : Finset K) (collector : K) (d : K → ℕ) (g L : ℕ)
    (z : K) : ℕ :=
  if z ∈ seams then d z + 1 - L else d z + if z = collector then g * L + 1 else 0

omit [Field K] in
private theorem enough_orders [DecidableEq K] {s seams : Finset K} (hs : seams ⊆ s)
    {collector : K} (hc : collector ∈ s) (hc' : collector ∉ seams) (d : K → ℕ)
    {g : ℕ} (hg : seams.card ≤ g) (L : ℕ) :
    ∑ z ∈ s, d z < ∑ z ∈ s, orders seams collector d g L z := by
  have step (z : K) : d z + (if z = collector then g * L + 1 else 0) ≤
      orders seams collector d g L z + (if z ∈ seams then L else 0) := by
    unfold orders
    by_cases h : z ∈ seams
    · have hz : z ≠ collector := fun e => hc' (e ▸ h)
      simp only [if_pos h, if_neg hz, add_zero]
      omega
    · simp [h]
  have h := Finset.sum_le_sum (s := s) (fun z _ => step z)
  have he : s.filter (· ∈ seams) = seams := by ext z; simp [and_iff_right_of_imp (hs ·)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos hc,
    ← Finset.sum_filter, he, Finset.sum_const, nsmul_eq_mul, Nat.cast_id] at h
  have := Nat.mul_le_mul_right L hg
  omega

/-- The same Laurent reconstruction weights work for all numerators bounded
at infinity after division by the common denominator. -/
theorem reconstruct_motion [DecidableEq K] {s seams : Finset K} (hs : seams ⊆ s)
    {collector : K} (hc : collector ∈ s) (hc' : collector ∉ seams) (d : K → ℕ)
    {g : ℕ} (hg : seams.card ≤ g) (L : ℕ) (x : K) :
    ∃ c : (Σ z : s, Fin (orders seams collector d g L z.val)) → K, ∀ p : K[X],
      p.natDegree ≤ (poles s d).natDegree →
      p.eval x / (poles s d).eval x =
        ∑ i, c i * (laurent i.1.val p (poles s d)).coeff ((i.2.val : ℤ) - d i.1.val) := by
  have hD := enough_orders hs hc hc' d hg L
  rw [← degree_poles] at hD
  obtain ⟨c, he⟩ := reconstruct_jets s _ (fun z => poles (s.erase z) d)
    (fun z _ => poles_eval d (Finset.notMem_erase z s)) _ hD (jet x (poles s d) 0)
  refine ⟨c, fun p hp => ?_⟩
  rw [← jet_zero, he p hp]
  apply Finset.sum_congr rfl
  intro i _
  rw [poles_split d i.1.property, coeff_laurent _ _ _ _ (poles_eval d (Finset.notMem_erase _ _))]

end OAI.LinearAlgebra.MatrixExponent.Sphere.Motion
end

/-! # Reading Laurent coefficients in the doubled collision coordinate -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Motion

open Polynomial
variable {K : Type*} [Field K]

theorem expand_taylor (P : ℕ) (hP : P ≠ 0) (z : K) (p : K[X]) :
    PowerSeries.expand P hP (taylor z p : PowerSeries K) =
      (p.comp (X ^ P + C z) : PowerSeries K) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, add_comp]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial]
    simp [PowerSeries.expand_C]

theorem jet_of_dvd (z : K) (p q w : K[X]) (hq : q.eval z ≠ 0) (N i : ℕ) (hi : 2 * i < N)
    (he : X ^ N ∣ p.comp (X ^ 2 + C z) - q.comp (X ^ 2 + C z) * w) :
    jet z q i p = w.coeff (2 * i) := by
  let f := PowerSeries.expand (R := K) 2 (by decide)
  let a : PowerSeries K := taylor z p
  let b : PowerSeries K := taylor z q
  have hb : PowerSeries.constantCoeff b ≠ 0 := by simpa [b, taylor_coeff_zero] using hq
  have inv : f b * f b⁻¹ = 1 := by rw [← map_mul, PowerSeries.mul_inv_cancel b hb, map_one]
  have dvd : PowerSeries.X ^ N ∣ f a - f b * (w : PowerSeries K) := by
    obtain ⟨v, hv⟩ := he
    refine ⟨v, ?_⟩
    simpa only [a, b, f, expand_taylor, Polynomial.coe_sub, Polynomial.coe_mul,
      Polynomial.coe_pow, Polynomial.coe_X] using congrArg (fun t : K[X] => (t : PowerSeries K)) hv
  have dvd' : PowerSeries.X ^ N ∣ f (a * b⁻¹) - (w : PowerSeries K) := by
    have e := dvd_mul_of_dvd_left dvd (f b⁻¹)
    rwa [sub_mul, mul_right_comm (f b), inv, one_mul, ← map_mul] at e
  have h := PowerSeries.X_pow_dvd_iff.mp dvd' (2 * i) hi
  change PowerSeries.coeff i (a * b⁻¹) = _
  simpa only [map_sub, sub_eq_zero, f, PowerSeries.coeff_expand_mul, coeff_coe] using h

end OAI.LinearAlgebra.MatrixExponent.Sphere.Motion
end

/-!
# Coupled motion in two coordinates

The two parameters are `z^P` and `z`, with `P` a characteristic
power. Pole bounds make the convolution at each order a finite sum.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Motion

open Polynomial
variable {K : Type*} [Field K]

def coupled (P : ℕ) (a b : K[X]) : K[X] := a.comp (X ^ P) * b

def pairs (P d e : ℕ) (j : ℤ) : Finset (ℤ × ℤ) :=
  let n := j + P * d + e
  if n < 0 then ∅ else
    ((Finset.range (n.toNat + 1)).filter (P ∣ ·)).image
      (fun i => (((i / P : ℕ) : ℤ) - d, n - i - e))

theorem mem_pairs {P d e : ℕ} {j : ℤ} {x : ℤ × ℤ} (h : x ∈ pairs P d e j) :
    P * x.1 + x.2 = j ∧ -(d : ℤ) ≤ x.1 ∧ -(e : ℤ) ≤ x.2 := by
  unfold pairs at h
  dsimp only at h
  split_ifs at h with he
  · simp at h
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
  simp only [Finset.mem_filter, Finset.mem_range] at hi
  have he' : (P : ℤ) * ((i / P : ℕ) : ℤ) = i := by
    exact_mod_cast Nat.mul_div_cancel' hi.2
  simp only [mul_sub, he']
  have : 0 ≤ ((i / P : ℕ) : ℤ) := Int.natCast_nonneg _
  omega

def regular (z : K) (a b : K[X]) : PowerSeries K :=
  (taylor z a : PowerSeries K) * (taylor z b : PowerSeries K)⁻¹

theorem regular_mul (z : K) (a b : K[X]) (h : b.eval z ≠ 0) :
    regular z a b * (taylor z b : PowerSeries K) = taylor z a := by
  rw [regular, mul_assoc, PowerSeries.inv_mul_cancel, mul_one]
  simpa [taylor_coeff_zero] using h

variable (p l : ℕ) [ExpChar K p]

private theorem taylor_coupled (z : K) (a b : K[X]) :
    (taylor z (coupled (p ^ l) a b) : PowerSeries K) =
      PowerSeries.expand (p ^ l) (expChar_pow_pos K p l).ne'
        (taylor (z ^ (p ^ l)) a : PowerSeries K) * (taylor z b : PowerSeries K) := by
  rw [expand_taylor, coupled, taylor_mul, Polynomial.coe_mul, taylor_apply, comp_assoc,
    pow_comp, X_comp, add_pow_expChar_pow, map_pow]

private theorem regular_coupled (z : K) (a b c d : K[X])
    (hb : b.eval (z ^ (p ^ l)) ≠ 0) (hd : d.eval z ≠ 0) :
    regular z (coupled (p ^ l) a c) (coupled (p ^ l) b d) =
      PowerSeries.expand (p ^ l) (expChar_pow_pos K p l).ne' (regular (z ^ (p ^ l)) a b) *
        regular z c d := by
  have he : (coupled (p ^ l) b d).eval z ≠ 0 := by simp [coupled, hb, hd]
  have ht : (taylor z (coupled (p ^ l) b d) : PowerSeries K) ≠ 0 := by
    intro hh
    apply he
    simpa only [constantCoeff_coe, taylor_coeff_zero, map_zero] using congrArg PowerSeries.constantCoeff hh
  apply mul_right_cancel₀ ht
  rw [regular_mul _ _ _ he, taylor_coupled p l, taylor_coupled p l,
    mul_mul_mul_comm, ← map_mul, regular_mul _ _ _ hb, regular_mul _ _ _ hd]

theorem coupled_poles (z : K) (q₁ q₂ : K[X]) (d e : ℕ) :
    coupled (p ^ l) ((X - C (z ^ (p ^ l))) ^ d * q₁) ((X - C z) ^ e * q₂) =
      (X - C z) ^ (p ^ l * d + e) * coupled (p ^ l) q₁ q₂ := by
  unfold coupled
  rw [mul_comp, pow_comp, sub_comp, X_comp, C_comp, map_pow, ← sub_pow_expChar_pow,
    ← pow_mul, mul_mul_mul_comm, ← pow_add]

/-- Convolve the two Laurent expansions. The first coordinate moves at
`p^l` times the order of the second. No choice of numerator enters the
summation range. -/
theorem coupled_coeff (z : K) (a b q₁ q₂ : K[X]) (d e : ℕ)
    (h₁ : q₁.eval (z ^ (p ^ l)) ≠ 0) (h₂ : q₂.eval z ≠ 0) (j : ℤ) :
    let P := p ^ l
    let Q₁ := (X - C (z ^ P)) ^ d * q₁
    let Q₂ := (X - C z) ^ e * q₂
    (laurent z (coupled P a b) (coupled P Q₁ Q₂)).coeff j =
      ∑ v ∈ pairs P d e j, (laurent (z ^ P) a Q₁).coeff v.1 * (laurent z b Q₂).coeff v.2 := by
  intro P Q₁ Q₂
  have hq : (coupled P q₁ q₂).eval z ≠ 0 := by simp [coupled, P, h₁, h₂]
  have eqn : coupled P Q₁ Q₂ = (X - C z) ^ (P * d + e) * coupled P q₁ q₂ :=
    coupled_poles p l z q₁ q₂ d e
  rw [eqn]
  let n : ℤ := j + P * d + e
  by_cases low : n < 0
  · rw [coeff_below _ _ _ _ hq _ (by unfold n at low; push_cast; omega)]
    rw [pairs, if_pos low, Finset.sum_empty]
  have hn : ((n.toNat : ℕ) : ℤ) - (P * d + e : ℕ) = j := by dsimp [n] at *; omega
  have hl := coeff_laurent z (coupled P a b) (coupled P q₁ q₂) (P * d + e) hq n.toNat
  rw [hn] at hl
  rw [hl]
  change PowerSeries.coeff n.toNat (regular z (coupled P a b) (coupled P q₁ q₂)) = _
  rw [regular_coupled p l z a q₁ b q₂ h₁ h₂, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [PowerSeries.coeff_expand, ite_mul, zero_mul, ← Finset.sum_filter]
  have he : Function.Injective (fun i : ℕ => (((i / P : ℕ) : ℤ) - d, n - i - e)) := by
    intro x y h
    have h' := congrArg Prod.snd h
    dsimp only at h'
    omega
  rw [pairs, if_neg low, Finset.sum_image he.injOn]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_range] at hi
  change _ = (laurent _ a Q₁).coeff (((i / P : ℕ) : ℤ) - d) * (laurent z b Q₂).coeff (n - i - e)
  have hi' : n - i = ((n.toNat - i : ℕ) : ℤ) := by omega
  rw [hi', coeff_laurent _ _ _ _ h₁, coeff_laurent _ _ _ _ h₂]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Sphere.Motion
end

/-!
# Two-site fusion

Specialize the cluster expansion to offsets zero and one. Pairing the
translated modes with the reversed output wedge gives the matrix entry
used in transposition at a seam.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere

variable {F R : Type*} [Field F] [CommRing R] [Algebra F R] {r : ℕ}

def offsets (F : Type*) [Field F] (a x : List (Mode r)) : List (Site F r) :=
  a.map (0, ·) ++ x.map (1, ·)

private def place (F : Type*) [Field F] : Mark r → Site F r ⊕ Mode r
  | (.origin, x) => .inl (0, x)
  | (.middle, x) => .inl (1, x)
  | (_, x) => .inr x

theorem translate_zero (x y : Mode r) :
    translate ((0 : F), x) y = if x = y then 1 else 0 := by
  unfold translate
  by_cases hs : x.1 = y.1
  · simp only [Prod.ext_iff, hs, true_and, ↓reduceIte]
    rcases lt_trichotomy x.2 y.2 with h | h | h
    · simp [h.ne, zero_pow (Nat.sub_ne_zero_of_lt h)]
    · simp [h]
    · simp [h.ne', Nat.choose_eq_zero_of_lt h]
  · simp [Prod.ext_iff, hs]

private theorem block_place (x y : Mark r) (hx : x.1 ≠ .dual) (hy : y.1 ≠ .dual) :
    blockPair (place F x) (place F y) = pairing F x y := by
  obtain ⟨s, x⟩ := x
  obtain ⟨t, y⟩ := y
  cases s <;> cases t <;> try contradiction
  all_goals
    simp only [place, blockPair, translate_zero]
  case middle.origin =>
    rw [fieldKernel_skew (0, y) (1, x), pairing_skew F (.origin, y) (.middle, x)]
    simp [fieldKernel, coeff, pairing]
    rfl
  all_goals
    by_cases h : x.1 = y.1 <;>
      simp [fieldKernel, coeff, translate, pairing, Prod.ext_iff, h, eq_comm, pow_succ]
  all_goals rfl

theorem blockCoeff_offsets (a x : List (Mode r)) (b : Wedge r) :
    blockCoeff (offsets F a x) b = fusion F a x b.val := by
  let xs := marks .origin a ++ marks .middle x ++ marks .infinity b.val.reverse
  have h : ∀ z ∈ xs, z.1 ≠ .dual := by
    simp only [xs, marks, List.forall_mem_append, List.forall_mem_map]
    simp
  have e : (offsets F a x).map Sum.inl ++ b.val.reverse.map Sum.inr = xs.map (place F) := by
    simp [xs, marks, offsets, List.map_map, Function.comp_def, place]
  unfold blockCoeff fusion
  rw [e, wick_map]
  exact wick_eq_on _ _ _ (fun z hz t ht => block_place z t (h z hz) (h t ht))

/-- Two sites at `c` and `c + u²`, scaled by `u` to their doubled
energies to remove the pole. Spectators stay at fixed positions. -/
def collision (c : F) (u : R) (N : ℕ) (a x : List (Mode r)) (ys : List (Site F r)) : R :=
  wick (Cluster.pair u N) ((offsets F a x).map (.moving c) ++ ys.map .fused)

/-- Exact through degree `N-1`, with no invertibility assumption on two. -/
theorem fusion_expansion (c : F) (u : R) (N : ℕ) (hu : u ^ N = 0)
    (a x : List (Mode r)) (ys : List (Site F r)) :
    collision c u N a x ys =
      ∑ b : LevelLE r N, u ^ energy b.val.val * algebraMap F R (fusion F a x b.val.val) *
        algebraMap F R (wick fieldKernel (b.val.val.map (c, ·) ++ ys)) := by
  have h := Cluster.block u N c hu (offsets F a x) [] (ys.map .fused)
    (by simp) (by simp only [List.forall_mem_map, Cluster.belongs, not_false_eq_true, implies_true])
  simp only [List.nil_append, blockCoeff_offsets] at h
  rw [collision, h]
  apply Finset.sum_congr rfl
  intro b _
  have e := wick_map (Cluster.pair u N) Cluster.Leg.fused (b.val.val.map (c, ·) ++ ys)
  simpa only [List.map_append, List.map_map, Function.comp_def, Cluster.pair, wick_hom]
    using congrArg (fun t => u ^ energy b.val.val * algebraMap F R (fusion F a x b.val.val) * t) e

end OAI.LinearAlgebra.MatrixExponent.Sphere
end

/-!
# Moving one insertion on a sphere

The affine trajectories consist of the identity and the constant maps
to the stationary marks. Clearing the finite collisions gives a numerator
whose degree does not exceed the denominator degree.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Motion

open Polynomial Routing
open scoped Classical
variable {F : Type} {R : Type*} [Field F] [CommRing R] [Algebra F R] {r : ℕ}

def trajectories (s : Finset F) : Option s → Fin 2 → F
  | none => ![1, 0]
  | some z => ![0, z.val]

def direction (z : F) := some (-z)

private theorem injective_direction : Function.Injective (direction (F := F)) :=
  fun _ _ h => neg_injective (Option.some.inj h)

theorem directions_eq (s : Finset F) :
    directions (trajectories s) = insert none (s.image direction) := by
  ext d
  constructor
  · intro h
    rcases Finset.mem_insert.mp h with he | h
    · exact Finset.mem_insert.mpr (.inl he)
    obtain ⟨_, hl, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp hl
    cases i <;> cases j <;> simp [trajectories, through, direction, div_neg]
  · intro h
    rcases Finset.mem_insert.mp h with he | h
    · simp [he, directions]
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h
    have hpole : Routing.pole (trajectories s none) (trajectories s (some ⟨z, hz⟩)) = direction z := by
      simp [Routing.pole, through, trajectories, direction]
    rw [← hpole]
    exact pole_mem (trajectories s) none (some ⟨z, hz⟩)

private theorem none_not_mem (s : Finset F) : none ∉ s.image direction := by
  simp [direction]

theorem denominator_eq (s : Finset F) (x : R) :
    denominator (directions (trajectories s)) x 1 =
      ∏ z ∈ s, (x - algebraMap F R z) := by
  rw [directions_eq, denominator, Finset.prod_insert (none_not_mem s),
    Finset.prod_image injective_direction.injOn]
  simp [linearFactor, direction, sub_eq_add_neg]

theorem erase_direction (s : Finset F) (x : F) :
    (directions (trajectories s)).erase (some (-x)) = directions (trajectories (s.erase x)) := by
  rw [directions_eq, directions_eq]
  ext y
  simp [direction]
  grind

def numerator (s : Finset F) (xs : List (Option s × Mode r)) : F[X] :=
  correlatorPoly (trajectories s) X 1 xs

def denominatorPoly (s : Finset F) (xs : List (Option s × Mode r)) : F[X] :=
  poles s (fun _ => weight xs / 2)

theorem degree_numerator (s : Finset F) (xs : List (Option s × Mode r)) :
    (numerator s xs).natDegree ≤ (denominatorPoly s xs).natDegree := by
  have h := (correlator_form (trajectories s) xs).1
  rw [directions_eq, Finset.card_insert_of_notMem (none_not_mem s),
    Finset.card_image_of_injective _ injective_direction] at h
  simpa [numerator, denominatorPoly, degree_poles] using h

theorem aeval_poles (s : Finset F) (e : ℕ) (x : R) :
    aeval x (poles s (fun _ => e)) = denominator (directions (trajectories s)) x 1 ^ e := by
  simp only [poles, map_prod, map_pow, map_sub, aeval_X, aeval_C, denominator_eq, Finset.prod_pow]

/-- Place the moving insertion at an arbitrary extension-field point. -/
def atPoint {E : Type*} [Field E] [Algebra F E] {s : Finset F}
    (x : E) (j : Option s × Mode r) : Site E r :=
  (j.1.elim x (fun z => algebraMap F E z.val), j.2)

/-- This specialization is valid even at a transcendental point over a
finite field. -/
theorem eval_sphere_over {E : Type*} [Field E] [Algebra F E] (s : Finset F)
    (xs : List (Option s × Mode r)) (x : E) (hx : ∀ z ∈ s, x ≠ algebraMap F E z) :
    aeval x (numerator s xs) / aeval x (denominatorPoly s xs) =
      wick fieldKernel (xs.map (atPoint x)) := by
  have hd : denominator (directions (trajectories s)) x 1 ≠ 0 := by
    rw [denominator_eq]
    exact Finset.prod_ne_zero_iff.mpr fun z hz => sub_ne_zero.mpr (hx z hz)
  have hp (z : Option s) : position (trajectories s z) x 1 =
      z.elim x (fun t => algebraMap F E t.val) := by
    cases z <;> simp [position, trajectories]
  rw [wick_map, numerator, denominatorPoly, aeval_poles, correlator_map, aeval_X, map_one,
    correlator_specialize _ _ _ hd, mul_div_cancel_left₀ _ (pow_ne_zero _ hd)]
  simp only [hp, atPoint]

theorem eval_sphere (s : Finset F) (xs : List (Option s × Mode r)) (x : F) (hx : x ∉ s) :
    (numerator s xs).eval x / (denominatorPoly s xs).eval x =
      wick fieldKernel (xs.map (atPoint x)) := by
  have hr : ∀ z ∈ s, x ≠ algebraMap F F z := by
    intro z hz h
    exact hx (h ▸ hz)
  simpa only [coe_aeval_eq_eval] using eval_sphere_over s xs x hr

end OAI.LinearAlgebra.MatrixExponent.Sphere.Motion
end

/-!
# Laurent coefficients of a moving insertion

At a collision with a stationary mark only the two incident blocks are
fused. All other marks are spectators. Remove their weight and the
regular denominator from the truncated polynomial identity.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Motion

open Polynomial Routing
open scoped Classical
variable {F R : Type} [Field F] [CommRing R] [Algebra F R] {r : ℕ} {s : Finset F}

/-- Stationary modes, moving modes, then spectators. -/
def triple (c : s) (a x : List (Mode r)) (ys : List (s × Mode r)) :
    List (Option s × Mode r) :=
  a.map (some c, ·) ++ x.map (none, ·) ++ ys.map (fun y => (some y.1, y.2))

def spectators (ys : List (s × Mode r)) : List (Site F r) := ys.map (fun y => (y.1.val, y.2))

private def leg (c : s) : Option s × Mode r → Cluster.Leg F r
  | (none, i) => .moving c.val (1, i)
  | (some d, i) => if d = c then .moving c.val (0, i) else .fused (d.val, i)

private def scale (u : R) (c : s) : Option s × Mode r → R
  | (none, _) => 1
  | (some d, i) => if d = c then 1 else Cluster.weight u i

private theorem moving_fixed (u : R) (N : ℕ) (c d : F) (x : Site F r) (y : Mode r)
    (h : c ≠ d) :
    Cluster.pair u N (.moving c x) (.moving d (0, y)) =
      Cluster.weight u y * Cluster.pair u N (.moving c x) (.fused (d, y)) := by
  simp only [Cluster.pair, h, ↓reduceIte, mul_assoc, mul_left_comm]

private theorem fixed_moving (u : R) (N : ℕ) (c d : F) (x : Site F r) (y : Mode r)
    (h : c ≠ d) :
    Cluster.pair u N (.moving d (0, y)) (.moving c x) =
      Cluster.weight u y * Cluster.pair u N (.fused (d, y)) (.moving c x) := by
  rw [Cluster.pair_skew u N (.moving c x), moving_fixed _ _ _ _ _ _ h,
    Cluster.pair_skew u N (.moving c x), mul_neg]

private theorem both_fixed (u : R) (N : ℕ) (hu : u ^ N = 0) (c d : F) (x y : Mode r) :
    Cluster.pair u N (.moving c (0, x)) (.moving d (0, y)) =
      Cluster.weight u x * Cluster.weight u y * Cluster.pair u N (.fused (c, x)) (.fused (d, y)) := by
  by_cases h : c = d
  · simp [Cluster.pair, h, fieldKernel, Sphere.coeff]
  · have hs (z : R) : shifted u z 0 N = z := by simpa using shifted_mul u z 0 N hu
    simp only [Cluster.pair, h, ↓reduceIte, Cluster.sep, sub_self, map_zero, hs, fieldKernel]
    unfold Sphere.coeff
    split <;> simp only [map_pow, map_mul, map_natCast, map_zero, map_one, map_neg]

private theorem normalized_kernel (u : R) (N : ℕ) (hu : u ^ N = 0) (c : s)
    (x y : Option s × Mode r) :
    clusterKernel u N (fun i => projection (trajectories s i) (some (-c.val)))
      (fun i => collisionOffset (trajectories s i) (some (-c.val))) x y =
        scale u c x * scale u c y * Cluster.pair u N (leg c x) (leg c y) := by
  have eq (x y : Option s × Mode r) :
      clusterKernel u N (fun i => projection (trajectories s i) (some (-c.val)))
        (fun i => collisionOffset (trajectories s i) (some (-c.val))) x y =
      Cluster.pair u N
        (.moving (projection (trajectories s x.1) (some (-c.val)))
          (collisionOffset (trajectories s x.1) (some (-c.val)), x.2))
        (.moving (projection (trajectories s y.1) (some (-c.val)))
          (collisionOffset (trajectories s y.1) (some (-c.val)), y.2)) :=
    by rw [Cluster.pair_moving]; rfl
  rw [eq]
  rcases x with ⟨_|d, x⟩ <;> rcases y with ⟨_|e, y⟩ <;>
    simp [collisionOffset, projection, trajectories, leg, scale]
  · split_ifs with he
    · simp [he]
    · exact moving_fixed u N _ _ _ _ (Subtype.val_injective.ne (Ne.symm he))
  · split_ifs with hd
    · simp [hd]
    · exact fixed_moving u N _ _ _ _ (Subtype.val_injective.ne (Ne.symm hd))
  · by_cases hd : d = c <;> by_cases he : e = c <;> simp [hd, he]
    · exact moving_fixed u N _ _ _ _ (Subtype.val_injective.ne (Ne.symm he))
    · exact fixed_moving u N _ _ _ _ (Subtype.val_injective.ne (Ne.symm hd))
    · exact both_fixed u N hu _ _ _ _

private theorem normalized_wick (u : R) (N : ℕ) (hu : u ^ N = 0) (c : s)
    (a x : List (Mode r)) (ys : List (s × Mode r)) (hy : ∀ y ∈ ys, y.1 ≠ c) :
    wick (clusterKernel u N (fun i => projection (trajectories s i) (some (-c.val)))
      (fun i => collisionOffset (trajectories s i) (some (-c.val)))) (triple c a x ys) =
      u ^ weight ys * collision c.val u N a x (spectators ys) := by
  have fixed :
      (ys.map (fun y => scale u c (some y.1, y.2))).prod = u ^ weight ys ∧
      ys.map (fun y => leg c (some y.1, y.2)) = (spectators ys).map .fused := by
    induction ys with
    | nil => simp [weight, energy, spectators]
    | cons y ys ih =>
      simp only [List.forall_mem_cons] at hy
      obtain ⟨e, t⟩ := ih hy.2
      simp only [List.map_cons, List.prod_cons, weight_cons, pow_add, e, t]
      simp [leg, scale, hy.1, spectators, Cluster.weight, pow_add]
  rw [wick_eq_on _ _ _ (fun z _ t _ => normalized_kernel u N hu c z t), wick_scale_rows,
    ← wick_map]
  simp only [triple, List.map_append, List.map_map, List.prod_append, Function.comp_def, fixed.1, fixed.2]
  simp [leg, scale, collision, offsets, List.map_map, Function.comp_def]

private theorem local_numerator (u : R) (N : ℕ) (hu : u ^ N = 0) (c : s)
    (a x : List (Mode r)) (ys : List (s × Mode r)) (hy : ∀ y ∈ ys, y.1 ≠ c) :
    let xs := triple c a x ys
    let z := u ^ 2 + algebraMap F R c.val
    aeval z (numerator s xs) =
      aeval z (poles (s.erase c.val) (fun _ => weight xs / 2)) *
        (u ^ weight ys * collision c.val u N a x (spectators ys)) := by
  intro xs z
  have hd : some (-c.val) ∈ directions (trajectories s) := by
    rw [directions_eq]
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ c.property)
  have h := local_correlator (trajectories s) _ hd u N hu (triple c a x ys)
  simp only [localX, localY, map_neg, sub_neg_eq_add, erase_direction,
    normalized_wick u N hu c a x ys hy] at h
  rw [numerator, correlator_map, aeval_X, map_one, aeval_poles]
  exact h

def outcome (c : F) (a x : List (Mode r)) (ys : List (Site F r)) (b : Wedge r) : F :=
  fusion F a x b.val * wick fieldKernel (b.val.map (c, ·) ++ ys)

private def series (c : s) (a x : List (Mode r)) (ys : List (s × Mode r)) (N : ℕ) : F[X] :=
  ∑ b : LevelLE r N, X ^ (weight ys + energy b.val.val) * C (outcome c.val a x (spectators ys) b.val)

private theorem local_dvd (c : s) (a x : List (Mode r)) (ys : List (s × Mode r))
    (hy : ∀ y ∈ ys, y.1 ≠ c) (N : ℕ) :
    let xs := triple c a x ys
    let z := X ^ 2 + C c.val
    X ^ N ∣ (numerator s xs).comp z -
      (poles (s.erase c.val) (fun _ => weight xs / 2)).comp z * series c a x ys N := by
  intro xs z
  let u := jetVar F N
  have hu : u ^ N = 0 := jetVar_pow F N
  have em : AdjoinRoot.mkₐ (X ^ N : F[X]) = aeval u := by ext; simp [u, jetVar]
  apply AdjoinRoot.mk_eq_mk.mp
  change AdjoinRoot.mkₐ (X ^ N) _ = AdjoinRoot.mkₐ (X ^ N) _
  rw [em, map_mul, aeval_comp, aeval_comp]
  simp only [z, map_add, map_pow, aeval_X, aeval_C]
  rw [local_numerator u N hu c a x ys hy, fusion_expansion _ _ _ hu]
  congr 1
  simp only [series, map_sum, map_mul, map_pow, aeval_X, aeval_C, outcome, Finset.mul_sum, pow_add,
    mul_assoc]

/-- Laurent coefficient at order `i - H`, with common pole bound `H`.
The degree `2*i` includes the fixed weight of the spectators. -/
private theorem coeff_fusion_truncated (c : s) (a x : List (Mode r)) (ys : List (s × Mode r))
    (hy : ∀ y ∈ ys, y.1 ≠ c) (i N : ℕ) (hi : 2 * i < N) :
    let xs := triple c a x ys
    (laurent c.val (numerator s xs) (denominatorPoly s xs)).coeff
        ((i : ℤ) - (weight xs / 2 : ℕ)) =
      ∑ b : LevelLE r N, if weight ys + energy b.val.val = 2 * i
        then outcome c.val a x (spectators ys) b.val else 0 := by
  intro xs
  let d : F → ℕ := fun _ => weight xs / 2
  have hq : (poles (s.erase c.val) d).eval c.val ≠ 0 :=
    poles_eval d (Finset.notMem_erase _ _)
  rw [denominatorPoly, poles_split d c.property, coeff_laurent _ _ _ _ hq,
    jet_of_dvd _ _ _ _ hq N i hi (local_dvd c a x ys hy N)]
  simp [series, Polynomial.finsetSum_coeff, eq_comm]

omit [Field F] in
theorem weight_triple (c : s) (a x : List (Mode r)) (ys : List (s × Mode r)) :
    weight (triple c a x ys) = energy a + energy x + weight ys := by
  simp [triple, weight, energy, List.map_map, Function.comp_def, add_assoc]

private theorem outcome_odd (c : s) (a x : List (Mode r)) (ys : List (s × Mode r))
    (h : weight (triple c a x ys) % 2 = 1) (b : Wedge r) :
    outcome c.val a x (spectators ys) b = 0 := by
  have e := energy_mod_two ((triple c a x ys).map Prod.snd)
  change weight (triple c a x ys) % 2 = _ at e
  rw [h] at e
  simp only [triple, List.length_append, List.length_map] at e
  unfold outcome
  by_cases hb : (a.length + x.length + b.val.length) % 2 = 1
  · have : fusion F a x b.val = 0 := by
      apply wick_odd
      simpa only [marks, List.length_append, List.length_map, List.length_reverse] using hb
    rw [this, zero_mul]
  · have : wick fieldKernel (b.val.map (c.val, ·) ++ spectators ys) = 0 := by
      apply wick_odd
      simp only [spectators, List.length_append, List.length_map]
      omega
    rw [this, mul_zero]

private theorem sum_level (e N : ℕ) (he : e ≤ N) (f : Wedge r → F) :
    (∑ b : LevelLE r N, if energy b.val.val = e then f b.val else 0) =
      ∑ b : Level r e, f b.val := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun b hb => ⟨b.val, (Finset.mem_filter.mp hb).2⟩)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro b _ d _ h
    exact Subtype.ext (congrArg (fun b : Level r e => b.val) h)
  · intro b _
    exact ⟨⟨b.val, b.property.le.trans he⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.property⟩, rfl⟩

/-- At Laurent order `j` the two colliding states fuse through precisely
doubled energy `energy a + energy x + 2*j`, independently of the spectators. -/
theorem coeff_fusion (c : s) (a x : List (Mode r)) (ys : List (s × Mode r))
    (hy : ∀ y ∈ ys, y.1 ≠ c) (j : ℤ) :
    let xs := triple c a x ys
    let e := (energy a : ℤ) + energy x + 2 * j
    (laurent c.val (numerator s xs) (denominatorPoly s xs)).coeff j =
      if e < 0 then 0 else ∑ b : Level r e.toNat, outcome c.val a x (spectators ys) b.val := by
  intro xs e
  have hw : weight xs = energy a + energy x + weight ys := weight_triple c a x ys
  let d := weight xs / 2
  by_cases low : j < -(d : ℤ)
  · have he : e < 0 := by dsimp [e, d] at *; omega
    rw [if_pos he, denominatorPoly, poles_split _ c.property]
    exact coeff_below _ _ _ _ (poles_eval _ (Finset.notMem_erase _ _)) _ low
  let i := (j + d).toNat
  let N := 2 * i + 1
  have hj : j = (i : ℤ) - (weight xs / 2 : ℕ) := by unfold i d at *; omega
  rw [hj, coeff_fusion_truncated c a x ys hy i N (by omega)]
  by_cases odd : weight xs % 2 = 1
  · simp only [outcome_odd c a x ys odd, ite_self, Finset.sum_const_zero]
  have hE : e + weight ys = 2 * i := by unfold e; omega
  by_cases neg : e < 0
  · rw [if_pos neg]
    exact Finset.sum_eq_zero (fun b _ => if_neg (by omega))
  rw [if_neg neg, ← sum_level _ N (by omega)]
  apply Finset.sum_congr rfl
  intro b _
  simp only [show weight ys + energy b.val.val = 2 * i ↔ energy b.val.val = e.toNat by omega]

/-- Reconstruct the fusion coefficient from regular evaluations. The
weights depend only on the marks, pole bound, and coefficient index. -/
theorem recover_fusion (c : s) (T : Finset F) (hT : Disjoint T s) (H : ℕ)
    (hH : s.card * H < T.card) (j : ℤ) :
    ∃ f : T → F, ∀ (a x : List (Mode r)) (ys : List (s × Mode r)),
      (∀ y ∈ ys, y.1 ≠ c) → weight (triple c a x ys) / 2 = H →
      let e := (energy a : ℤ) + energy x + 2 * j
      (if e < 0 then 0 else ∑ b : Level r e.toNat, outcome c.val a x (spectators ys) b.val) =
        ∑ z : T, f z * wick fieldKernel ((triple c a x ys).map (atPoint z.val)) := by
  let q := poles s (fun _ => H)
  have hq (z : F) (hz : z ∈ T) : q.eval z ≠ 0 :=
    poles_eval _ (Finset.disjoint_left.mp hT hz)
  obtain ⟨f, hf⟩ := recover_coefficient T q hq q.natDegree (by simpa [q, degree_poles] using hH)
    c.val j
  refine ⟨f, fun a x ys hy he => ?_⟩
  let xs := triple c a x ys
  have e : denominatorPoly s xs = q := by unfold denominatorPoly; rw [he]
  rw [← e] at hf
  dsimp only
  rw [← coeff_fusion c a x ys hy j, hf _ (degree_numerator s xs)]
  exact Finset.sum_congr rfl fun z _ =>
    congrArg (f z * ·) (eval_sphere s xs z.val (Finset.disjoint_left.mp hT z.property))

end OAI.LinearAlgebra.MatrixExponent.Sphere.Motion
end


