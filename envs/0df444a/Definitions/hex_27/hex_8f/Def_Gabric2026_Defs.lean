-- Prove2me | Definitions.hex_27.hex_8f.Def_Gabric2026_Defs
-- name    : Gabric2026_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T19:42:22.539428+00:00
-- url     : https://prove2.me/theorems/278f72b0-f02f-5bf9-a418-daef074b3ae5
-- title:
--   Rich words, R_k(n), R^all_k(n), admissible words, substitutions L, H, J, the coprime-pair tree, periods, palindromic suffixes, switches E(w,r), S_w(p,m), P_w(n), F_w(n), I_h(w)
-- statement:
--   Words are lists. factors w is the finset of contiguous factors; palFactors w the distinct nonempty palindromic factors; IsRich w means their number equals the length of w. R k n counts rich words Fin n -> Fin k, Rall k n those that also use every letter. B k n = (k-1)^(1/3) n^(2/3). Admissible w: w is a binary rich word that begins with a longest run of zeroes and ends with a longest run of ones; A m counts admissible words of length m. subL (0 -> 0, 1 -> 01), subH (0 -> 01, 1 -> 1), join x y = subL x ++ subH y. child false (a,b) = (a, a+b), child true (a,b) = (a+b, b); nodeOf p is the vertex of the tree B reached from (1,1) along path p; leafCount m* and leafCost m* are the number of leaves of the truncated tree B_{m*} and the sum of 2(i0+i1) over its leaves. HasPeriod, per (least period), lps (longest palindromic suffix), lpps (longest proper palindromic suffix = palindrome-tree parent), switches w r = E(w,r) as ordered pairs a < b, flankCount w p m = |S_w(p,m)|, palCount and facCount = P_w(n), F_w(n), Ipos w h = I_h(w) (1-indexed positions).
-- source:
--   D. Gabric, Enumeration of rich words, arXiv:2612.24754 (2026), Sections 1 to 5

import Mathlib

/-!
# Definitions for D. Gabric, "Enumeration of rich words" (arXiv:2612.24754)

Words are lists. A word `w` of length `n` is *rich* if it has exactly `n` distinct nonempty
palindromic factors (`n` is the maximum possible, by Droubay, Justin and Pirillo).
-/

set_option autoImplicit false

namespace Gabric2026

variable {α : Type*} [DecidableEq α]

/-- All factors (contiguous subwords) of `w`, as a finset. -/
def factors (w : List α) : Finset (List α) :=
  (w.tails.flatMap List.inits).toFinset

/-- The distinct nonempty palindromic factors of `w`. -/
def palFactors (w : List α) : Finset (List α) :=
  (factors w).filter (fun u => u ≠ [] ∧ u.reverse = u)

/-- A word is rich if it has as many distinct nonempty palindromic factors as letters. -/
def IsRich (w : List α) : Prop := (palFactors w).card = w.length

instance (w : List α) : Decidable (IsRich w) := by unfold IsRich; infer_instance

/-- `R k n`: the number of rich words of length `n` over a `k`-letter alphabet. -/
def R (k n : ℕ) : ℕ :=
  (Finset.univ.filter (fun w : Fin n → Fin k => IsRich (List.ofFn w))).card

/-- `Rall k n`: the number of rich words of length `n` using all `k` letters. -/
def Rall (k n : ℕ) : ℕ :=
  (Finset.univ.filter (fun w : Fin n → Fin k =>
    IsRich (List.ofFn w) ∧ Function.Surjective w)).card

/-- `B k n = (k-1)^{1/3} n^{2/3}`. -/
noncomputable def B (k n : ℕ) : ℝ :=
  ((k : ℝ) - 1) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3)

/-! ## Binary construction -/

/-- A binary word is admissible if it is rich, begins with a longest run of zeroes and ends
with a longest run of ones (so it uses both letters). -/
def Admissible (w : List (Fin 2)) : Prop :=
  IsRich w ∧
  (∃ r t, 1 ≤ r ∧ w = List.replicate r 0 ++ (1 :: t) ∧ ¬ List.replicate (r + 1) 0 <:+: w) ∧
  (∃ s t, 1 ≤ s ∧ w = t ++ (0 :: List.replicate s 1) ∧ ¬ List.replicate (s + 1) 1 <:+: w)

open Classical in
/-- `A m`: the number of admissible binary words of length `m`. -/
noncomputable def A (m : ℕ) : ℕ :=
  (Finset.univ.filter (fun w : Fin m → Fin 2 => Admissible (List.ofFn w))).card

/-- The substitution `L(0) = 0`, `L(1) = 01`. -/
def subL (x : List (Fin 2)) : List (Fin 2) :=
  x.flatMap (fun a => if a = 0 then [0] else [0, 1])

/-- The substitution `H(0) = 01`, `H(1) = 1`. -/
def subH (x : List (Fin 2)) : List (Fin 2) :=
  x.flatMap (fun a => if a = 0 then [0, 1] else [1])

/-- The join `J(x, y) = L(x) H(y)`. -/
def join (x y : List (Fin 2)) : List (Fin 2) := subL x ++ subH y

/-! ## The coprime-pair tree -/

/-- Children in the tree `B`: `false` gives `(i₀, i₀ + i₁)`, `true` gives `(i₀ + i₁, i₁)`. -/
def child : Bool → ℕ × ℕ → ℕ × ℕ
  | false, (a, b) => (a, a + b)
  | true, (a, b) => (a + b, b)

/-- The vertex of `B` reached from the root `(1,1)` along a path of child choices. -/
def nodeOf (p : List Bool) : ℕ × ℕ := p.foldl (fun v c => child c v) (1, 1)

/-- Number of leaves of the subtree of the truncated tree `B_{m*}` rooted at vertex `v`,
computed with `fuel` levels (a vertex is a leaf exactly when its coordinates sum to more
than `m*`). -/
def leavesAux : ℕ → ℕ → ℕ × ℕ → ℕ
  | 0, _, _ => 1
  | f + 1, ms, v =>
    if ms < v.1 + v.2 then 1 else leavesAux f ms (child false v) + leavesAux f ms (child true v)

/-- The number of leaves of the truncated tree `B_{m*}`. The fuel `m*` suffices, since a
vertex at depth `d` has coordinate sum at least `d + 2`. -/
def leafCount (ms : ℕ) : ℕ := leavesAux ms ms (1, 1)

/-- Total `∑ 2(i₀ + i₁)` over the leaves `(i₀, i₁)` of the subtree at `v` (fuel as above):
the length of the root word when every leaf holds `0011` or `0101`. -/
def leafCostAux : ℕ → ℕ → ℕ × ℕ → ℕ
  | 0, _, v => 2 * (v.1 + v.2)
  | f + 1, ms, v =>
    if ms < v.1 + v.2 then 2 * (v.1 + v.2)
    else leafCostAux f ms (child false v) + leafCostAux f ms (child true v)

/-- Root-word length for the truncated tree `B_{m*}`. -/
def leafCost (ms : ℕ) : ℕ := leafCostAux ms ms (1, 1)

/-! ## Periods, palindromic suffixes, switches -/

/-- `p` is a period of `u`: `u[i] = u[i+p]` whenever both positions lie in `u`. -/
def HasPeriod (u : List α) (p : ℕ) : Prop :=
  0 < p ∧ ∀ i, i + p < u.length → u[i]? = u[i + p]?

open Classical in
/-- The least period of a word (equal to its length when no smaller period exists;
`per [] = 0`). -/
noncomputable def per (u : List α) : ℕ := sInf {p | p ≤ u.length ∧ (HasPeriod u p ∨ p = u.length)}

/-- The longest palindromic suffix of `w` (possibly empty). -/
def lps (w : List α) : List α :=
  ((List.range (w.length + 1)).map (fun i => w.drop i)).find? (fun u => u.reverse = u)
    |>.getD []

/-- The longest proper palindromic suffix of a nonempty word `u` (its parent in the
palindrome tree). -/
def lpps (u : List α) : List α := lps u.tail

/-- `E(w, r)`: unordered pairs `{a, b}` of distinct letters with `a r b` a factor of `w`,
encoded as ordered pairs `(a, b)` with `a < b`. -/
def switches {q : ℕ} (w : List (Fin q)) (r : List (Fin q)) : Finset (Fin q × Fin q) :=
  (Finset.univ.filter (fun ab : Fin q × Fin q => ab.1 < ab.2 ∧
    ((ab.1 :: r ++ [ab.2]) ∈ factors w ∨ (ab.2 :: r ++ [ab.1]) ∈ factors w)))

/-- `|S_w(p, m)| = ∑ |E(w, r)|` over palindromic factors `r` with `1 ≤ |r| ≤ m`,
`per r ≤ p`. -/
noncomputable def flankCount {q : ℕ} (w : List (Fin q)) (p m : ℕ) : ℕ :=
  ∑ r ∈ (palFactors w).filter (fun r => r.length ≤ m ∧ per r ≤ p), (switches w r).card

/-- `P_w(n)`: number of distinct palindromic factors of length `n`. -/
def palCount (w : List α) (n : ℕ) : ℕ :=
  ((factors w).filter (fun u => u.length = n ∧ u.reverse = u)).card

/-- `F_w(n)`: number of distinct factors of length `n`. -/
def facCount (w : List α) (n : ℕ) : ℕ :=
  ((factors w).filter (fun u => u.length = n)).card

/-- Positions `i ∈ {2, …, n}` (1-indexed) where the longest palindromic suffix of the
prefix `w₁ ⋯ wᵢ` has length `h`. -/
def Ipos (w : List α) (h : ℕ) : Finset ℕ :=
  (Finset.Icc 2 w.length).filter (fun i => (lps (w.take i)).length = h)

end Gabric2026


