-- Prove2me | Definitions.hex_72.hex_87.Def_EvenCycleListing723_RAM_Inv
-- name    : EvenCycleListing723_RAM_Inv
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T07:27:57.478483+00:00
-- url     : https://prove2.me/theorems/7287908d-14e6-4fa1-9930-466886d01c96
-- title:
--   Memory invariants of the listing program
-- statement:
--   Predicates stating that memory holds the input matrix, the bit table, the color table, adjacency arrays of the current induced graph, BFS marks equal to distances plus one, clean round arrays, and the output written so far; the procedure-specification format.
--
--   **Formalization Note** Supporting module of the formal proof of `EvenCycleListing723.Main.ram_listing`.
-- source:
--   Neha Pant and Virginia Vassilevska Williams, Listing Even Cycles Even Faster, STOC 2027 submission #723, pp.4-8 (Section 3, Lemma 3.1, proof of Theorem 1.1), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/723.pdf; color coding: Alon-Yuster-Zwick JACM 1995

import Definitions.hex_e2.hex_dd.Def_EvenCycleListing723_RAM_Math

set_option autoImplicit false

/-!
# Memory invariants and the format of procedure specifications
-/

namespace ECL
open Light EvenCycleListing723.Main

/-- Cell `i` of array `r` of the memory `m`. -/
def ar (n : ℕ) (m : ℕ → ℤ) (r i : ℕ) : ℤ := m (cell n r i)

theorem arr_eq_ar (n : ℕ) (σ : State) (r i : ℕ) : arr n σ r i = ar n σ.mem r i := rfl

section inv
variable {n : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ → ℤ)

/-- The input adjacency matrix is in place. -/
def InputOK : Prop := by
  classical
  exact ∀ v w : Fin n, m (1 + v.val * n + w.val) = if G.Adj v w then 1 else 0

/-- `bits[v*L+b]` is bit `b` of `v`. -/
def BitsOK (n : ℕ) (m : ℕ → ℤ) (L : ℕ) : Prop :=
  ∀ v < n, ∀ b < L, ar n m 10 (v * L + b) = if Nat.testBit v b then 1 else 0

/-- Row `ci` of the color table is `F ci`. -/
def FamOK (n : ℕ) (m : ℕ → ℤ) (NF : ℕ) (F : ℕ → ℕ → ℕ) : Prop :=
  ∀ ci < NF, ∀ v < n, ar n m 11 (ci * n + v) = F ci v

/-- The adjacency list of `v` in memory. -/
def adjList (n : ℕ) (m : ℕ → ℤ) (v : ℕ) : List ℤ :=
  (List.range (ar n m 2 v).toNat).map fun i => ar n m 0 (v * n + i)

/-- The adjacency arrays represent the graph induced on the alive set `A`. -/
def AdjOK (A : Finset (Fin n)) : Prop :=
  ∀ v : Fin n, ar n m 3 v = (if v ∈ A then 1 else 0) ∧
    (v ∈ A →
      0 ≤ ar n m 2 v ∧ (adjList n m v).Nodup ∧
      (∀ w : Fin n, (w.val : ℤ) ∈ adjList n m v ↔ w ∈ neighbors G A v) ∧
      (∀ x ∈ adjList n m v, 0 ≤ x ∧ x < n) ∧
      ∀ w ∈ neighbors G A v, 0 ≤ ar n m 1 (v * n + w) ∧ ar n m 1 (v * n + w) < ar n m 2 v ∧
        ar n m 0 (v * n + (ar n m 1 (v * n + w)).toNat) = w)

/-- The arrays of one round are clean: marks, layer values, survivors, out-list lengths. -/
def Clean (n : ℕ) (m : ℕ → ℤ) : Prop :=
  ∀ v < n, ar n m 4 v = 0 ∧ ar n m 6 v = 0 ∧ ar n m 7 v = 0 ∧ ar n m 9 v = 0

/-- The coloring arrays are clean (marks may be set). -/
def CleanCol (n : ℕ) (m : ℕ → ℤ) : Prop :=
  ∀ v < n, ar n m 6 v = 0 ∧ ar n m 7 v = 0 ∧ ar n m 9 v = 0

/-- The output written so far is the list of lists `O` (each of length `2k`): count in `scal[2]`,
entries in `outB[1..]`. -/
def OutOK (kk : ℕ) (O : List (List (Fin n))) : Prop :=
  ar n m 13 2 = O.length ∧ (∀ l ∈ O, l.length = 2 * kk) ∧
    ∀ i (h : i < O.flatten.length), ar n m 14 (1 + i) = (O.flatten[i]).val

variable (kk : ℕ) (A : Finset (Fin n)) (u : Fin n)

/-- The marks after the breadth-first search from `u`: `mark[y] = d+1` exactly for the vertices at
distance `d ≤ k` from `u` in the current graph, and `0` outside the ball of radius `k`. -/
def BfsOK : Prop :=
  ∀ y : Fin n, (ar n m 4 y = 0 ↔ y ∉ ball G A u kk) ∧
    ∀ d ≤ kk, (ar n m 4 y = d + 1 ↔ y ∈ ball G A u d ∧ ∀ d' < d, y ∉ ball G A u d')

end inv

/-! ## Specifications of procedures -/

/-- The standing frame facts of every procedure state. -/
def Std (c : Ctx) (m : ℕ → ℤ) : Prop := MB c.B m ∧ m 0 = c.n

/-- `SpecP c h body args Pre T Post`: run from the frame `0 :: args` (calls pass a dummy 0 first, so the
arguments sit in locals 1, 2, …) on any memory satisfying `Pre`, the
procedure body ends within `T m` steps, keeps the standing facts, returns a value in `[0, B]`, and
satisfies `Post m m' ret`. `h` bounds the nesting depth of calls it makes. -/
def SpecP (c : Ctx) (h : ℕ) (body : Stmt) (args : List ℤ) (Pre : (ℕ → ℤ) → Prop)
    (T : (ℕ → ℤ) → ℕ) (Post : (ℕ → ℤ) → (ℕ → ℤ) → ℤ → Prop) : Prop :=
  (∀ a ∈ args, 0 ≤ a ∧ a ≤ c.B) →
  ∀ d (m : ℕ → ℤ), d + h ≤ c.lim.depth → Std c m → Pre m →
    Ends c.lim (prog c.kk) d body ⟨frame (0 :: args), m⟩ (T m)
      (fun σ' => Std c σ'.mem ∧ 0 ≤ σ'.loc 0 ∧ σ'.loc 0 ≤ c.B ∧ Post m σ'.mem (σ'.loc 0))

end ECL


