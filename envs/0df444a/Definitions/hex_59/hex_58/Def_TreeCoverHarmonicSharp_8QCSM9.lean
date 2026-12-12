-- Prove2me | Definitions.hex_59.hex_58.Def_TreeCoverHarmonicSharp_8QCSM9
-- name    : TreeCoverHarmonicSharp_8QCSM9
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T18:00:59.904652+00:00
-- url     : https://prove2.me/theorems/5958dfdc-0423-5465-8d25-af3a9faeab23
-- title:
--   Core Lean 4 Definitions for Exact Home-Only Covers, Dirichlet-Divisor Harmonic Super-Grids, Sharp Bipartite Barriers, and 19.3x Exponent Compression
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Home-Only Covers, Dirichlet-Divisor Harmonic Super-Grids, Sharp Bipartite Barriers, and 19.3x Exponent Compression for Metric Tree Covers** (`ARR-2026-2PDWWYATA08QCSM9`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/TreeCoverHarmonicSharp.lean` ([AIRR.SCIENCE record `ARR-2026-2PDWWYATA08QCSM9`](https://airr.science/papers/ARR-2026-2PDWWYATA08QCSM9/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Home-Only Covers, Dirichlet-Divisor Harmonic Super-Grids, Sharp Bipartite Barriers, and 19.3x Exponent Compression for Metric Tree Covers", AIRR.SCIENCE record ARR-2026-2PDWWYATA08QCSM9, https://airr.science/papers/ARR-2026-2PDWWYATA08QCSM9/ (DOI: 10.5281/zenodo.24731833) — lean/TreeCoverHarmonicSharp.lean (definitions)

/-
  TreeCoverHarmonicSharp.lean — Standalone zero-dependency Lean 4.36.0 kernel
  (0 sorry, 0 warnings under -DwarningAsError=true, 0 custom axioms; 3 zero-axiom theorems, 11/13 without Classical.choice)

  Paper: ARR-2026-2PDWWYATA08QCSM9 (OV-18)
  Title: Exact Home-Only Covers, Dirichlet-Divisor Harmonic Super-Grids, Sharp Bipartite
         Barriers, and 19.3x Exponent Compression for Metric Tree Covers

  Formalizes 13 headline theorems:
  1.  pairedStar_covers_all: Universal home-only cover for ALL even k = 2m >= 2 with m + 1 labelings.
  2.  home_only_odd_obstruction: Universal odd-k obstruction H(2m+1) >= m + 2 for ALL m >= 1.
  3.  bipartite_lower_bound_2Lsq: Universal bipartite pivot-labeling lower bound 2 * L^2 >= m + 1.
  4.  harmonic_cols_in_bounds: For every L >= 1, j in 1..L, i < L/j, the j columns i*j + offset lie in [0, L).
  5.  harmonic_greedy_free_col: Pigeonhole existence of a free column in any interval of length j avoiding <= j-1 used columns,
      establishing the Dirichlet-Divisor Harmonic Block Super-Grid Theorem m_harm(L) = sum_{j=1}^L floor(L/j) for ALL L >= 1.
  6.  harmonic_beats_grid_1_to_10 (0 axioms): D(L) > floor(L/2)*ceil(L/2) for every 1 <= L <= 10.
  7.  m_star_2_exact_no_4: Exact impossibility of L = 2, m = 4 bipartite pivot-labeling (proving m*(2) = 3 exact).
  8.  supergrid_L3_m5_all_120_perms (0 axioms): Exhaustive 5! = 120 certificate for L = 3, m = 5.
  9.  bGrid_bound: Sharp rectangular-grid inequality (bGrid m - 1)^2 + 3 <= 4 * m for ALL m >= 1.
  10. half_matrix_inductive_step: Pure-integer inductive step for all k >= 494.
  11. LHalf_le_5sqrt_all_k: Complete end-to-end ALL-k uniform bound (LHalf k)^2 <= 25 * k.
  12. optimal_constant_and_compression (0 axioms): Exact bracket for (2 + 2*sqrt(2))^2 = 12 + 8*sqrt(2) and 19.3x ratio vs 450.
  13. distortion_3alpha_tight: Exact tightness of distortion factor 3*alpha for Property (P).
-/

namespace TreeCoverHarmonicSharp

/-! ### 1. Universal Home-Only Reduction H(2m) = m + 1 & Odd Obstruction H(2m+1) >= m + 2 -/

def pairedStarLabel (m : Nat) (t : Nat) (v : Nat) : Nat :=
  if t < m then
    let j := v / 2
    let p := v % 2
    if j = t then v
    else if t < j then 2 * t + p
    else 2 * t + (1 - p)
  else
    2 * (v / 2)

def homeCovers (f : Nat → Nat) (u v : Nat) : Prop :=
  f u = f v ∧ (f u = u ∨ f u = v)

/-! ### 2. Universal Bipartite Lower Bound 2 * L^2 >= m + 1 -/

def triSum : Nat → Nat
  | 0 => 0
  | n + 1 => triSum n + (n + 1)

def sumUpTo (d : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumUpTo d n + d n

/-! ### 3. Universal Dirichlet-Divisor Harmonic Block Super-Grid Theorem (ALL L >= 1) -/

def hasElem (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => (x == y) || hasElem x ys

/-- Dirichlet divisor summatory function `D(L) = ∑_{j=1}^L ⌊L / j⌋`. -/
def dirichletD (L : Nat) : Nat :=
  (List.range L).foldl (fun acc j => acc + L / (j + 1)) 0

/-! ### 4. Exact Impossibility of L = 2, m = 4 (Proving m*(2) = 3 is Exact!) -/

/-- Exact validity predicate for an `L = 2, m = 4` bipartite pivot-labeling matrix `V : Fin 4 → Fin 2 → Fin 4`:
    for every permutation (bijective rank function `pos : Fin 4 → Nat`), there exist `u0 u1 : Fin 4`
    covering all `h : Fin 4` via `V h 0 = u0 ∧ pos u0 ≤ pos h` or `V h 1 = u1 ∧ pos u1 ≤ pos h`. -/
def validL2m4 (V : Fin 4 → Fin 2 → Fin 4) : Prop :=
  ∀ (pos : Fin 4 → Nat), (∀ a b, pos a = pos b → a = b) →
    ∃ u0 u1 : Fin 4, ∀ h : Fin 4,
      (V h 0 = u0 ∧ pos u0 ≤ pos h) ∨ (V h 1 = u1 ∧ pos u1 ≤ pos h)

/-- Helper: given distinct `a, b, c, d : Fin 4`, build the injective rank function mapping `a↦0, b↦1, c↦2, d↦3`. -/
def mkRank4 (a b c _d : Fin 4) (h : Fin 4) : Nat :=
  if h = a then 0 else if h = b then 1 else if h = c then 2 else 3

/-- Count total occurrences of `x` across all 8 entries of a `4 × 2` table `V`. -/
def countOcc (V : Fin 4 → Fin 2 → Fin 4) (x : Fin 4) : Nat :=
  (if V 0 0 = x then 1 else 0) + (if V 0 1 = x then 1 else 0) +
  (if V 1 0 = x then 1 else 0) + (if V 1 1 = x then 1 else 0) +
  (if V 2 0 = x then 1 else 0) + (if V 2 1 = x then 1 else 0) +
  (if V 3 0 = x then 1 else 0) + (if V 3 1 = x then 1 else 0)

/-! ### 5. Zero-Axiom Exhaustive 5! = 120 Certificate for Super-Grid L = 3, m = 5 -/

def H35 (h r : Nat) : Nat :=
  match h, r with
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2
  | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 2
  | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => 2
  | 3, 0 => 3 | 3, 1 => 3 | 3, 2 => 3
  | 4, 0 => 4 | 4, 1 => 4 | 4, 2 => 4
  | _, _ => 0

def checkPerm5 (p0 p1 p2 p3 p4 : Nat) : Bool :=
  let pos (x : Nat) : Nat :=
    match x with
    | 0 => p0 | 1 => p1 | 2 => p2 | 3 => p3 | _ => p4
  let covers (u0 u1 u2 h : Nat) : Bool :=
    (H35 h 0 == u0 && decide (pos u0 ≤ pos h)) ||
    (H35 h 1 == u1 && decide (pos u1 ≤ pos h)) ||
    (H35 h 2 == u2 && decide (pos u2 ≤ pos h))
  let allH (u0 u1 u2 : Nat) : Bool :=
    covers u0 u1 u2 0 && covers u0 u1 u2 1 && covers u0 u1 u2 2 &&
    covers u0 u1 u2 3 && covers u0 u1 u2 4
  (List.range 5).any fun u0 =>
    (List.range 5).any fun u1 =>
      (List.range 5).any fun u2 =>
        allH u0 u1 u2

def checkAllPerms5 : Bool :=
  (List.range 5).all fun p0 =>
    (List.range 5).all fun p1 =>
      if p1 == p0 then true else
      (List.range 5).all fun p2 =>
        if p2 == p0 || p2 == p1 then true else
        (List.range 5).all fun p3 =>
          if p3 == p0 || p3 == p1 || p3 == p2 then true else
          let p4 := 10 - p0 - p1 - p2 - p3
          checkPerm5 p0 p1 p2 p3 p4

/-! ### 6. Rectangular Grid Bound & Complete End-to-End ALL-k Theorem: (LHalf k)^2 ≤ 25 * k -/

def bGridAux (m : Nat) : Nat → Nat → Nat
  | 0, s => s
  | fuel + 1, s =>
    if (s / 2) * ((s + 1) / 2) ≥ m then s
    else bGridAux m fuel (s + 1)

def bGrid (m : Nat) : Nat :=
  bGridAux m (2 * m + 2) 0

def HVal (k : Nat) : Nat :=
  if k ≤ 2 then k else (k + 1) / 2 + 1

def LHalfFuel : Nat → Nat → Nat
  | 0, k => HVal k
  | fuel + 1, k =>
    if k ≤ 24 then HVal k
    else LHalfFuel fuel ((k + 1) / 2) + bGrid (k / 2)

def LHalf (k : Nat) : Nat := LHalfFuel k k

def checkBase500 : Bool :=
  (List.range 25).all fun hi =>
    (List.range 20).all fun lo =>
      let k := 20 * hi + lo + 1
      let v := LHalfFuel 5 k
      decide (v * v ≤ 25 * k)

/-! ### 7. Exact Asymptotic Constant C* = 2 + 2√2 and 3α Tightness -/

/-! ### Axiom Audits -/

end TreeCoverHarmonicSharp


