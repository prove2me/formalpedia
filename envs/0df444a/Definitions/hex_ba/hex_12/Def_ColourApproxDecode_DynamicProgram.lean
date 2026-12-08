-- Prove2me | Definitions.hex_ba.hex_12.Def_ColourApproxDecode_DynamicProgram
-- name    : ColourApproxDecode_DynamicProgram
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:16:24.523041+00:00
-- url     : https://prove2.me/theorems/ba126bf8-deda-5d76-bcac-a9721ba9781e
-- title:
--   The dynamic program of Section 4 over the rhombus-tree and its configuration count
-- statement:
--   For every rhombus $R$ of the rhombus-tree and every **boundary configuration** of $R$ (the subset present among the portal errors of $R$'s level having a node in $R$; empty for $R_0$) the program computes a minimum weight set of errors inside $R$ which, with the boundary configuration, explains the syndrome at every node of $R$. For a tile it exhausts all subsets of the eighteen faces inside the tile; for a larger rhombus it exhausts the **interior boundary configurations** (subsets of the portal errors of the children's level meeting $R$ that are not boundary errors of $R$'s level), solves the four children with the induced boundary configurations, joins, and keeps the lightest. Both universes consist of faces with all nodes in $R_0$. The output is the value at $R_0$ with the empty configuration; a syndrome with a defect outside $R_0$ is rejected (no output). Ties are broken by an arbitrary choice.
--
--   The running time is measured, as in the paper (pp. 7-8), by the number of configurations examined: (boundary configurations) × (interior subsets) per tile, and (boundary configurations) × (interior boundary configurations) per larger rhombus, summed over the tree. A **candidate** of Lemma 3 is an $M$-portal respecting error-set whose faces lie inside $R_0$ and which generates the given syndrome.
-- source:
--   Mark Walters, Approximately Decoding the Colour Code, arXiv:2606.18035v1, Section 4 (pp. 7-8), Lemma 3 (p. 5)

import Mathlib
import Definitions.hex_7d.hex_18.Def_ColourApproxDecode_RhombusTree

set_option autoImplicit false

/-!
# The dynamic program of Section 4 and its configuration count

Mark Walters, *Approximately Decoding the Colour Code*, arXiv:2606.18035v1, Section 4
(pp. 7-8) and Lemma 3 (p. 5).

**Formalization Note.**
* For every rhombus `R` of the rhombus-tree and every boundary configuration of `R` (a set `B` of
  portal errors of `R`'s level having a node in `R`: the errors joining `R` to its neighbours that
  are present; `R₀` has none), the program computes a minimum weight set of errors inside `R`
  that, together with `B`, explains the syndrome at every node of `R`.
  * A tile (depth `ℓ - 1`): exhaust over all subsets of the faces with all three nodes in the tile
    (eighteen of them).
  * A larger rhombus: exhaust over the interior boundary configurations, the subsets `C` of the
    portal errors of the children's level that have a node in `R` and are not boundary errors of
    `R`'s level (Lemma 7's set); for each, solve the four children with their boundary
    configurations `(B ∪ C) ∩ (portal errors of the child)` and join; keep the lightest.
  Both universes consist of faces with all nodes in `R₀` (the program searches inside `R₀`).
  The whole answer is the value at `R₀` with the empty boundary configuration; a syndrome with a
  defect outside `R₀` is rejected (`none`). Ties are broken by
  an arbitrary (classical) choice of a minimizer; caching changes no value and is not modelled.
* "Takes time" is the paper's own unit (p. 7: "this takes time `2^18`"; p. 8: "the time … is
  bounded above by the number of possible interior boundary configurations"): one unit per
  (tile, boundary configuration, subset of its interior faces) and per (larger rhombus, boundary
  configuration, interior boundary configuration). `dpCount` is that number.
* The recursion runs on `k`, the number of levels below the rhombus (`k = 0`: a tile); the depth is
  `ℓ - 1 - k`.
-/

noncomputable section

namespace ColourApproxDecode

open Finset

/-- The face `t` has all its nodes in `R₀`. -/
def InsideR0 (ℓ : ℕ) (o : ℤ × ℤ) (t : Tri) : Prop := ∀ p ∈ verts t, InR0 ℓ o p

open Classical in
/-- The boundary configurations' universe of the depth-`n` rhombus at `(a, b)`: the portal errors
of its level (`n - 1`) having a node in it and all their nodes in `R₀` (Lemma 6's set, inside `R₀`).
Empty for `R₀` (`n = 0`). -/
noncomputable def portalBoundary (ℓ : ℕ) (o : ℤ × ℤ) (M n : ℕ) (a b : ℤ) : Finset Tri :=
  if n = 0 then ∅ else
    (trisMeeting (rhombusNodes ℓ o n a b)).filter
      (fun t => InsideR0 ℓ o t ∧ IsPortalErr ℓ o M (n - 1) t)

open Classical in
/-- The interior boundary of the depth-`n` rhombus at `(a, b)` (Lemma 7's set, inside `R₀`): the
portal errors of its children's level (`n`) having a node in it and all their nodes in `R₀` that are
not boundary errors of its own level. -/
noncomputable def interiorPortal (ℓ : ℕ) (o : ℤ × ℤ) (M n : ℕ) (a b : ℤ) : Finset Tri :=
  (trisMeeting (rhombusNodes ℓ o n a b)).filter
    (fun t => InsideR0 ℓ o t ∧ IsPortalErr ℓ o M n t ∧ ¬ IsBoundaryAtDepth ℓ o n t)

open Classical in
/-- The faces with all three nodes in the tile at position `(a, b)` (depth `ℓ - 1`). -/
noncomputable def tileInterior (ℓ : ℕ) (o : ℤ × ℤ) (a b : ℤ) : Finset Tri :=
  (trisMeeting (rhombusNodes ℓ o (ℓ - 1) a b)).filter
    (fun t => ∀ p ∈ verts t, p ∈ rhombusNodes ℓ o (ℓ - 1) a b)

/-- The error-set `F` explains the syndrome `S` inside the node set `R`. -/
def Explains (R : Finset Node) (F : Finset Tri) (S : Finset Node) : Prop :=
  ∀ p ∈ R, (p ∈ syndrome F ↔ p ∈ S)

open Classical in
/-- A minimum-cardinality member of a family of error-sets (`none` if the family is empty). -/
noncomputable def pickMin (C : Finset (Finset Tri)) : Option (Finset Tri) :=
  if h : C.Nonempty then some (Classical.choose (C.exists_min_image Finset.card h)) else none

open Classical in
/-- The Section 4 recursion. `dpSolveAux ℓ o M S k a b B` is a minimum weight set of errors inside
the rhombus at position `(a, b)` with `k` levels below it (depth `ℓ - 1 - k`) that, together with
the boundary configuration `B`, explains `S` inside the rhombus, built from portal errors of the
deeper levels only; `none` if there is none. -/
noncomputable def dpSolveAux (ℓ : ℕ) (o : ℤ × ℤ) (M : ℕ) (S : Finset Node) :
    ℕ → ℤ → ℤ → Finset Tri → Option (Finset Tri)
  | 0, a, b, B =>
      pickMin ((tileInterior ℓ o a b).powerset.filter
        (fun I => Explains (rhombusNodes ℓ o (ℓ - 1) a b) (B ∪ I) S))
  | k + 1, a, b, B =>
      pickMin (((interiorPortal ℓ o M (ℓ - 2 - k) a b).powerset.filter (fun C =>
          ∀ xy : Fin 2 × Fin 2,
            (dpSolveAux ℓ o M S k (2 * a + ((xy.1 : ℕ) : ℤ)) (2 * b + ((xy.2 : ℕ) : ℤ))
              ((B ∪ C) ∩ portalBoundary ℓ o M (ℓ - 1 - k) (2 * a + ((xy.1 : ℕ) : ℤ)) (2 * b + ((xy.2 : ℕ) : ℤ)))).isSome)).image
        (fun C => C ∪ (univ : Finset (Fin 2 × Fin 2)).biUnion (fun xy =>
          (dpSolveAux ℓ o M S k (2 * a + ((xy.1 : ℕ) : ℤ)) (2 * b + ((xy.2 : ℕ) : ℤ))
            ((B ∪ C) ∩ portalBoundary ℓ o M (ℓ - 1 - k) (2 * a + ((xy.1 : ℕ) : ℤ)) (2 * b + ((xy.2 : ℕ) : ℤ)))).getD ∅)))

open Classical in
/-- The output of the dynamic program of Section 4 for `R₀` (offset `o`, `L = 2^ℓ`), the parameter
`M` and the syndrome `S`; `none` when `S` has a defect outside `R₀` (no error-set inside `R₀`
generates it). -/
noncomputable def dpSolve (ℓ : ℕ) (o : ℤ × ℤ) (M : ℕ) (S : Finset Node) : Option (Finset Tri) :=
  if ∀ p ∈ S, InR0 ℓ o p then dpSolveAux ℓ o M S (ℓ - 1) 0 0 ∅ else none

/-- The number of configurations the recursion examines below the rhombus at `(a, b)` with `k`
levels below it: for a tile, (boundary configurations) × (subsets of its interior faces); for a
larger rhombus, (boundary configurations) × (interior boundary configurations), plus the counts of
its four children. -/
noncomputable def dpCountAux (ℓ : ℕ) (o : ℤ × ℤ) (M : ℕ) : ℕ → ℤ → ℤ → ℕ
  | 0, a, b =>
      2 ^ (portalBoundary ℓ o M (ℓ - 1) a b).card * 2 ^ (tileInterior ℓ o a b).card
  | k + 1, a, b =>
      2 ^ (portalBoundary ℓ o M (ℓ - 2 - k) a b).card *
          2 ^ (interiorPortal ℓ o M (ℓ - 2 - k) a b).card +
        ∑ xy : Fin 2 × Fin 2, dpCountAux ℓ o M k (2 * a + ((xy.1 : ℕ) : ℤ)) (2 * b + ((xy.2 : ℕ) : ℤ))

/-- The running time of the dynamic program in the paper's unit: the total number of
configurations examined over the whole rhombus-tree. -/
noncomputable def dpCount (ℓ : ℕ) (o : ℤ × ℤ) (M : ℕ) : ℕ := dpCountAux ℓ o M (ℓ - 1) 0 0

/-- `E` is a candidate of Lemma 3: an `M`-portal respecting error-set inside `R₀` generating `S`. -/
def IsPortalFeasible (ℓ : ℕ) (o : ℤ × ℤ) (M : ℕ) (S : Finset Node) (E : Finset Tri) : Prop :=
  (∀ t ∈ E, InsideR0 ℓ o t) ∧ IsPortalRespecting ℓ o M E ∧ syndrome E = S

end ColourApproxDecode

end


