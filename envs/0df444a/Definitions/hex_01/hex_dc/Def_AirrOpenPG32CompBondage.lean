-- Prove2me | Definitions.hex_01.hex_dc.Def_AirrOpenPG32CompBondage
-- name    : AirrOpenPG32CompBondage
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-14T06:16:23.386228+00:00
-- url     : https://prove2.me/theorems/01dc2eaa-553b-506d-ae80-19133c412ab2
-- title:
--   Exact Finite-Geometry Definitions for $\overline{I}(\mathrm{PG}(3,2))$ and Edge-Deletion Bondage
-- statement:
--   Exact standalone Lean 4.33.1 definitions for the 30-vertex, 8-regular, 120-edge complementary point-hyperplane incidence graph $\overline{I}(\mathrm{PG}(3,2))$ over $\mathbb{F}_2^4$, arbitrary valid edge cuts $F \subseteq E(\overline{I}(\mathrm{PG}(3,2)))$, bipartite domination after edge deletion, and the predicate `destroysAll6Dom F`.
--
--   **Formalization Note** Open-frontier challenge directly extending AIRR.SCIENCE record [`ARR-2026-4HYGPESHWV8R8BX4`](https://airr.science/papers/ARR-2026-4HYGPESHWV8R8BX4/) (Apache-2.0).
-- source:
--   Lluis Eriksson (2026), AIRR.SCIENCE Open-Frontier extension of ARR-2026-4HYGPESHWV8R8BX4, https://airr.science/papers/ARR-2026-4HYGPESHWV8R8BX4/ (definitions)

namespace AirrOpenPG32CompBondage

/-- Bitwise dot product over F_2^4 for nonzero 4-bit vectors a, b in {1..15}. -/
def dotF2 (a b : Nat) : Bool :=
  let x := a &&& b
  let p := ((x >>> 0) &&& 1) + ((x >>> 1) &&& 1) + ((x >>> 2) &&& 1) + ((x >>> 3) &&& 1)
  (p % 2) == 1

/-- Point-hyperplane incidence in PG(3,2): nonzero vectors p+1, h+1 in F_2^4 are orthogonal. -/
def pg32Inc (p h : Fin 15) : Bool :=
  !(dotF2 (p.val + 1) (h.val + 1))

/-- Bipartite complement of I(PG(3,2)): 30 vertices (15 points + 15 hyperplanes), 8-regular, 120 edges. -/
def pg32Comp (p h : Fin 15) : Bool :=
  dotF2 (p.val + 1) (h.val + 1)

/-- Adjacency in comp(I(PG(3,2))) after deleting an edge list F. -/
def adjAfterDel (F : List (Fin 15 × Fin 15)) (p h : Fin 15) : Bool :=
  pg32Comp p h && !(F.any fun e => e.1 == p && e.2 == h)

/-- A valid edge cut F is a duplicate-free list of actual edges of comp(I(PG(3,2))). -/
def isValidCut (F : List (Fin 15 × Fin 15)) : Prop :=
  F.Nodup ∧ ∀ e ∈ F, pg32Comp e.1 e.2 = true

/-- Exact bipartite domination checker on comp(I(PG(3,2))) \ F for vertex sets A (points) and B (hyperplanes). -/
def dominatesAfterDel (F : List (Fin 15 × Fin 15)) (A B : List (Fin 15)) : Bool :=
  let ptsOk := (List.finRange 15).all fun p =>
    A.any (fun a => a == p) || B.any (fun h => adjAfterDel F p h)
  let hypsOk := (List.finRange 15).all fun h =>
    B.any (fun b => b == h) || A.any (fun p => adjAfterDel F p h)
  ptsOk && hypsOk

/-- Cut F destroys every 6-vertex dominating set of comp(I(PG(3,2))) (strictly increasing gamma from 6 to >= 7). -/
def destroysAll6Dom (F : List (Fin 15 × Fin 15)) : Prop :=
  ∀ A B : List (Fin 15), A.length + B.length ≤ 6 → dominatesAfterDel F A B = false

/-- Degree of point p in comp(I(PG(3,2))). -/
def degPoint (p : Fin 15) : Nat :=
  ((List.finRange 15).filter fun h => pg32Comp p h).length

/-- Degree of hyperplane h in comp(I(PG(3,2))). -/
def degHyp (h : Fin 15) : Nat :=
  ((List.finRange 15).filter fun p => pg32Comp p h).length

/-- Explicit 15-edge flag-isolating cut around the edge (0_A, 0_B) of comp(I(PG(3,2))). -/
def flagCut15 : List (Fin 15 × Fin 15) :=
  let p0 : Fin 15 := ⟨0, by decide⟩
  let h0 : Fin 15 := ⟨0, by decide⟩
  let fromP0 := ((List.finRange 15).filter fun h => pg32Comp p0 h).map fun h => (p0, h)
  let fromH0 := ((List.finRange 15).filter fun p => pg32Comp p h0 && p != p0).map fun p => (p, h0)
  fromP0 ++ fromH0

end AirrOpenPG32CompBondage


