-- Prove2me | Definitions.hex_f1.hex_89.Def_FrictionAuction_SubmodularPolyhedron
-- name    : FrictionAuction_SubmodularPolyhedron
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:26:21.112347+00:00
-- url     : https://prove2.me/theorems/f189267d-5fcd-5c02-b527-1caa0f0bd211
-- title:
--   Submodular polyhedra and exchange capacities (Appendix B.1)
-- statement:
--   For a submodular $\rho:2^E\to\mathbb Z$ with $\rho(\emptyset)=0$ (not necessarily monotone): $P(\rho)=\{x\in\mathbb Z^E:x(S)\le\rho(S)\ \forall S\}$, $B(\rho)=\{x\in P(\rho):x(E)=\rho(E)\}$, and $\chi_f$ for $f\in E\cup\{0\}$ with $\chi_0=0$.
--
--   **Formalization Note** The index $0$ is `none : Option E`.
-- source:
--   Oki and Sato, Ascending Auctions for Combinatorial Markets with Frictions: A Unified Framework via Discrete Convex Analysis, arXiv:2604.10563v3, Appendix B.1, p. 32

import Mathlib
import Definitions.hex_e9.hex_f5.Def_FrictionAuction_Polymatroid
import Definitions.hex_80.hex_8f.Def_DiscreteConvex_MConvexFunctions_CharVec

namespace FrictionAuction

/-!
# Submodular polyhedra and exchange / saturation capacities

Oki and Sato, arXiv:2604.10563v3, Appendix B.1 (p. 32).

**Formalization Note.**
* `ρ : 2^E → ℤ` is submodular (`ρ(S ∪ T) + ρ(S ∩ T) ≤ ρ(S) + ρ(T)`) with `ρ(∅) = 0`, not
  necessarily monotone. `subPoly ρ = P(ρ) = {x ∈ ℤ^E : x(S) ≤ ρ(S) ∀ S}` (integer points, no sign
  constraint) and `subBase ρ = B(ρ) = {x ∈ P(ρ) : x(E) = ρ(E)}`.
* The index `f ∈ (E ∖ {e}) ∪ {0}` is an `Option E` (`none` is the paper's `0`), with
  `χ_0 = 0` (`optChi none = 0`).
-/

open Finset

/-- Submodularity of a set function. -/
def IsSubmodular {E : Type} [DecidableEq E] (ρ : Finset E → ℤ) : Prop :=
  ∀ S T : Finset E, ρ (S ∪ T) + ρ (S ∩ T) ≤ ρ S + ρ T

/-- The submodular polyhedron `P(ρ) = {x ∈ ℤ^E : x(S) ≤ ρ(S) for all S ⊆ E}` (p. 32). -/
def subPoly {E : Type} (ρ : Finset E → ℤ) : Set (E → ℤ) :=
  {x | ∀ S : Finset E, setSum x S ≤ ρ S}

/-- The base polyhedron `B(ρ) = {x ∈ P(ρ) : x(E) = ρ(E)}` (p. 32). -/
def subBase {E : Type} [Fintype E] (ρ : Finset E → ℤ) : Set (E → ℤ) :=
  {x | x ∈ subPoly ρ ∧ setSum x Finset.univ = ρ Finset.univ}

/-- `χ_f` for `f ∈ E ∪ {0}`, with `χ_0 = 0` (p. 5). -/
def optChi {E : Type} [DecidableEq E] : Option E → E → ℤ
  | none => fun _ => 0
  | some k => DiscreteConvex.MConvexFunctions.CharVec k

end FrictionAuction


