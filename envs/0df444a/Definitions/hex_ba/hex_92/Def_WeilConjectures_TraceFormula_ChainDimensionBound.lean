-- Prove2me | Definitions.hex_ba.hex_92.Def_WeilConjectures_TraceFormula_ChainDimensionBound
-- name    : WeilConjectures_TraceFormula_ChainDimensionBound
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-28T15:48:33.563862+00:00
-- url     : https://prove2.me/theorems/ba92b4eb-a2d2-5698-bbdf-5f72fdb9ced0
-- title:
--   Dimension bound for a subset of a topological space by lengths of chains of irreducible closed subsets
-- statement:
--   Let $X$ be a topological space, $Z\subseteq X$ and $d\in\mathbb N$. `DimLT Z d` means that every strictly increasing chain of irreducible closed subsets of $X$ whose last member is contained in $Z$ has length $<d$; for $Z$ closed this says $\dim Z<d$.
-- source:
--   Auxiliary statement of this formalization (standard topology, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Topology.KrullDimension
import Mathlib.Topology.NoetherianSpace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Dimension bound for a subset of a topological space by lengths of chains of irreducible closed subsets -/

open TopologicalSpace Order

namespace WeilConjectures.TraceFormula.NoetherProj

variable {X : Type*} [TopologicalSpace X]

/-- Every chain of irreducible closed subsets of `X` ending inside `Z` has length `< d` (for closed `Z`, `dim Z < d`). -/
def DimLT (Z : Set X) (d : ℕ) : Prop :=
  ∀ p : LTSeries (IrreducibleCloseds X), (p.last : Set X) ⊆ Z → p.length < d

end WeilConjectures.TraceFormula.NoetherProj


