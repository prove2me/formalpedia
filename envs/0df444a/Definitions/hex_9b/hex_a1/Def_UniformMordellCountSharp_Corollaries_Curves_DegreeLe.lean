-- Prove2me | Definitions.hex_9b.hex_a1.Def_UniformMordellCountSharp_Corollaries_Curves_DegreeLe
-- name    : UniformMordellCountSharp_Corollaries_Curves_DegreeLe
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:40:10.466543+00:00
-- url     : https://prove2.me/theorems/9ba1fa93-e7c0-5eac-a936-d4a640b05362
-- title:
--   Bounded degree of a bivariate polynomial
-- statement:
--   A predicate saying a polynomial in two variables has total degree in $y$ and all coefficient degrees at most $n$.
-- source:
--   alpo.ge/statements_only, UniformMordellCountSharp.lean:35

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace UniformMordellCountSharp
noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField
section Defs
variable (k K : Type) [Field k] [Field K] [Algebra k K]
variable {k K}

def DegreeLe (G : k[X][X]) (n : ℕ) : Prop := G.natDegree ≤ n ∧ ∀ i, (G.coeff i).natDegree ≤ n


