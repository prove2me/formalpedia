-- Prove2me | Definitions.hex_4e.hex_9b.Def_HeightConjecture_Arithmetic_AbelianHeights_Semiabelian_IsTorus
-- name    : HeightConjecture_Arithmetic_AbelianHeights_Semiabelian_IsTorus
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:24.837394+00:00
-- url     : https://prove2.me/theorems/4e9b814e-2e7e-5233-a534-e8902596d032
-- title:
--   Torus over a field
-- statement:
--   A predicate on a group scheme over a field $k$ that holds when, after base change to the algebraic closure, it is isomorphic to a split torus of some rank.
-- source:
--   alpo.ge/statements_only, HeightConjecture.lean:260

import Mathlib
import Definitions.hex_94.hex_6a.Def_HeightConjecture_Arithmetic_AbelianHeights_Semiabelian_baseChange
import Definitions.hex_4b.hex_b4.Def_HeightConjecture_Arithmetic_AbelianHeights_Semiabelian_splitTorus

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace HeightConjecture
noncomputable section
namespace Arithmetic.AbelianHeights.Semiabelian
open CategoryTheory AlgebraicGeometry Limits MonObj CartesianMonoidalCategory NumberField IsDedekindDomain
open Module
variable {k : Type} [Field k]

def IsTorus (T : GroupScheme k) : Prop :=
  ∃ r, Nonempty (baseChange (algebraMap k (AlgebraicClosure k)) T ≅ splitTorus _ r)


