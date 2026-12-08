-- Prove2me | Definitions.hex_4b.hex_b4.Def_HeightConjecture_Arithmetic_AbelianHeights_Semiabelian_splitTorus
-- name    : HeightConjecture_Arithmetic_AbelianHeights_Semiabelian_splitTorus
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:39:32.033929+00:00
-- url     : https://prove2.me/theorems/4bb464a5-5b60-5722-be4a-036df4c2978e
-- title:
--   Split torus of rank r
-- statement:
--   The group scheme over $R$ given by the spectrum of the group algebra of $\mathbb{Z}^r$.
-- source:
--   alpo.ge/statements_only, HeightConjecture.lean:255

import Mathlib
import Definitions.hex_47.hex_2e.Def_HeightConjecture_Arithmetic_AbelianHeights_Semiabelian_GroupScheme

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace HeightConjecture
noncomputable section
namespace Arithmetic.AbelianHeights.Semiabelian
open CategoryTheory AlgebraicGeometry Limits MonObj CartesianMonoidalCategory NumberField IsDedekindDomain
open Module

def splitTorus (R : Type) [CommRing R] (r : ℕ) : GroupScheme R :=
  .mk ((Spec (.of (AddMonoidAlgebra R (Fin r → ℤ)))).asOver (Spec (.of R)))


