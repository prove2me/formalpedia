-- Prove2me | Definitions.hex_fc.hex_40.Def_Common_OptimalSubvarieties_spanOver
-- name    : Common_OptimalSubvarieties_spanOver
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:40:09.099158+00:00
-- url     : https://prove2.me/theorems/fc40fb99-3083-5e9d-a49e-fa4eda4c4063
-- title:
--   Span over a field of rational vectors
-- statement:
--   The $K$-linear span of a set of rational vectors viewed in a vector space over a field $K$.
-- source:
--   alpo.ge/statements_only, ZilberPinkConjecture.lean:157 (identical copy shared by ZilberPinkConjecture.lean, ZilberPinkHeights.lean)

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace Common
namespace OptimalSubvarieties
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def spanOver (K : Type) [Field K] {ι : Type} (B : Set (ι → ℚ)) : Submodule K (ι → K) :=
  Submodule.span K ((fun b i => (b i : K)) '' B)


