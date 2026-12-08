-- Prove2me | Definitions.hex_47.hex_2e.Def_HeightConjecture_Arithmetic_AbelianHeights_Semiabelian_GroupScheme
-- name    : HeightConjecture_Arithmetic_AbelianHeights_Semiabelian_GroupScheme
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:27.370331+00:00
-- url     : https://prove2.me/theorems/472ebbc7-a2c1-5e58-8023-40eea3729614
-- title:
--   Group schemes over a ring
-- statement:
--   The type of group objects in schemes over the spectrum of a commutative ring $R$.
-- source:
--   alpo.ge/statements_only, HeightConjecture.lean:250

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace HeightConjecture
noncomputable section
namespace Arithmetic.AbelianHeights.Semiabelian
open CategoryTheory AlgebraicGeometry Limits MonObj CartesianMonoidalCategory NumberField IsDedekindDomain
open Module

abbrev GroupScheme (R : Type) [CommRing R] : Type 1 := Grp (Over (Spec (.of R)))


