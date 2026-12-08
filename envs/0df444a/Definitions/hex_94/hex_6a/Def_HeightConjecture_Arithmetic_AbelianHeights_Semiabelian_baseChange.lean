-- Prove2me | Definitions.hex_94.hex_6a.Def_HeightConjecture_Arithmetic_AbelianHeights_Semiabelian_baseChange
-- name    : HeightConjecture_Arithmetic_AbelianHeights_Semiabelian_baseChange
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:39:36.987174+00:00
-- url     : https://prove2.me/theorems/946ae917-e9b5-568a-89cf-51d492269d41
-- title:
--   Base change of a group scheme
-- statement:
--   Transports a group scheme over $R$ to one over $S$ along a ring homomorphism, by pulling back along the induced map of spectra.
-- source:
--   alpo.ge/statements_only, HeightConjecture.lean:252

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

abbrev baseChange {R S : Type} [CommRing R] [CommRing S] (e : R →+* S) (G : GroupScheme R) : GroupScheme S :=
  (Over.pullback (Spec.map (CommRingCat.ofHom e))).mapGrp.obj G


