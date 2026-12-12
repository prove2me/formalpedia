-- Prove2me | Definitions.hex_a2.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisActsTransitivelyFibresFlatBaseChange
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisActsTransitivelyFibresFlatBaseChange
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:18:10.973209+00:00
-- url     : https://prove2.me/theorems/a2239da1-8508-5889-9655-b551a5fa4b0c
-- title:
--   Galois Acts Transitively Fibres Flat Base Change
-- statement:
--   Definitions and structural lemmas for Galois Acts Transitively Fibres Flat Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaloisActsTransitivelyFibresFlatBaseChange.lean

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_45.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisTransitiveOnFibresFlatBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
namespace GlobalTheory.Mum.GalFibre
end GlobalTheory.Mum.GalFibre


