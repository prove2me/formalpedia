-- Prove2me | Definitions.hex_01.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictProperSectionsBijectiveToFibreOpen
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictProperSectionsBijectiveToFibreOpen
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:37:37.179525+00:00
-- url     : https://prove2.me/theorems/01169b58-b031-5920-9dae-6aadfe5c1dea
-- title:
--   Restrict Proper Sections Bijective To Fibre Open
-- statement:
--   Definitions and structural lemmas for Restrict Proper Sections Bijective To Fibre Open, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrictProperSectionsBijectiveToFibreOpen.lean

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
namespace GlobalTheory
end GlobalTheory


