-- Prove2me | Definitions.hex_73.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTransportedGeneratorDescendBijectiveAppStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTransportedGeneratorDescendBijectiveAppStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:14:15.011671+00:00
-- url     : https://prove2.me/theorems/73a41a97-4933-5b75-a203-4855d74f1948
-- title:
--   Exists Transported Generator Descend Bijective App Statement
-- statement:
--   Definitions and structural lemmas for Exists Transported Generator Descend Bijective App Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTransportedGeneratorDescendBijectiveAppStatement.lean

import Mathlib
import Definitions.hex_36.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTransportedGeneratorDescendBijectiveApp
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_3a.hex_81.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIntegralOfTorsion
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


