-- Prove2me | Definitions.hex_2c.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HarmonicValueIntegralPointEqValueOnBiextensionCoStatement
-- name    : Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HarmonicValueIntegralPointEqValueOnBiextensionCoStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T05:33:01.322265+00:00
-- url     : https://prove2.me/theorems/2cc2c1fd-64cb-598b-998e-5182e4f7a475
-- title:
--   Harmonic Value Integral Point Eq Value On Biextension Co Statement
-- statement:
--   Definitions and structural lemmas for Harmonic Value Integral Point Eq Value On Biextension Co Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/HarmonicValueIntegralPointEqValueOnBiextensionCoStatement.lean

import Mathlib
import Definitions.hex_17.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HarmonicValueIntegralPointEqValueOnBiextensionCo
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt


