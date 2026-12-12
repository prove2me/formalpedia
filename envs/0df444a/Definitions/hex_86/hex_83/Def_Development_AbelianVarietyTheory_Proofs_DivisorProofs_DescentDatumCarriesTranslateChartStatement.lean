-- Prove2me | Definitions.hex_86.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescentDatumCarriesTranslateChartStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescentDatumCarriesTranslateChartStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T07:53:19.595922+00:00
-- url     : https://prove2.me/theorems/86835696-3858-581a-b3d5-8a9535d6de20
-- title:
--   Descent Datum Carries Translate Chart Statement
-- statement:
--   Definitions and structural lemmas for Descent Datum Carries Translate Chart Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DescentDatumCarriesTranslateChartStatement.lean

import Mathlib
import Definitions.hex_ab.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescentDatumCarriesTranslateChart
import Definitions.hex_ab.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartSome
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


