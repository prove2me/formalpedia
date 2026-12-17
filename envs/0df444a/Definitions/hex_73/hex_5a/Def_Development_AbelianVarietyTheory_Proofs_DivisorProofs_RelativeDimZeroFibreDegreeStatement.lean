-- Prove2me | Definitions.hex_73.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativeDimZeroFibreDegreeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativeDimZeroFibreDegreeStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T18:21:33.076372+00:00
-- url     : https://prove2.me/theorems/735a8195-9b14-541a-bd10-38ad7e8b2531
-- title:
--   Relative Dim Zero Fibre Degree Statement
-- statement:
--   Definitions and structural lemmas for Relative Dim Zero Fibre Degree Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelativeDimZeroFibreDegreeStatement.lean

import Mathlib
import Definitions.hex_b9.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativeDimZeroFibreDegree
import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.Twist


