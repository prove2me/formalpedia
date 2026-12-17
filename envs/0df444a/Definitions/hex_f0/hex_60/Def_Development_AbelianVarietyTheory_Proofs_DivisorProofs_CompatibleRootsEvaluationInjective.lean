-- Prove2me | Definitions.hex_f0.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompatibleRootsEvaluationInjective
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompatibleRootsEvaluationInjective
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T11:13:32.065031+00:00
-- url     : https://prove2.me/theorems/f060ed53-fb07-5d6e-ac4a-f2d6f72a168a
-- title:
--   Compatible Roots Evaluation Injective
-- statement:
--   Definitions and structural lemmas for Compatible Roots Evaluation Injective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompatibleRootsEvaluationInjective.lean

import Mathlib
import Definitions.hex_4f.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHolomorphicSectionOfAnalytic
import Definitions.hex_87.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen


