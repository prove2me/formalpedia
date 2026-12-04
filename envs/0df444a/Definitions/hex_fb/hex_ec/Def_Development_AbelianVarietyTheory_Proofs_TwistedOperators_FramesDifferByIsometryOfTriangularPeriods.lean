-- Prove2me | Definitions.hex_fb.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FramesDifferByIsometryOfTriangularPeriods
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_FramesDifferByIsometryOfTriangularPeriods
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T23:26:31.758451+00:00
-- url     : https://prove2.me/theorems/fbec55d6-f597-545a-bba0-8bfbb94229b3
-- title:
--   Frames Differ By Isometry Of Triangular Periods
-- statement:
--   Definitions and structural lemmas for Frames Differ By Isometry Of Triangular Periods, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FramesDifferByIsometryOfTriangularPeriods.lean

import Mathlib
import Definitions.hex_83.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsCan
import Definitions.hex_df.hex_39.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FramesDifferByIsometryAndTriangularOfPeriods
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory.HeckeEx
open GlobalTheory.Dict (castFr)
open GlobalTheory.FrameNorm (IsUnitFr)
open scoped Matrix ComplexConjugate
noncomputable section
namespace GlobalTheory.PeriodBorelQ
open GlobalTheory.FramePeriod GlobalTheory.PeriodBorel
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
end GlobalTheory.PeriodBorelQ


