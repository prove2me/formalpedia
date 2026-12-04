-- Prove2me | Definitions.hex_50.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeIsogenyGeneratorRatioLeTraceTerms
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeIsogenyGeneratorRatioLeTraceTerms
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T04:21:41.395508+00:00
-- url     : https://prove2.me/theorems/50c4f73c-0fea-5621-9f21-12e405e2a5ab
-- title:
--   Hecke Isogeny Generator Ratio Le Trace Terms
-- statement:
--   Definitions and structural lemmas for Hecke Isogeny Generator Ratio Le Trace Terms, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HeckeIsogenyGeneratorRatioLeTraceTerms.lean

import Mathlib
import Definitions.hex_d2.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PeriodicThetaNormMeanFactorLeStatement
import Definitions.hex_b7.hex_66.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeIsogenyGeneratorRatioPointwiseBoundStatement
import Definitions.hex_83.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsCan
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
open scoped Matrix
open GlobalTheory.HkFam (admitted)
namespace GlobalTheory.HeckeEx
end GlobalTheory.HeckeEx


