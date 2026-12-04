-- Prove2me | Definitions.hex_b7.hex_66.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeIsogenyGeneratorRatioPointwiseBoundStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeIsogenyGeneratorRatioPointwiseBoundStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T03:39:58.037915+00:00
-- url     : https://prove2.me/theorems/b766080b-fb78-5c7c-b3e4-843f976bf5de
-- title:
--   Hecke Isogeny Generator Ratio Pointwise Bound Statement
-- statement:
--   Definitions and structural lemmas for Hecke Isogeny Generator Ratio Pointwise Bound Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HeckeIsogenyGeneratorRatioPointwiseBoundStatement.lean

import Mathlib
import Definitions.hex_19.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeIsogenyGeneratorRatioPointwiseBound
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


