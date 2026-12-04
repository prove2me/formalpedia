-- Prove2me | Definitions.hex_17.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeIsogenyAppellHumbertFramePullEqTransitionMuStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeIsogenyAppellHumbertFramePullEqTransitionMuStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T02:07:44.53492+00:00
-- url     : https://prove2.me/theorems/17d4e02c-86be-59e3-8cef-83de284738ad
-- title:
--   Hecke Isogeny Appell Humbert Frame Pull Eq Transition Mu Statement
-- statement:
--   Definitions and structural lemmas for Hecke Isogeny Appell Humbert Frame Pull Eq Transition Mu Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HeckeIsogenyAppellHumbertFramePullEqTransitionMuStatement.lean

import Mathlib
import Definitions.hex_8b.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeIsogenyAppellHumbertFramePullEqTransitionMu
import Mathlib
import Definitions.hex_83.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsCan
import Definitions.hex_6d.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AbsGeneratorRatioEqOneOfUnitFrameMove
import Definitions.hex_62.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeIsogenyLiftsToLatticeMapScalingForms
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


