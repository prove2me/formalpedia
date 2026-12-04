-- Prove2me | Definitions.hex_f3.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieConditionOfComplexExpIntertwinesAction
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieConditionOfComplexExpIntertwinesAction
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T01:27:22.137847+00:00
-- url     : https://prove2.me/theorems/f3f114f6-6f3a-59e2-8ec8-d440f0a6cb09
-- title:
--   Lie Condition Of Complex Exp Intertwines Action
-- statement:
--   Definitions and structural lemmas for Lie Condition Of Complex Exp Intertwines Action, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieConditionOfComplexExpIntertwinesAction.lean

import Mathlib
import Definitions.hex_73.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Uniformised
import Definitions.hex_28.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTangentCoordsBaseChangeSmoothCommGroupStatement
import Definitions.hex_1a.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieMultIffFinrankCommonEigenspaceCoords
import Definitions.hex_a3.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValSpMapComp
import Definitions.hex_91.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieRepresentationSpectralProjectorsStatement
import Definitions.hex_9d.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeSpecDecomp
import Definitions.hex_74.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TanScalDecomp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix
open GlobalTheory.UPel.HT


