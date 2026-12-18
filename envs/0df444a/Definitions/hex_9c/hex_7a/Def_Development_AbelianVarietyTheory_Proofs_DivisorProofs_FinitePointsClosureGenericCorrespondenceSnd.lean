-- Prove2me | Definitions.hex_9c.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePointsClosureGenericCorrespondenceSnd
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePointsClosureGenericCorrespondenceSnd
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T07:40:54.385846+00:00
-- url     : https://prove2.me/theorems/9c7aa016-1349-5922-bd49-521211479f75
-- title:
--   Finite Points Closure Generic Correspondence Snd
-- statement:
--   Definitions and structural lemmas for Finite Points Closure Generic Correspondence Snd, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinitePointsClosureGenericCorrespondenceSnd.lean

import Mathlib
import Definitions.hex_90.hex_80.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsTjCorrDiagModel
import Definitions.hex_e3.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsSeparatedOfIsQProjOver
import Definitions.hex_e3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDvrLimitsCorrespondenceFiniteSndStatement
import Definitions.hex_ea.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPIsogenyAtClosedPointOfDvrLimitStatement
import Definitions.hex_8e.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePIsogenySourcesAtCharPPointStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.ES


