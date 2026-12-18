-- Prove2me | Definitions.hex_35.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenericEndomorphismMumfordRingAction
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenericEndomorphismMumfordRingAction
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T03:33:50.665601+00:00
-- url     : https://prove2.me/theorems/355a69fe-f3d1-552b-85d7-07f5a5b6e446
-- title:
--   Exists Generic Endomorphism Mumford Ring Action
-- statement:
--   Definitions and structural lemmas for Exists Generic Endomorphism Mumford Ring Action, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGenericEndomorphismMumfordRingAction.lean

import Mathlib
import Definitions.hex_3a.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusEndOfPadd
import Definitions.hex_f6.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenericOfFormal
import Definitions.hex_1d.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EndDataSymmAndOfOAct
import Definitions.hex_62.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdjointEndomorphismsActionUniformisedThickStatement
import Definitions.hex_cd.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordFormalEndomorphismAlgebraicStatement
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


