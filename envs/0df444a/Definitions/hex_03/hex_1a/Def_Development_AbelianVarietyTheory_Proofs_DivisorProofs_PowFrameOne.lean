-- Prove2me | Definitions.hex_03.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowFrameOne
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowFrameOne
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T21:27:24.301869+00:00
-- url     : https://prove2.me/theorems/031ad16d-c329-5526-94bd-8ed9297c9aaf
-- title:
--   Pow Frame One
-- statement:
--   Definitions and structural lemmas for Pow Frame One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowFrameOne.lean

import Mathlib
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_8c.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulOfValLe
import Definitions.hex_4d.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsRootStalk
import Definitions.hex_a2.hex_25.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValueAtOrigin
import Definitions.hex_12.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPrimGenerator
import Definitions.hex_7f.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTorsionIdentificationWithPairing
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZH
open scoped CategoryTheory.Obj
open Classical
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.ThetaDvr.Scale
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.TorusExt GlobalTheory.ZH.TestVal
end GlobalTheory.ThetaDvr.Scale
end


