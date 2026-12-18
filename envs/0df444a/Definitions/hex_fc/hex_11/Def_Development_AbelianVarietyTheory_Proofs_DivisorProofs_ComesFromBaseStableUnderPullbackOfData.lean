-- Prove2me | Definitions.hex_fc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComesFromBaseStableUnderPullbackOfData
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComesFromBaseStableUnderPullbackOfData
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T01:00:45.240166+00:00
-- url     : https://prove2.me/theorems/fc113b76-6dac-5660-bfff-6a43da0ad149
-- title:
--   Comes From Base Stable Under Pullback Of Data
-- statement:
--   Definitions and structural lemmas for Comes From Base Stable Under Pullback Of Data, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComesFromBaseStableUnderPullbackOfData.lean

import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_7e.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullDegUniqueAndComp
import Definitions.hex_3f.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TraceFormTwistIsoOfPullback
import Definitions.hex_ad.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OverPullbackMapLeftCompPullbackFstScheme
import Definitions.hex_47.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPullDegWholeSpectrumStatement
import Definitions.hex_d8.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPullDegCompOfFirstTopStatement
import Definitions.hex_2d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPullDegRescaleBothSidesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.UCanon.DivFromPull
end GlobalTheory.UCanon.DivFromPull


