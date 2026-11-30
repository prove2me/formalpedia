-- Prove2me | Definitions.hex_e9.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ArcDatumPullbackRescaledMatches
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ArcDatumPullbackRescaledMatches
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T11:00:26.623938+00:00
-- url     : https://prove2.me/theorems/e9eb9243-80e6-5d2a-8263-3280aa3e1593
-- title:
--   Arc Datum Pullback Rescaled Matches
-- statement:
--   Definitions and structural lemmas for Arc Datum Pullback Rescaled Matches, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ArcDatumPullbackRescaledMatches.lean

import Mathlib
import Definitions.hex_cd.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsStrict
import Definitions.hex_32.hex_28.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsRingActionOfIsPullDeg
import Definitions.hex_ca.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRootOfIsAlgClosed
import Definitions.hex_8a.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ArcWitPsiOnBasicOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
open GlobalTheory.ModelData
namespace GlobalTheory.RescaleMatch
end GlobalTheory.RescaleMatch


