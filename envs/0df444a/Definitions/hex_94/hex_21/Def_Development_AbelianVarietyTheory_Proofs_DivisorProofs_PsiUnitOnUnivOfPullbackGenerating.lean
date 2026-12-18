-- Prove2me | Definitions.hex_94.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiUnitOnUnivOfPullbackGenerating
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiUnitOnUnivOfPullbackGenerating
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T00:10:03.642376+00:00
-- url     : https://prove2.me/theorems/94217162-f628-55b8-9f37-5fd480972506
-- title:
--   Psi Unit On Univ Of Pullback Generating
-- statement:
--   Definitions and structural lemmas for Psi Unit On Univ Of Pullback Generating, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PsiUnitOnUnivOfPullbackGenerating.lean

import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_3f.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TraceFormTwistIsoOfPullback
import Definitions.hex_18.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QkIsPullFLeftIff
import Definitions.hex_65.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValEqOfAppInjective
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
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
namespace GlobalTheory.PullGenAll
end GlobalTheory.PullGenAll


