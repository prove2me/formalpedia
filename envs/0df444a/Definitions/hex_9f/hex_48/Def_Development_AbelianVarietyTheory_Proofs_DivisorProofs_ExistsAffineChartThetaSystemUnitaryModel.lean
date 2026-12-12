-- Prove2me | Definitions.hex_9f.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineChartThetaSystemUnitaryModel
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineChartThetaSystemUnitaryModel
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T09:28:41.949453+00:00
-- url     : https://prove2.me/theorems/9f48c9c0-b382-5b76-978a-67f86fd39c30
-- title:
--   Exists Affine Chart Theta System Unitary Model
-- statement:
--   Definitions and structural lemmas for Exists Affine Chart Theta System Unitary Model, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAffineChartThetaSystemUnitaryModel.lean

import Mathlib
import Definitions.hex_34.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabRange
import Definitions.hex_97.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingOnAffineOpenFinitelyGenerated
import Definitions.hex_f2.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniversalSectionBasesShrunkAffineChart
import Definitions.hex_ea.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolAVDimEqOfGrpPullbackField
import Definitions.hex_44.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleSymmetryHypothesisExtendsNormalAffineC
import Definitions.hex_c2.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizedAbelianVarietyPullbackAffineOpen
import Definitions.hex_40.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSetupExtendsNormalAffineChartAfterRescaling
import Definitions.hex_6f.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyUWit
import Definitions.hex_6e.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineChartRatLift
import Definitions.hex_a8.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitIntCastStalkIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
attribute [local instance] Over.cartesianMonoidalCategory


