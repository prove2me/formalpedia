-- Prove2me | Definitions.hex_8a.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_LieIdentityArcWitnessIff
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_LieIdentityArcWitnessIff
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T09:56:46.248514+00:00
-- url     : https://prove2.me/theorems/8a3ac1b3-bf05-528a-9126-6aa92401e97a
-- title:
--   Lie Identity Arc Witness Iff
-- statement:
--   Definitions and structural lemmas for Lie Identity Arc Witness Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/LieIdentityArcWitnessIff.lean

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_75.hex_43.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_ArcFramePointTruncation
import Definitions.hex_f6.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueConstantTangentVectorsAlongArc
import Definitions.hex_cb.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PmapsOfGenRelR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField CartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.ArcQ
namespace GlobalTheory.LieIdImg
open ReciprocityTheory.ChartRestriction.G.Chart (dualMapR)
end GlobalTheory.LieIdImg


