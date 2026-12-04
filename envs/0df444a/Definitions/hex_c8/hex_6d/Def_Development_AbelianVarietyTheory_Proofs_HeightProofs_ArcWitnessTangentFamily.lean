-- Prove2me | Definitions.hex_c8.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ArcWitnessTangentFamily
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_ArcWitnessTangentFamily
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T10:11:45.291538+00:00
-- url     : https://prove2.me/theorems/c86d5ba1-7df3-500a-9e85-1dc278bb3c4b
-- title:
--   Arc Witness Tangent Family
-- statement:
--   Definitions and structural lemmas for Arc Witness Tangent Family, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ArcWitnessTangentFamily.lean

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_75.hex_43.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_ArcFramePointTruncation
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsConstantLieBasisArcGroup
import Definitions.hex_82.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstantArcEigenbasisFlatBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ConstEig
open Matrix
end GlobalTheory.ConstEig
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField CartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.ArcQ


