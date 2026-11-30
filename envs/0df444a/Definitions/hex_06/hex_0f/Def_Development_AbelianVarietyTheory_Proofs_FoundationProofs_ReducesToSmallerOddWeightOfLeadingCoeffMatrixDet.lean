-- Prove2me | Definitions.hex_06.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ReducesToSmallerOddWeightOfLeadingCoeffMatrixDet
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ReducesToSmallerOddWeightOfLeadingCoeffMatrixDet
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T12:08:46.023644+00:00
-- url     : https://prove2.me/theorems/060fc573-b2d2-5eaa-b323-49dd727116c5
-- title:
--   Reduces To Smaller Odd Weight Of Leading Coeff Matrix Det
-- statement:
--   Definitions and structural lemmas for Reduces To Smaller Odd Weight Of Leading Coeff Matrix Det, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ReducesToSmallerOddWeightOfLeadingCoeffMatrixDet.lean

import Mathlib
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe
import Definitions.hex_d3.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlashQExpansionCoeffWidthTransformStatement
import Definitions.hex_a1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoeffEqZeroOfSumPlusMinusRepsEqZeroStatement
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlashSubQExpansionPartialSumIsBigOStatement
import Definitions.hex_a1.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLevelOneFormOneAddExpDecayStatement
import Definitions.hex_9a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsEqDiscriminantMulOfExpDecayCuspsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Filter GlobalTheory.OddFrame Asymptotics
open ModularForm (E₄ E₆)
open scoped MatrixGroups ModularForm Manifold Topology
namespace GlobalTheory.OddFrame
end GlobalTheory.OddFrame


