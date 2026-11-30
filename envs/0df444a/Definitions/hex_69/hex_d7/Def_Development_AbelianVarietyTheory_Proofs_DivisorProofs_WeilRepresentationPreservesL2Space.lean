-- Prove2me | Definitions.hex_69.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesL2Space
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesL2Space
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-24T22:36:08.313435+00:00
-- url     : https://prove2.me/theorems/69d72630-504f-4846-a37a-cbefb6e94249
-- title:
--   Weil Representation Preserves L2 Space
-- statement:
--   Definitions and structural lemmas for Weil Representation Preserves L2 Space, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilRepresentationPreservesL2Space.lean

import Mathlib
import Definitions.hex_34.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnipVal
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_c0.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BicharacterFourierTransformTwiceEqPosSmulReflectStatement
import Definitions.hex_c7.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelParabolicWeylElementGenerateUnitaryStatement
import Definitions.hex_ce.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSelfDualBicharacterPairingOfSymmBilinFormStatement
import Definitions.hex_d1.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralSqSiegelParabolicOperatorEqStatement
import Definitions.hex_f5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralFourSqStatement
import Definitions.hex_0b.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianMatrixColumnPairingAlgebraicPropertiesStatement
import Definitions.hex_ed.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadExtTopologyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.KSp GlobalTheory.SplitUnitary
open GlobalTheory.WeilM (UG IsQuad IsHerm ResEtaPow)
open GlobalTheory.SplitWeil (SB nabs)
open scoped ENNReal NNReal
namespace GlobalTheory.KSp
end GlobalTheory.KSp


