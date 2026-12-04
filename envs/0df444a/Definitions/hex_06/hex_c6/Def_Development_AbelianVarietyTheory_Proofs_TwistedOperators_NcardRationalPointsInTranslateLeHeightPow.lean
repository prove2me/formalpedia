-- Prove2me | Definitions.hex_06.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NcardRationalPointsInTranslateLeHeightPow
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_NcardRationalPointsInTranslateLeHeightPow
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T11:02:07.971096+00:00
-- url     : https://prove2.me/theorems/06c6acd9-c687-5d13-ae3a-ce31e0fec146
-- title:
--   Ncard Rational Points In Translate Le Height Pow
-- statement:
--   Definitions and structural lemmas for Ncard Rational Points In Translate Le Height Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NcardRationalPointsInTranslateLeHeightPow.lean

import Mathlib
import Definitions.hex_4a.hex_12.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_CuspDiscreteDecompositionOfTraceClass
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_66.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SetIntegralNormRmulLe
import Definitions.hex_10.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContinuousIntegralInvMulOfLocallyIntegrable
import Definitions.hex_49.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsArchEquivEq
import Definitions.hex_b1.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CcGASmoothAndRderMem
import Definitions.hex_62.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContinuousSetIntegralConstTermOn
import Definitions.hex_01.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OneLeHtE
import Definitions.hex_41.hex_94.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteAndNcardMinpolyCoeffHeightLeStatement
import Definitions.hex_c7.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsMulHeightMinpolyCoeffLeRelativeHeightStatement
import Definitions.hex_04.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelativeHeightEntryLeAdelicHeightGLStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta MeasureTheory Set Filter NumberField
open scoped Topology ContDiff TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory.AdelicU Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain Formalism.UG
open scoped NNReal
namespace GlobalTheory.RatCount
end GlobalTheory.RatCount


