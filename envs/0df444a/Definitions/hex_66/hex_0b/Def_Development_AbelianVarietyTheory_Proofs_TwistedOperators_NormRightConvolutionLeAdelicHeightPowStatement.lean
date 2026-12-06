-- Prove2me | Definitions.hex_66.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormRightConvolutionLeAdelicHeightPowStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormRightConvolutionLeAdelicHeightPowStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T18:57:13.414813+00:00
-- url     : https://prove2.me/theorems/660b8229-62f8-59dc-82f1-db7feb410ad1
-- title:
--   Norm Right Convolution Le Adelic Height Pow Statement
-- statement:
--   Definitions and structural lemmas for Norm Right Convolution Le Adelic Height Pow Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NormRightConvolutionLeAdelicHeightPowStatement.lean

import Mathlib
import Definitions.hex_74.hex_42.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormRightConvolutionLeAdelicHeightPow
import Mathlib
import Definitions.hex_4a.hex_12.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_CuspDiscreteDecompositionOfTraceClass
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_66.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SetIntegralNormRmulLe
import Definitions.hex_10.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContinuousIntegralInvMulOfLocallyIntegrable
import Definitions.hex_49.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsArchEquivEq
import Definitions.hex_b1.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CcGASmoothAndRderMem
import Definitions.hex_62.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContinuousSetIntegralConstTermOn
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


