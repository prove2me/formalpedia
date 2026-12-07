-- Prove2me | Definitions.hex_bf.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCosetOfSelfDual
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCosetOfSelfDual
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T09:27:22.913111+00:00
-- url     : https://prove2.me/theorems/bfc41d40-18ac-5aa5-a6a7-b6828e886e0b
-- title:
--   Exists Coset Of Self Dual
-- statement:
--   Definitions and structural lemmas for Exists Coset Of Self Dual, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsCosetOfSelfDual.lean

import Mathlib
import Definitions.hex_c7.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RealPoints
import Definitions.hex_ef.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryLatticeSelfDualTraceForm
import Definitions.hex_a5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAnti
import Definitions.hex_0c.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceHeckeDoubleCosetCardGaussBinom
import Definitions.hex_fd.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightTranslationLiftEqLevelMoveUnitConst
import Definitions.hex_9c.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameUniformEmbeddingSecond
import Definitions.hex_3e.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHeckeElementLatticeBetweenPrimeMulSplitStatement
import Definitions.hex_10.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCosetRepHeckeElementPrincipalLevelStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.L2.Pj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open NumberField
namespace GlobalTheory.HeckeLatCoset
end GlobalTheory.HeckeLatCoset


