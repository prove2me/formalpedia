-- Prove2me | Definitions.hex_c4.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDefiniteBottomTripleTransferredFrames
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDefiniteBottomTripleTransferredFrames
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:29:01.97364+00:00
-- url     : https://prove2.me/theorems/c42abbfa-c1de-58f7-a17b-f5517d9a2b35
-- title:
--   Exists Definite Bottom Triple Transferred Frames
-- statement:
--   Definitions and structural lemmas for Exists Definite Bottom Triple Transferred Frames, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDefiniteBottomTripleTransferredFrames.lean

import Mathlib
import Definitions.hex_07.hex_76.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_MemHalfCosetSelf
import Definitions.hex_32.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdLatEq
import Definitions.hex_ad.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSupportedUnitariesMovingBottomTriplesStatement
import Definitions.hex_07.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardPairFirstMemberMovedDatumSplittingScaleStatement
import Definitions.hex_8b.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardPairSecondEqMovedBottomDatumStatement
import Definitions.hex_67.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteBottomTripleBasisChangeFactorMemFieldStatement
import Definitions.hex_67.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteBottomTripleWeilMoveRightTranslateStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField Finset MeasureTheory
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.BotFrames
end GlobalTheory.BotFrames
end


