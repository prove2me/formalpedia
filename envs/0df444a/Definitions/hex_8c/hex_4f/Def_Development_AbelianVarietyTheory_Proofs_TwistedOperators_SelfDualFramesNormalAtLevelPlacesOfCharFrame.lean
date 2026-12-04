-- Prove2me | Definitions.hex_8c.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SelfDualFramesNormalAtLevelPlacesOfCharFrame
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_SelfDualFramesNormalAtLevelPlacesOfCharFrame
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T14:10:32.581271+00:00
-- url     : https://prove2.me/theorems/8c4fba70-4d10-5ce3-bc06-8bc43b352bd1
-- title:
--   Self Dual Frames Normal At Level Places Of Char Frame
-- statement:
--   Definitions and structural lemmas for Self Dual Frames Normal At Level Places Of Char Frame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SelfDualFramesNormalAtLevelPlacesOfCharFrame.lean

import Mathlib
import Definitions.hex_1a.hex_57.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_NormalFrameClauses
import Definitions.hex_22.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ChainMatrices
import Definitions.hex_94.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDecompChainSpaceDefiniteAddNormalFrame
import Definitions.hex_90.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsAuxiliaryHyperbolicVectors
import Definitions.hex_28.hex_27.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsAdaptedVectorSystemECoZCo
import Definitions.hex_01.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VertexAtOfLevTransport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mi Formalism.IndefR.Seed.Frm IsDedekindDomain NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.FramesExistLev
open GlobalTheory.IndefiniteRowSideFullHecke.ChainMatrices
end GlobalTheory.FramesExistLev
end


