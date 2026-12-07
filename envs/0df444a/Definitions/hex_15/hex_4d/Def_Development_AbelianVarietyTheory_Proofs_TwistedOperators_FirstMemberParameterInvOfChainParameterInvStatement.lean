-- Prove2me | Definitions.hex_15.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FirstMemberParameterInvOfChainParameterInvStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_FirstMemberParameterInvOfChainParameterInvStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T14:07:25.201964+00:00
-- url     : https://prove2.me/theorems/154de2e6-a4f2-5ed2-b4cc-bddf1eaf57e4
-- title:
--   First Member Parameter Inv Of Chain Parameter Inv Statement
-- statement:
--   Definitions and structural lemmas for First Member Parameter Inv Of Chain Parameter Inv Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FirstMemberParameterInvOfChainParameterInvStatement.lean

import Mathlib
import Definitions.hex_01.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FirstMemberParameterInvOfChainParameterInv
import Definitions.hex_b7.hex_17.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsLevMeas
import Definitions.hex_6a.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_UpNeNSOfUpNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.ChainOnto GlobalTheory.ChainTw
attribute [local instance] Formalism.BasicNotions.Host.cmStar


