-- Prove2me | Definitions.hex_1d.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PushforwardHaarRealPointsTimesLevelStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PushforwardHaarRealPointsTimesLevelStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T17:51:29.729512+00:00
-- url     : https://prove2.me/theorems/1d3d5f00-dd0c-5148-8388-effc70782403
-- title:
--   Pushforward Haar Real Points Times Level Statement
-- statement:
--   Definitions and structural lemmas for Pushforward Haar Real Points Times Level Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PushforwardHaarRealPointsTimesLevelStatement.lean

import Mathlib
import Definitions.hex_c4.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PushforwardHaarRealPointsTimesLevel
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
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
open GlobalTheory.ChainOnto
attribute [local instance] Formalism.BasicNotions.Host.cmStar


