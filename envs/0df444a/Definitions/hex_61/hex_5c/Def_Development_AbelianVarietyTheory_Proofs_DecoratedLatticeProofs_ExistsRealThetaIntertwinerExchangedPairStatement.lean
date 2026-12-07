-- Prove2me | Definitions.hex_61.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsRealThetaIntertwinerExchangedPairStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsRealThetaIntertwinerExchangedPairStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T20:18:54.534724+00:00
-- url     : https://prove2.me/theorems/615c0834-369b-5f85-b7ab-ecf702d099ef
-- title:
--   Exists Real Theta Intertwiner Exchanged Pair Statement
-- statement:
--   Definitions and structural lemmas for Exists Real Theta Intertwiner Exchanged Pair Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsRealThetaIntertwinerExchangedPairStatement.lean

import Mathlib
import Definitions.hex_b7.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsRealThetaIntertwinerExchangedPair
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.PairLift GlobalTheory.Chain.RealIt
open scoped TensorProduct InnerProductSpace ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar


