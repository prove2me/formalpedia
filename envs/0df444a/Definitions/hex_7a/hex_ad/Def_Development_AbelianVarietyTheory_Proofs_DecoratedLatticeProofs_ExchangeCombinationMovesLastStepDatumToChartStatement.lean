-- Prove2me | Definitions.hex_7a.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExchangeCombinationMovesLastStepDatumToChartStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExchangeCombinationMovesLastStepDatumToChartStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-08T03:18:25.127007+00:00
-- url     : https://prove2.me/theorems/7aadfb47-a07d-56bc-b9e8-4006b5becebf
-- title:
--   Exchange Combination Moves Last Step Datum To Chart Statement
-- statement:
--   Definitions and structural lemmas for Exchange Combination Moves Last Step Datum To Chart Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExchangeCombinationMovesLastStepDatumToChartStatement.lean

import Mathlib
import Definitions.hex_af.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExchangeCombinationMovesLastStepDatumToChart
import Definitions.hex_ab.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CosInj
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_31.hex_61.Thm_Formalism_MainNotions_BridgeLemma_IsOrthogonalProjection_app

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SeeSaw GlobalTheory.LocMod GlobalTheory.QPl ValuativeRel
open GlobalTheory.PosOne (toOne Covers TriPos)
open GlobalTheory.IndefiniteRowSideFullHecke.FourierJacobiAverage (app HasTensorVal fl opEFJ IsQuotIntFJ RFJ)
open GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum (IsCO)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar


