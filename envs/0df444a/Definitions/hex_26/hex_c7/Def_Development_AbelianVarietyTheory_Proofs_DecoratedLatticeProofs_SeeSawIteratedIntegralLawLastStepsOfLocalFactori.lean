-- Prove2me | Definitions.hex_26.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawIteratedIntegralLawLastStepsOfLocalFactori
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawIteratedIntegralLawLastStepsOfLocalFactori
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-14T05:48:44.286464+00:00
-- url     : https://prove2.me/theorems/26c78c1b-15a6-5b0f-a41d-8f892bc319a2
-- title:
--   See Saw Iterated Integral Law Last Steps Of Local Factori
-- statement:
--   Definitions and structural lemmas for See Saw Iterated Integral Law Last Steps Of Local Factori, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SeeSawIteratedIntegralLawLastStepsOfLocalFactori.lean

import Mathlib
import Definitions.hex_ab.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CosInj
import Definitions.hex_60.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TwistPlaceLastTwoLevelIndicesNeZeroStatement
import Definitions.hex_7d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TwistPlaceNormalisedCombinationsPreserveThetaFunStatement
import Definitions.hex_96.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastDoubleThetaLiftIntegrableLinearStatement
import Definitions.hex_e2.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawLastTwoStepsAllTwistPlacesStatement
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
namespace GlobalTheory.QLastPf
end GlobalTheory.QLastPf


