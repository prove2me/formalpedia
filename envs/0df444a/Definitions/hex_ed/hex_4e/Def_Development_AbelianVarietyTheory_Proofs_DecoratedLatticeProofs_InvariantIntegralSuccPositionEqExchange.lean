-- Prove2me | Definitions.hex_ed.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InvariantIntegralSuccPositionEqExchange
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InvariantIntegralSuccPositionEqExchange
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T00:08:09.965051+00:00
-- url     : https://prove2.me/theorems/ed4ef31d-4b65-5be0-a7db-c926f8acb078
-- title:
--   Invariant Integral Succ Position Eq Exchange
-- statement:
--   Definitions and structural lemmas for Invariant Integral Succ Position Eq Exchange, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/InvariantIntegralSuccPositionEqExchange.lean

import Mathlib
import Definitions.hex_22.hex_62.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ToOneSucc
import Definitions.hex_07.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QuotientIntegralParabolicUnfolding
import Definitions.hex_d9.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OrbitLocallyConstant
import Theorems.hex_9d.hex_f7.Thm_GlobalTheory_RootEx_Unfolding_omR_mul
import Theorems.hex_3b.hex_78.Thm_GlobalTheory_RootEx_Unfolding_omR_smooth
import Theorems.hex_24.hex_ba.Thm_GlobalTheory_RootEx_Unfolding_omR_val
import Theorems.hex_0a.hex_9a.Thm_GlobalTheory_RootEx_Unfolding_orbit_locallyConstant
import Theorems.hex_6b.hex_03.Thm_GlobalTheory_RootEx_Unfolding_step_two

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.PosOne
open GlobalTheory.IndefiniteRowSideFullHecke.FourierJacobiAverage (app HasTensorVal fl opEFJ IsQuotIntFJ IsFJ Represents)
open GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum (IsCO rescale)
open Filter Topology
open GlobalTheory.RootEx.Unfolding (omR omR_val omR_mul omR_smooth orbit_locallyConstant opL step_two)
noncomputable section
namespace GlobalTheory.PosOne.RrStep
end GlobalTheory.PosOne.RrStep


