-- Prove2me | Definitions.hex_af.hex_25.Def_Formalism_LocalToGlobal_ExponentGrids_ExponentGridsProofs_ArithmeticBoundCyclicTwo
-- name    : Formalism_LocalToGlobal_ExponentGrids_ExponentGridsProofs_ArithmeticBoundCyclicTwo
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T11:53:37.47618+00:00
-- url     : https://prove2.me/theorems/af258f6f-f050-4d83-94cd-e51df4993feb
-- title:
--   Arithmetic Bound Cyclic Two
-- statement:
--   Definitions and structural lemmas for Arithmetic Bound Cyclic Two, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ExponentGrids/ExponentGridsProofs/ArithmeticBoundCyclicTwo.lean

import Mathlib
import Definitions.hex_d6.hex_5d.Def_Formalism_LocalToGlobal_ExponentGrids_SecondComplementClosedValuation
import Definitions.hex_dd.hex_1a.Def_Formalism_LocalToGlobal_ExponentGrids_ExponentGridsProofs_NormaliserValuationBound
import Definitions.hex_a1.hex_0a.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_PBrDiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Finset
open Formalism.DivisionValues (vw conjPl PlOver)
open Formalism.CG (HCdeg HCDplus HCDminus)
open Formalism.D5 (PhiSet E0)
open Formalism.LFunctionChainParameters.characterSumData (ArithData)
open Formalism.RankGapBounds.WeightedMeanData (Consts)
open Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.LChain2 Formalism.LFunctionChainParameters.LChain6
open Formalism.LFunctionChainParameters.LBrDiv (plOf TypePrimeCostDeviationBound)
noncomputable section
namespace Formalism.AtG
namespace PlacesLyingOver
open Formalism.DivisionValues.PlaceSumConjugation
variable {K : Type} [Field K] [NumberField K]
end PlacesLyingOver
open PlacesLyingOver Formalism.DivisionValues.ValuationRepresentative Formalism.DivisionValues.PlaceSumConjugation
end Formalism.AtG


