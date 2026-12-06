-- Prove2me | Definitions.hex_cb.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ChainEachStepSplitPlaceWithoutExcludedParams
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ChainEachStepSplitPlaceWithoutExcludedParams
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T01:13:00.357277+00:00
-- url     : https://prove2.me/theorems/cb4dcfe0-56a0-5388-8662-e95a073ffbe2
-- title:
--   Chain Each Step Split Place Without Excluded Params
-- statement:
--   Definitions and structural lemmas for Chain Each Step Split Place Without Excluded Params, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ChainEachStepSplitPlaceWithoutExcludedParams.lean

import Mathlib
import Definitions.hex_6a.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_UpNeNSOfUpNe
import Definitions.hex_b7.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaLiftChainHeckeParameterTwistNextTargetChar
import Definitions.hex_60.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSplitPrimeAvoiding
import Definitions.hex_32.hex_62.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPrimePlacesSplit
import Definitions.hex_79.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SmallEntriesAndStringsAvoidExcludedNormPowersStatement
import Definitions.hex_44.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeckeCharQuotientNeOneCompletelySplitPrimeStatement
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
open GlobalTheory.ChainOnto GlobalTheory.ChainNS
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.ChainNS
end GlobalTheory.ChainNS


