-- Prove2me | solution 1 for GlobalTheory.wt_countable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:23:13.434504+00:00
-- url     : https://prove2.me/submissions/ea2bc53a-c6a6-4bd4-8e5a-100c32cf4094

import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_8b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteSlTwoSmulMemFundamentalDomainStatement
import Definitions.hex_4b.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGammaZeroPartitionWeight

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : Countable SL(2, ℤ) := by
  have : Function.Injective (fun g : SL(2, ℤ) => fun i j => (g : Matrix (Fin 2) (Fin 2) ℤ) i j) := by
    intro g h e; ext i j; exact congrFun (congrFun e i) j
  exact this.countable
end GlobalTheory
