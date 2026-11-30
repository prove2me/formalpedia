-- Prove2me | solution 1 for GlobalTheory.K5.isPthPowerModP_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:55:37.991131+00:00
-- url     : https://prove2.me/submissions/0e32a921-25ce-4a75-aeec-34d24f8e7296

import Mathlib
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_68.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PAdicCompletionLaurentEqSumPthPowersModPStatement
import Definitions.hex_33.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FrobeniusSurjectiveModPrimeCyclotomicKummerTower

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt GlobalTheory.K5
open scoped NNReal
open GlobalTheory GlobalTheory.K5
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (S : Subalgebra R A) {p : ℕ}
namespace GlobalTheory.K5
theorem _root_.solution {y : A} (hy : y ∈ S) : IsPowModP S p (y ^ p) :=
  ⟨y, hy, 0, S.zero_mem, by ring⟩
end GlobalTheory.K5
