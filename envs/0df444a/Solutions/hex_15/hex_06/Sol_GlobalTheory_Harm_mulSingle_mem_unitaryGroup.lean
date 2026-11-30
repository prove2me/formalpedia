-- Prove2me | solution 1 for GlobalTheory.Harm.mulSingle_mem_unitaryGroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T20:09:22.290965+00:00
-- url     : https://prove2.me/submissions/2fe61fcd-b775-4efa-af96-86ded1df6f02

import Mathlib
import Definitions.hex_a5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SumSmulMemOfSumZpowSmulMem
import Definitions.hex_01.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HarmonicColumnOperatorEndMemOfUnitaryStable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {T : Type*} [DecidableEq T] {κ : Type*} [Fintype κ] [DecidableEq κ]
namespace GlobalTheory.Harm
theorem _root_.solution (t : T) (g : GL κ ℂ) (hg : (g : Matrix κ κ ℂ) ∈ unitaryGroup κ ℂ)
    (t' : T) : (((Pi.mulSingle t g : T → GL κ ℂ) t' : GL κ ℂ) : Matrix κ κ ℂ) ∈ unitaryGroup κ ℂ := by
  by_cases ht : t' = t
  · subst ht; rwa [Pi.mulSingle_eq_same]
  · rw [Pi.mulSingle_eq_of_ne ht, Units.val_one]; exact one_mem _
end GlobalTheory.Harm
