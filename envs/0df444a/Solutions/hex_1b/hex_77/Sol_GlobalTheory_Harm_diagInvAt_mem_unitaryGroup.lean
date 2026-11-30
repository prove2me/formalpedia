-- Prove2me | solution 1 for GlobalTheory.Harm.diagInvAt_mem_unitaryGroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T21:15:28.743285+00:00
-- url     : https://prove2.me/submissions/61445527-d79a-46fd-8ab4-d144cf914006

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
theorem _root_.solution (k : κ) (u : ℂˣ) (hu : (u : ℂ) * star (u : ℂ) = 1) :
    ((diagInvAt k u : GL κ ℂ) : Matrix κ κ ℂ) ∈ unitaryGroup κ ℂ := by
  rw [mem_unitaryGroup_iff]
  change diagonal _ * star (diagonal _) = 1
  rw [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; ext i
  by_cases h : i = k
  · subst h
    simp only [Function.update_self, Pi.star_apply, Units.val_inv_eq_inv_val, star_inv₀, Pi.one_apply]
    rw [← mul_inv, hu, inv_one]
  · simp [h]
end GlobalTheory.Harm
