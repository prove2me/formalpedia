-- Prove2me | solution 1 for GlobalTheory.Harm.yForm_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T21:15:49.749395+00:00
-- url     : https://prove2.me/submissions/ec984325-e3fb-481e-b23e-4f70261c4691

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
variable {R : Type*} [CommRing R] {T : Type*} [DecidableEq T] {p q : ℕ} {κ : Type*} [Fintype κ]
omit [DecidableEq T]
namespace GlobalTheory.Harm
theorem _root_.solution (t : T) (b : Fin q) (φ : κ → R) :
    (yForm t b φ : Poly R T p q κ) = ∑ k, φ k • MvPolynomial.X (yVar t b k) := by
  simp [yForm_apply, smul_eq_C_mul]
end GlobalTheory.Harm
