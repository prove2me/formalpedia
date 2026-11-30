-- Prove2me | solution 1 for GlobalTheory.Harm.blockMat_mul_star
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T21:51:01.46584+00:00
-- url     : https://prove2.me/submissions/06ed9d21-6ce6-4e57-bf09-f6024a33c00f

import Mathlib
import Definitions.hex_a5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SumSmulMemOfSumZpowSmulMem
import Definitions.hex_01.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HarmonicColumnOperatorEndMemOfUnitaryStable
import Theorems.hex_31.hex_42.Thm_GlobalTheory_Harm_blockMat_mul_star_eq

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
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
namespace GlobalTheory.Harm
theorem _root_.solution {k l : κ} (hkl : k ≠ l) {c s s' : ℂ} (h1 : c * star c + s' * star s' = 1)
    (h2 : s * star s + c * star c = 1) (h3 : c * star s + s' * star c = 0) :
    blockMat k l c s s' * star (blockMat k l c s s') = 1 := by
  have h3' := congrArg star h3
  simp only [star_add, star_mul', star_star, star_zero] at h3'
  rw [blockMat_mul_star_eq hkl, h1, h2, h3, show s * star c + c * star s' = 0 by
    rw [← h3']; ring]
  simp
end GlobalTheory.Harm
