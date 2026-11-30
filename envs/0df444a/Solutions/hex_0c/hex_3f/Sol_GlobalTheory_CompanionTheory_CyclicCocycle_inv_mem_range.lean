-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CyclicCocycle.inv_mem_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:18:09.886602+00:00
-- url     : https://prove2.me/submissions/cce7a511-37c5-481e-bd93-a163e3565cee

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_05.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormCentralizerIdentification

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CyclicCocycle
namespace GlobalTheory.CompanionTheory.CyclicCocycle
theorem _root_.solution {E : Type*} [Field E] {n : ℕ} (Γ X : Matrix (Fin n) (Fin n) E)
    (hX : ∃ p : E[X], X = aeval Γ p) (hd : X.det ≠ 0) : ∃ q : E[X], X⁻¹ = aeval Γ q := by
  obtain ⟨p, hp⟩ := hX
  have hc : X.charpoly.coeff 0 ≠ 0 := by
    intro h0
    apply hd
    rw [Matrix.det_eq_sign_charpoly_coeff, h0, mul_zero]
  set c := X.charpoly.coeff 0 with hcdef
  have h1 : aeval X (divX X.charpoly) * X + algebraMap E _ c = 0 := by
    have h := Matrix.aeval_self_charpoly X
    rw [← divX_mul_X_add X.charpoly] at h
    simpa [map_add, map_mul, aeval_X, aeval_C, ← hcdef] using h
  have h2 : (-(c⁻¹) • aeval X (divX X.charpoly)) * X = 1 := by
    rw [Matrix.smul_mul, eq_neg_of_add_eq_zero_left h1, smul_neg, neg_smul, neg_neg,
      Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_cancel₀ hc, one_smul]
  refine ⟨C (-(c⁻¹)) * (divX X.charpoly).comp p, ?_⟩
  rw [Matrix.inv_eq_left_inv h2, map_mul, aeval_C, aeval_comp, ← hp,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
end GlobalTheory.CompanionTheory.CyclicCocycle
