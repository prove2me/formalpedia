-- Prove2me | solution 1 for GlobalTheory.NormSum.Term.bd_applyAt0
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:39:31.249705+00:00
-- url     : https://prove2.me/submissions/8ecb3851-d44a-43f2-98c2-c3d89e7fe425

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_b1.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JetsTorsionTranslatesCmThetaProductStatement
import Definitions.hex_f2.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KernelAtPrimeEqSumTorsionTranslatesStatement
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_2c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPeriodPairIdealCurveLattice
import Definitions.hex_cb.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicValuationThetaKernelJetBound
import Theorems.hex_52.hex_12.Thm_GlobalTheory_NormSum_Term_Bd_intCast
import Theorems.hex_38.hex_69.Thm_GlobalTheory_NormSum_Term_Bd_mul
import Theorems.hex_83.hex_dc.Thm_GlobalTheory_NormSum_Term_Bd_sum
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.Term
variable {p : ℕ} [Fact p.Prime] {lam : Qbar →+* ℂ_[p]}
theorem solution (D : D7) {a d n : ℕ} {B : ℝ} (hB : 0 ≤ B) (G : VC D a d → ℂ)
    (P : MvPolynomial (GL3Theta.Idx D a d) ℤ) (hP : P.IsHomogeneous n)
    (h : ∀ f : Fin n → GL3Theta.Idx D a d, Bd lam B (iteratedFDeriv ℂ n G 0 (fun i => coordV D (f i)))) :
    Bd lam B (GL3Theta.applyAt0 D (MvPolynomial.map (Int.castRingHom ℂ) P) G) := by
  have h' : ∀ m, m = n → ∀ f : Fin m → GL3Theta.Idx D a d,
      Bd lam B (iteratedFDeriv ℂ m G 0 (fun i => coordV D (f i))) := by
    rintro m rfl; exact h
  refine Bd.sum hB _ _ fun α hα => ?_
  have hα' : MvPolynomial.coeff α P ≠ 0 :=
    MvPolynomial.mem_support_iff.1 (MvPolynomial.support_map_subset _ _ hα)
  have hdeg : Multiset.card α.toMultiset = n := by
    have h1 := hP hα'
    rw [Finsupp.card_toMultiset]
    rw [← h1, Finsupp.weight_apply]
    simp only [Pi.one_apply, smul_eq_mul, mul_one]
    rfl
  have hne : (α.prod fun _ n => (n.factorial : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [taylor, mul_assoc, mul_div_cancel₀ _ hne, MvPolynomial.coeff_map]
  have := (Bd.intCast (lam := lam) (MvPolynomial.coeff α P)).mul (h' _ hdeg
    (fun i => α.toMultiset.toList.get ⟨i, by simpa using i.2⟩))
  rw [one_mul] at this
  exact this
