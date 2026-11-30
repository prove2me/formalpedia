-- Prove2me | solution 1 for P2M_Nikodym_LowerBound_AlgebraInterface_mk__038adf42b3df
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T19:05:18.993312+00:00
-- url     : https://prove2.me/submissions/d9ad751e-318d-4374-ad2b-dc176dd86f31

import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Mathlib.Tactic


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}
open Nikodym.LowerBound.AlgebraInterface
variable (K)
variable {K}
theorem _root_.solution (h1 : ∀ (I : Ideal (MvPolynomial (Fin d) K)), I.IsPrime → ∀ t : ℕ,
      hilbert I t ≤ degree I * (t + quotDim I).choose (quotDim I))
    (h2 : ∀ (I : Ideal (MvPolynomial (Fin d) K)), I.IsPrime → ∀ x : Fin d → K,
      I ≤ pointIdeal x → ∀ r : ℕ, 1 ≤ r → (r + quotDim I - 1).choose (quotDim I) ≤ jetDim I x r)
    (h3 : ∀ (I : Ideal (MvPolynomial (Fin d) K)), I.IsPrime → 2 ≤ quotDim I →
      ∀ (g : MvPolynomial (Fin d) K) (T : ℕ), g ∉ I → g.totalDegree ≤ T →
      I ⊔ Ideal.span {g} ≠ ⊤ →
      ∃ S : Finset (Ideal (MvPolynomial (Fin d) K)),
        (∀ J ∈ S, J.IsPrime) ∧ (∀ J ∈ S, I ⊔ Ideal.span {g} ≤ J) ∧
        (∀ J ∈ S, quotDim J + 1 = quotDim I) ∧ (∀ J ∈ S, 0 < degree J) ∧
        (∑ J ∈ S, degree J) ≤ T * degree I ∧
        (∀ Q : Ideal (MvPolynomial (Fin d) K), Q.IsPrime → I ⊔ Ideal.span {g} ≤ Q →
          ∃ J ∈ S, J ≤ Q)) :
    AlgebraInterface K d  := by
  refine ⟨h1, h2, h3, ?_⟩
  intro I hI hq b v hv hle
  by_contra hne
  have hlt : I < lineIdeal b v := lt_of_le_of_ne hle hne
  have hsurj := lineRes_surjective (K := K) b hv
  have hLp : (lineIdeal b v).IsPrime := RingHom.ker_isPrime (lineRes b v)
  have hdimL : ringKrullDim (MvPolynomial (Fin d) K ⧸ lineIdeal b v) = 1 := by
    rw [ringKrullDim_eq_of_ringEquiv (lineQuotEquiv b hv).toRingEquiv, Polynomial.ringKrullDim_of_isNoetherianRing,
      ringKrullDim_eq_zero_of_field]
    rfl
  have hfac : ringKrullDim (MvPolynomial (Fin d) K ⧸ lineIdeal b v) + 1 ≤ ringKrullDim (MvPolynomial (Fin d) K ⧸ I) := by
    haveI := hI
    obtain ⟨x, hxL, hxI⟩ := SetLike.exists_of_lt hlt
    have h := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor hle) (Ideal.Quotient.factor_surjective hle)
      (r := Ideal.Quotient.mk I x) (mem_nonZeroDivisors_of_ne_zero (by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]))
      (by rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]; exact hxL)
    exact h
  rw [hdimL] at hfac
  unfold quotDim at hq
  revert hfac hq
  generalize ringKrullDim (MvPolynomial (Fin d) K ⧸ I) = D
  intro hq hfac
  induction D using WithBot.recBotCoe with
  | bot => simp at hq
  | coe n =>
    rw [WithBot.unbotD_coe] at hq
    induction n using ENat.recTopCoe with
    | top => simp at hq
    | coe m =>
      have : m = 1 := by simpa using hq
      subst this
      have h2 : ((2:ℕ) : WithBot ℕ∞) ≤ ((1:ℕ) : WithBot ℕ∞) := by
        have e : (1 : WithBot ℕ∞) + 1 = ((2:ℕ) : WithBot ℕ∞) := by norm_num
        rw [e] at hfac
        exact hfac
      exact absurd (Nat.cast_le.1 h2) (by omega)



