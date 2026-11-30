-- Prove2me | solution 1 for P2M_Nikodym_LowerBound_AlgebraInterface_eq_lineIdeal_of_quotDim_eq_one__8c686075aee9
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T19:02:01.217101+00:00
-- url     : https://prove2.me/submissions/ee5d13c5-3d1e-4049-a8e6-4d447249ab3f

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
theorem _root_.solution :
    ∀ (I : Ideal (MvPolynomial (Fin d) K)), I.IsPrime → quotDim I = 1 → ∀ b v : Fin d → K,
      v ≠ 0 → I ≤ lineIdeal b v → I = lineIdeal b v  := by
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



