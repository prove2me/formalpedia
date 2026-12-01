-- Prove2me | solution 1 for ClassNumberFormula.BinaryQuadForm.ofIdealBasis_a_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-30T19:01:49.309509+00:00
-- url     : https://prove2.me/submissions/f7aa3d64-6b1b-47e4-8beb-f294ed2c5941

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Definitions.hex_7a.hex_59.Def_ClassNumberFormula_FormClassNumber
import Definitions.hex_8e.hex_1c.Def_ClassNumberFormula_FormIdeal
open NumberField NumberField.InfinitePlace
open ClassNumberFormula



theorem solution (m : ℤ) [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))]
    {I : Ideal (𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))))} (hI : I ≠ 0) (e : Module.Basis (Fin 2) ℤ I) :
    (BinaryQuadForm.ofIdealBasis m e).a ≠ 0 := by
  have hdvd := Ideal.absNorm_dvd_norm_of_mem (e 0).2
  have hne : (e 0 : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) ≠ 0 := by
    intro h
    have : e 0 = 0 := Subtype.ext h
    exact e.ne_zero 0 this
  have hN : Algebra.norm ℤ (e 0 : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) ≠ 0 :=
    Algebra.norm_ne_zero_iff.mpr hne
  have hA : (I.absNorm : ℤ) ≠ 0 := by
    exact_mod_cast (Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr (mem_nonZeroDivisors_of_ne_zero hI))
  show Algebra.norm ℤ _ / (I.absNorm : ℤ) ≠ 0
  obtain ⟨k, hk⟩ := hdvd
  rw [hk, Int.mul_ediv_cancel_left _ hA]
  rintro rfl
  rw [mul_zero] at hk
  exact hN hk

