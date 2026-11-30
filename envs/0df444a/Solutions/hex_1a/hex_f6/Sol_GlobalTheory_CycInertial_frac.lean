-- Prove2me | solution 1 for GlobalTheory.CycInertial.frac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:12:26.925981+00:00
-- url     : https://prove2.me/submissions/cb59a5a2-955b-4f5c-8af9-f9017b1d6e47

import Mathlib
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_03.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicPrimePowAutomorphismInertialAtPrime
import Theorems.hex_ef.hex_47.Thm_GlobalTheory_CycInertial_coe_gen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CycInertial.coe_gen

set_option autoImplicit false
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField
open GlobalTheory GlobalTheory.CycInertial
variable {K : Type} [Field K] {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
namespace GlobalTheory.CycInertial
theorem _root_.solution (Ω : Type) [Field Ω] [Algebra ℚ Ω] (ζ : Ω) (x : IntermediateField.adjoin ℚ {ζ}) :
    ∃ r s : Algebra.adjoin ℤ ({IntermediateField.AdjoinSimple.gen ℚ ζ} :
      Set (IntermediateField.adjoin ℚ {ζ})), s ≠ 0 ∧ x = r / s := by
  have : CharZero Ω := algebraRat.charZero (R := Ω)
  have hcoe : ∀ P : Polynomial ℤ,
      ((Polynomial.aeval (IntermediateField.AdjoinSimple.gen ℚ ζ) P :
        IntermediateField.adjoin ℚ {ζ}) : Ω) = Polynomial.aeval ζ P := by
    intro P
    have h := Polynomial.aeval_algHom_apply
      (algebraMap (IntermediateField.adjoin ℚ {ζ}) Ω).toIntAlgHom
      (IntermediateField.AdjoinSimple.gen ℚ ζ) P
    simpa using h.symm
  obtain ⟨p, q, hpq⟩ := (IntermediateField.mem_adjoin_simple_iff (F := ℚ) (x : Ω)).mp x.2
  obtain ⟨bp, hbp, hP⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) p
  obtain ⟨bq, hbq, hQ⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) q
  have hbp0 : (bp : Ω) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero hbp
  have hbq0 : (bq : Ω) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero hbq
  have eP : Polynomial.aeval ζ (IsLocalization.integerNormalization (nonZeroDivisors ℤ) p) =
      bp * Polynomial.aeval ζ p := by
    rw [← Polynomial.aeval_map_algebraMap (A := ℚ), hP]
    simp [zsmul_eq_mul]
  have eQ : Polynomial.aeval ζ (IsLocalization.integerNormalization (nonZeroDivisors ℤ) q) =
      bq * Polynomial.aeval ζ q := by
    rw [← Polynomial.aeval_map_algebraMap (A := ℚ), hQ]
    simp [zsmul_eq_mul]
  by_cases hB : Polynomial.aeval ζ q = 0
  · refine ⟨0, 1, one_ne_zero, Subtype.ext ?_⟩
    simp [hpq, hB]
  refine ⟨(bq : Algebra.adjoin ℤ ({IntermediateField.AdjoinSimple.gen ℚ ζ} :
      Set (IntermediateField.adjoin ℚ {ζ}))) *
      ⟨Polynomial.aeval (IntermediateField.AdjoinSimple.gen ℚ ζ)
        (IsLocalization.integerNormalization (nonZeroDivisors ℤ) p),
        Polynomial.aeval_mem_adjoin_singleton ℤ _⟩,
    (bp : Algebra.adjoin ℤ ({IntermediateField.AdjoinSimple.gen ℚ ζ} :
      Set (IntermediateField.adjoin ℚ {ζ}))) *
      ⟨Polynomial.aeval (IntermediateField.AdjoinSimple.gen ℚ ζ)
        (IsLocalization.integerNormalization (nonZeroDivisors ℤ) q),
        Polynomial.aeval_mem_adjoin_singleton ℤ _⟩, ?_, ?_⟩
  · intro h
    have h' := congrArg (fun t : Algebra.adjoin ℤ ({IntermediateField.AdjoinSimple.gen ℚ ζ} :
      Set (IntermediateField.adjoin ℚ {ζ})) => ((t : IntermediateField.adjoin ℚ {ζ}) : Ω)) h
    push_cast [Subtype.coe_mk, hcoe] at h'
    rw [eQ] at h'
    exact mul_ne_zero hbp0 (mul_ne_zero hbq0 hB) h'
  · apply Subtype.ext
    push_cast [Subtype.coe_mk, hcoe]
    rw [eP, eQ, hpq]
    field_simp
end GlobalTheory.CycInertial
