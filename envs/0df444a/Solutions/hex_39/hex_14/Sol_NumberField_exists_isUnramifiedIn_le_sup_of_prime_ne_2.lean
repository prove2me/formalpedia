-- Prove2me | solution 2 for NumberField.exists_isUnramifiedIn_le_sup_of_prime_ne
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-19T02:10:32.53864+00:00
-- url     : https://prove2.me/submissions/72c0cd82-40ca-41af-ac20-b964267137a8
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_c9.hex_0d.Thm_NumberField_exists_subfield_cyclotomic_prime_of_dvd_sub_one
import Theorems.hex_25.hex_81.Thm_NumberField_sup_isAbelianGalois_finrank_prime_pow
import Theorems.hex_80.hex_1c.Thm_NumberField_exists_inertia_field_split_of_isAbelianGalois_pow
import Theorems.hex_67.hex_fa.Thm_NumberField_ramificationIdxIn_dvd_sub_one_of_isAbelianGalois_pow
import Theorems.hex_63.hex_e7.Thm_NumberField_unramifiedAt_adjoin_sup
import Theorems.hex_b5.hex_d1.Thm_NumberField_isUnramifiedAt_of_subring
set_option autoImplicit false
open NumberField

theorem solution {Ω : Type*} [Field Ω] [Algebra ℚ Ω]
    [IsAlgClosed Ω] (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hqp : q ≠ p)
    (E : IntermediateField ℚ Ω) [FiniteDimensional ℚ E] [IsAbelianGalois ℚ E]
    (k : ℕ) (hE : Module.finrank ℚ E = p ^ k) :
    ∃ E' F : IntermediateField ℚ Ω, FiniteDimensional ℚ E' ∧ IsAbelianGalois ℚ E' ∧
      (∃ m : ℕ, Module.finrank ℚ E' = p ^ m) ∧
      Algebra.IsUnramifiedIn (𝓞 E') (Ideal.span {(q : ℤ)}) ∧
      (∀ ℓ : ℕ, ℓ.Prime → Algebra.IsUnramifiedIn (𝓞 E) (Ideal.span {(ℓ : ℤ)}) →
        Algebra.IsUnramifiedIn (𝓞 E') (Ideal.span {(ℓ : ℤ)})) ∧
      Nonempty (F →ₐ[ℚ] CyclotomicField q ℚ) ∧ E ≤ E' ⊔ F := by
  have hsup : ∀ (E₁ E₂ : IntermediateField ℚ Ω) [FiniteDimensional ℚ E₁] [FiniteDimensional ℚ E₂]
      (ℓ : ℕ) (hℓ : ℓ.Prime)
      (h₁ : Algebra.IsUnramifiedIn (𝓞 E₁) (Ideal.span {(ℓ : ℤ)}))
      (h₂ : Algebra.IsUnramifiedIn (𝓞 E₂) (Ideal.span {(ℓ : ℤ)})),
      Algebra.IsUnramifiedIn (𝓞 ↥(E₁ ⊔ E₂)) (Ideal.span {(ℓ : ℤ)}) := by
    intro E₁ E₂ _ _ ℓ hℓ h₁ h₂ P hP hlo
    haveI : NumberField E₁ := @NumberField.mk _ _ inferInstance (by convert ‹FiniteDimensional ℚ E₁› using 2; apply Subsingleton.elim)
    haveI : NumberField E₂ := @NumberField.mk _ _ inferInstance (by convert ‹FiniteDimensional ℚ E₂› using 2; apply Subsingleton.elim)
    haveI : FiniteDimensional ℚ ↥(E₁ ⊔ E₂) := inferInstance
    haveI : NumberField ↥(E₁ ⊔ E₂) := @NumberField.mk _ _ inferInstance (by convert ‹FiniteDimensional ℚ ↥(E₁ ⊔ E₂)› using 2; apply Subsingleton.elim)
    have hlP : ((ℓ : ℤ) : 𝓞 ↥(E₁ ⊔ E₂)) ∈ P := by
      have h0 : (ℓ : ℤ) ∈ P.under ℤ := hlo.over ▸ Ideal.mem_span_singleton_self _
      simpa using h0
    have hPne : P ≠ ⊥ := by
      intro h
      rw [h, Ideal.mem_bot] at hlP
      have : (ℓ : 𝓞 ↥(E₁ ⊔ E₂)) = 0 := by exact_mod_cast hlP
      exact hℓ.ne_zero (by exact_mod_cast this)
    haveI hq : Algebra.IsUnramifiedAt ℤ (P.comap (⊤ : Subalgebra ℤ (𝓞 ↥(E₁ ⊔ E₂))).val.toRingHom) :=
      NumberField.unramifiedAt_adjoin_sup E₁ E₂ ℓ hℓ h₁ h₂ ⊤ (fun x _ => trivial) _ (by
        show (⊤ : Subalgebra ℤ (𝓞 ↥(E₁ ⊔ E₂))).val.toRingHom ((ℓ : ℤ) : ↥(⊤ : Subalgebra ℤ (𝓞 ↥(E₁ ⊔ E₂)))) ∈ P
        simpa using hlP)
    exact NumberField.isUnramifiedAt_of_subring ↥(E₁ ⊔ E₂) ⊤ (fun x => by
      obtain ⟨⟨a, b⟩, h⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 ↥(E₁ ⊔ E₂))) x
      exact ⟨⟨a, trivial⟩, ⟨b, trivial⟩, nonZeroDivisors.coe_ne_zero b, h⟩) P hPne
  set a := (q - 1).factorization p with ha
  have hq1 : q - 1 ≠ 0 := by have := hq.two_le; omega
  have hd : p ^ a ∣ q - 1 := Nat.ordProj_dvd _ _
  obtain ⟨F, hFfin, hFab, hFd, hFe, hFl, hFh⟩ := NumberField.exists_subfield_cyclotomic_prime_of_dvd_sub_one (Ω := Ω) q hq (p ^ a) hd
  haveI := hFfin
  haveI := hFab
  obtain ⟨hLab, m, hLm⟩ := NumberField.sup_isAbelianGalois_finrank_prime_pow p hp E F k a hE hFd
  haveI := hLab
  have hLe : (Ideal.span {(q : ℤ)}).ramificationIdxIn (𝓞 ↥(E ⊔ F)) ∣ q - 1 :=
    NumberField.ramificationIdxIn_dvd_sub_one_of_isAbelianGalois_pow p q hp hq hqp (E ⊔ F) m hLm
  obtain ⟨E', hle, hE'fin, hE'ab, hE'dvd, hE'q, hE'l, hE'F⟩ :=
    NumberField.exists_inertia_field_split_of_isAbelianGalois_pow p q hp hq hqp (E ⊔ F) F le_sup_right m hLm hFd hFe hLe
  haveI := hE'fin
  obtain ⟨j, hj, hjeq⟩ := (Nat.dvd_prime_pow hp).1 (hLm ▸ hE'dvd)
  refine ⟨E', F, hE'fin, hE'ab, ⟨j, hjeq⟩, hE'q, ?_, hFh, ?_⟩
  · intro ℓ hℓ hE
    by_cases hlq : ℓ = q
    · subst hlq; exact hE'q
    · exact hE'l ℓ hℓ (hsup E F ℓ hℓ hE (hFl ℓ hℓ hlq))
  · calc E ≤ E ⊔ F := le_sup_left
      _ = E' ⊔ F := hE'F.symm
