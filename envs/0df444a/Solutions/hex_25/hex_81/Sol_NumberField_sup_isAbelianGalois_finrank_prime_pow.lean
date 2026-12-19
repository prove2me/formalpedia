-- Prove2me | solution 1 for NumberField.sup_isAbelianGalois_finrank_prime_pow
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-19T02:20:19.637768+00:00
-- url     : https://prove2.me/submissions/1017e599-ff64-426e-ade5-c64c2b9b9d40

import Mathlib
set_option autoImplicit false
open NumberField

namespace SupAb

theorem main {Ω : Type*} [Field Ω] [Algebra ℚ Ω] (p : ℕ) (hp : p.Prime)
    (E₁ E₂ : IntermediateField ℚ Ω) [FiniteDimensional ℚ E₁] [FiniteDimensional ℚ E₂]
    [IsAbelianGalois ℚ E₁] [IsAbelianGalois ℚ E₂] (a b : ℕ)
    (h₁ : Module.finrank ℚ E₁ = p ^ a) (h₂ : Module.finrank ℚ E₂ = p ^ b) :
    IsAbelianGalois ℚ ↥(E₁ ⊔ E₂) ∧ ∃ j : ℕ, Module.finrank ℚ ↥(E₁ ⊔ E₂) = p ^ j := by
  have f₁ : FiniteDimensional ℚ E₁ := by convert ‹FiniteDimensional ℚ E₁› using 2
  have g₁ : IsAbelianGalois ℚ E₁ := by convert ‹IsAbelianGalois ℚ E₁› using 2
  have k₁ : Module.finrank ℚ E₁ = p ^ a := by convert h₁ using 2
  have f₂ : FiniteDimensional ℚ E₂ := by convert ‹FiniteDimensional ℚ E₂› using 2
  have g₂ : IsAbelianGalois ℚ E₂ := by convert ‹IsAbelianGalois ℚ E₂› using 2
  have k₂ : Module.finrank ℚ E₂ = p ^ b := by convert h₂ using 2
  have h1 : @Normal ℚ E₁ _ _ E₁.algebra' := by convert (inferInstance : IsGalois ℚ E₁).to_normal; exact Subsingleton.elim _ _
  have h2 : @Normal ℚ E₂ _ _ E₂.algebra' := by convert (inferInstance : IsGalois ℚ E₂).to_normal; exact Subsingleton.elim _ _
  haveI hN : Normal ℚ ↥(E₁ ⊔ E₂) := by
    convert IntermediateField.normal_sup ℚ _ E₁ E₂; exact Subsingleton.elim _ _
  haveI hG : IsGalois ℚ ↥(E₁ ⊔ E₂) := { to_normal := hN }
  haveI : FiniteDimensional ℚ ↥(E₁ ⊔ E₂) := inferInstance
  let M := E₁ ⊔ E₂
  have hle1 : E₁ ≤ M := le_sup_left
  have hle2 : E₂ ≤ M := le_sup_right
  -- restriction homomorphisms
  letI : Algebra E₁ M := (Subfield.inclusion (show E₁.toSubfield ≤ M.toSubfield from hle1) : E₁ →+* M).toAlgebra
  haveI : IsScalarTower ℚ E₁ M := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  letI : Algebra E₂ M := (Subfield.inclusion (show E₂.toSubfield ≤ M.toSubfield from hle2) : E₂ →+* M).toAlgebra
  haveI : IsScalarTower ℚ E₂ M := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let Φ₁ : (M ≃ₐ[ℚ] M) →* (E₁ ≃ₐ[ℚ] E₁) := AlgEquiv.restrictNormalHom E₁
  let Φ₂ : (M ≃ₐ[ℚ] M) →* (E₂ ≃ₐ[ℚ] E₂) := AlgEquiv.restrictNormalHom E₂
  let Φ : (M ≃ₐ[ℚ] M) →* (E₁ ≃ₐ[ℚ] E₁) × (E₂ ≃ₐ[ℚ] E₂) := MonoidHom.prod Φ₁ Φ₂
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_one]
    intro σ hσ
    have e1 : Φ₁ σ = 1 := congrArg Prod.fst hσ
    have e2 : Φ₂ σ = 1 := congrArg Prod.snd hσ
    have c1 : ∀ x : E₁, σ (algebraMap E₁ M x) = algebraMap E₁ M x := by
      intro x
      have := AlgEquiv.restrictNormal_commutes σ E₁ x
      have h' : σ.restrictNormal E₁ = 1 := e1
      rw [h'] at this
      simpa using this.symm
    have c2 : ∀ x : E₂, σ (algebraMap E₂ M x) = algebraMap E₂ M x := by
      intro x
      have := AlgEquiv.restrictNormal_commutes σ E₂ x
      have h' : σ.restrictNormal E₂ = 1 := e2
      rw [h'] at this
      simpa using this.symm
    let T : Subalgebra ℚ Ω :=
      { carrier := {x | ∃ h : x ∈ M, σ ⟨x, h⟩ = ⟨x, h⟩}
        mul_mem' := by
          rintro x y ⟨hx, ex⟩ ⟨hy, ey⟩
          refine ⟨M.mul_mem hx hy, ?_⟩
          show σ ((⟨x, hx⟩ : M) * ⟨y, hy⟩) = (⟨x, hx⟩ : M) * ⟨y, hy⟩
          rw [map_mul, ex, ey]
        add_mem' := by
          rintro x y ⟨hx, ex⟩ ⟨hy, ey⟩
          refine ⟨M.add_mem hx hy, ?_⟩
          show σ ((⟨x, hx⟩ : M) + ⟨y, hy⟩) = (⟨x, hx⟩ : M) + ⟨y, hy⟩
          rw [map_add, ex, ey]
        one_mem' := ⟨M.one_mem, show σ (1 : M) = 1 from map_one σ⟩
        zero_mem' := ⟨M.zero_mem, show σ (0 : M) = 0 from map_zero σ⟩
        algebraMap_mem' := fun r => ⟨M.algebraMap_mem r, by
          have e : (⟨algebraMap ℚ Ω r, M.algebraMap_mem r⟩ : M) = (r : M) := Subtype.ext (by simp)
          rw [e]; exact map_ratCast σ r⟩ }
    have hT1 : E₁.toSubalgebra ≤ T := by
      intro x hx
      exact ⟨hle1 hx, c1 ⟨x, hx⟩⟩
    have hT2 : E₂.toSubalgebra ≤ T := by
      intro x hx
      exact ⟨hle2 hx, c2 ⟨x, hx⟩⟩
    have hMT : M.toSubalgebra ≤ T := by
      rw [IntermediateField.sup_toSubalgebra_of_left]
      exact sup_le hT1 hT2
    ext m
    obtain ⟨h, hy⟩ := hMT m.2
    exact congrArg Subtype.val (show σ ⟨(m : Ω), h⟩ = ⟨(m : Ω), h⟩ from hy)
  have hcomm : ∀ σ τ : (M ≃ₐ[ℚ] M), σ * τ = τ * σ := by
    intro σ τ
    apply hinj
    rw [map_mul, map_mul]
    exact Prod.ext (IsMulCommutative.is_comm.comm _ _) (IsMulCommutative.is_comm.comm _ _)
  have hcard : Nat.card (M ≃ₐ[ℚ] M) ∣ Nat.card ((E₁ ≃ₐ[ℚ] E₁) × (E₂ ≃ₐ[ℚ] E₂)) := Subgroup.card_dvd_of_injective Φ hinj
  rw [Nat.card_prod] at hcard
  have k1 : Nat.card (E₁ ≃ₐ[ℚ] E₁) = p ^ a := by
    haveI : @FiniteDimensional ℚ E₁ _ _ Algebra.toModule := by convert f₁ using 2 <;> first | rfl | exact Subsingleton.elim _ _
    rw [IsGalois.card_aut_eq_finrank]
    convert h₁ using 2 <;> first | rfl | exact Subsingleton.elim _ _
  have k2 : Nat.card (E₂ ≃ₐ[ℚ] E₂) = p ^ b := by
    haveI : @FiniteDimensional ℚ E₂ _ _ Algebra.toModule := by convert f₂ using 2 <;> first | rfl | exact Subsingleton.elim _ _
    rw [IsGalois.card_aut_eq_finrank]
    convert h₂ using 2 <;> first | rfl | exact Subsingleton.elim _ _
  rw [k1, k2] at hcard
  refine ⟨{ is_comm := ⟨hcomm⟩ }, ?_⟩
  rw [← pow_add] at hcard
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).1 hcard
  refine ⟨j, ?_⟩
  haveI : @FiniteDimensional ℚ M _ _ Algebra.toModule := by convert (inferInstance : FiniteDimensional ℚ M) using 2 <;> first | rfl | exact Subsingleton.elim _ _
  have := IsGalois.card_aut_eq_finrank ℚ M
  convert this.symm.trans hj using 2 <;> first | rfl | exact Subsingleton.elim _ _

end SupAb

theorem solution {Ω : Type*} [Field Ω] [Algebra ℚ Ω] (p : ℕ) (hp : p.Prime)
    (E F : IntermediateField ℚ Ω) [FiniteDimensional ℚ E] [FiniteDimensional ℚ F]
    [IsAbelianGalois ℚ E] [IsAbelianGalois ℚ F] (k b : ℕ)
    (hE : Module.finrank ℚ E = p ^ k) (hF : Module.finrank ℚ F = p ^ b) :
    IsAbelianGalois ℚ ↥(E ⊔ F) ∧ ∃ m : ℕ, Module.finrank ℚ ↥(E ⊔ F) = p ^ m :=
  SupAb.main p hp E F k b hE hF
