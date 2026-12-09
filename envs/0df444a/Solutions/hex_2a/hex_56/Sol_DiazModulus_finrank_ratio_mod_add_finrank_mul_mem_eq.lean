-- Prove2me | solution 1 for DiazModulus.finrank_ratio_mod_add_finrank_mul_mem_eq
-- status  : ACCEPTED   (prove)
-- author  : @carlok
-- created : 2026-12-09T13:32:24.161354+00:00
-- url     : https://prove2.me/submissions/ce9efdb4-67c5-46d2-a275-9b93f0130575

import Mathlib

open Polynomial

namespace DiazModulus

/-- Step 3, first bullet: `dim S + dim K_w = dim F`, `S = F/f₀ mod w`,
`K_w = {z ∈ P_{m−ρ} : wz ∈ F}`. -/
theorem finrank_ratio_mod_add_finrank_mul_mem_eq {k : Type*} [Field k] (m ρ : ℕ) (F : Submodule k k[X]) (hF : F ≤ degreeLT k (m + 1))
    (w f₀ : k[X]) (hw : w ≠ 0) (hρ : w.natDegree = ρ) (hf₀ : IsCoprime f₀ w)
    (S : Submodule k (AdjoinRoot w)) (hS : ∀ s : AdjoinRoot w, s ∈ S ↔ ∃ f ∈ F, AdjoinRoot.mk w f = s * AdjoinRoot.mk w f₀)
    (Kw : Submodule k k[X]) (hKw : ∀ z : k[X], z ∈ Kw ↔ z ∈ degreeLT k (m + 1 - ρ) ∧ w * z ∈ F) :
    Module.finrank k S + Module.finrank k Kw = Module.finrank k F := by
  classical
  haveI : FiniteDimensional k F := Submodule.finiteDimensional_of_le hF
  obtain ⟨a, b, hab⟩ := hf₀
  set v : AdjoinRoot w := AdjoinRoot.mk w a with hv
  have hvu : v * AdjoinRoot.mk w f₀ = 1 := by
    have h := congrArg (AdjoinRoot.mk w) hab
    simp only [map_add, map_mul, AdjoinRoot.mk_self, mul_zero, add_zero, map_one] at h
    exact h
  set φ : k[X] →ₗ[k] AdjoinRoot w := (LinearMap.mulLeft k v).comp (AdjoinRoot.mkₐ w).toLinearMap
    with hφ
  have hφa : ∀ f, φ f = v * AdjoinRoot.mk w f := fun f => rfl
  set g : F →ₗ[k] AdjoinRoot w := φ.domRestrict F with hg
  -- range
  have hrange : LinearMap.range g = S := by
    ext s
    rw [hg, LinearMap.range_domRestrict, Submodule.mem_map, hS]
    constructor
    · rintro ⟨f, hf, rfl⟩
      refine ⟨f, hf, ?_⟩
      rw [hφa, mul_comm v, mul_assoc, hvu, mul_one]
    · rintro ⟨f, hf, hfs⟩
      refine ⟨f, hf, ?_⟩
      rw [hφa, hfs, mul_comm s, ← mul_assoc, hvu, one_mul]
  -- kernel
  let L : Kw →ₗ[k] F := LinearMap.codRestrict F ((LinearMap.mulLeft k w).comp Kw.subtype)
    (fun z => ((hKw z.1).1 z.2).2)
  have hLinj : Function.Injective L := by
    intro z₁ z₂ h
    have h' : w * z₁.1 = w * z₂.1 := congrArg Subtype.val h
    exact Subtype.ext (mul_left_cancel₀ hw h')
  have hker : LinearMap.range L = LinearMap.ker g := by
    ext ⟨f, hf⟩
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · rintro ⟨z, hz⟩
      have hz' : w * z.1 = f := congrArg Subtype.val hz
      rw [hg, LinearMap.domRestrict_apply, hφa]
      simp only
      rw [← hz', map_mul, AdjoinRoot.mk_self, zero_mul, mul_zero]
    · intro h0
      rw [hg, LinearMap.domRestrict_apply, hφa] at h0
      have hmk : AdjoinRoot.mk w f = 0 := by
        have := congrArg (fun x => AdjoinRoot.mk w f₀ * x) h0
        simp only [mul_zero] at this
        rw [← mul_assoc, mul_comm (AdjoinRoot.mk w f₀), hvu, one_mul] at this
        exact this
      obtain ⟨z, rfl⟩ := (AdjoinRoot.mk_eq_zero).1 hmk
      have hzK : z ∈ Kw := by
        rw [hKw]
        refine ⟨?_, hf⟩
        rw [Polynomial.mem_degreeLT]
        by_cases hz : z = 0
        · simp [hz]
        · have hfd := hF hf
          rw [Polynomial.mem_degreeLT] at hfd
          have hwz : w * z ≠ 0 := mul_ne_zero hw hz
          rw [← Polynomial.natDegree_lt_iff_degree_lt hwz, Polynomial.natDegree_mul hw hz] at hfd
          rw [← Polynomial.natDegree_lt_iff_degree_lt hz]
          omega
      exact ⟨⟨z, hzK⟩, rfl⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker g
  rw [hrange, ← hker, LinearMap.finrank_range_of_inj hLinj] at h1
  exact h1

end DiazModulus

open Polynomial in
open DiazModulus in
theorem solution {k : Type*} [Field k] (m ρ : ℕ) (F : Submodule k k[X]) (hF : F ≤ degreeLT k (m + 1))
    (w f₀ : k[X]) (hw : w ≠ 0) (hρ : w.natDegree = ρ) (hf₀ : IsCoprime f₀ w)
    (S : Submodule k (AdjoinRoot w)) (hS : ∀ s : AdjoinRoot w, s ∈ S ↔ ∃ f ∈ F, AdjoinRoot.mk w f = s * AdjoinRoot.mk w f₀)
    (Kw : Submodule k k[X]) (hKw : ∀ z : k[X], z ∈ Kw ↔ z ∈ degreeLT k (m + 1 - ρ) ∧ w * z ∈ F) :
    Module.finrank k S + Module.finrank k Kw = Module.finrank k F :=
  DiazModulus.finrank_ratio_mod_add_finrank_mul_mem_eq m ρ F hF w f₀ hw hρ hf₀ S hS Kw hKw
