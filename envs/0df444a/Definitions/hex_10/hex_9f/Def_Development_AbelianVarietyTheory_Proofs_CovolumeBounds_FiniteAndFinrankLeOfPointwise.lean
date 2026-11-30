-- Prove2me | Definitions.hex_10.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FiniteAndFinrankLeOfPointwise
-- name    : Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FiniteAndFinrankLeOfPointwise
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T09:33:11.435436+00:00
-- url     : https://prove2.me/theorems/109fb59d-3c0b-5e85-83a6-9f49efc3984c
-- title:
--   Finite And Finrank Le Of Pointwise
-- statement:
--   Definitions and structural lemmas for Finite And Finrank Le Of Pointwise, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/FiniteAndFinrankLeOfPointwise.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Module
open scoped InnerProductSpace BigOperators
namespace GlobalTheory.Bergman
section Pointwise
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
theorem norm_sq_le_sum_mul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (b : OrthonormalBasis ι ℂ V) (l : V →ₗ[ℂ] E) (f : V) :
    ‖l f‖ ^ 2 ≤ (∑ i, ‖l (b i)‖ ^ 2) * ‖f‖ ^ 2 := by
  have h1 : l f = ∑ i, ⟪b i, f⟫_ℂ • l (b i) := by
    conv_lhs => rw [← b.sum_repr' f]
    simp [map_sum, map_smul]
  have h2 : ‖l f‖ ≤ ∑ i, ‖l (b i)‖ * ‖⟪b i, f⟫_ℂ‖ := by
    rw [h1]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [norm_smul, mul_comm]
  have h3 : ∑ i, ‖⟪b i, f⟫_ℂ‖ ^ 2 = ‖f‖ ^ 2 := b.sum_sq_norm_inner_right f
  calc ‖l f‖ ^ 2 ≤ (∑ i, ‖l (b i)‖ * ‖⟪b i, f⟫_ℂ‖) ^ 2 := by gcongr
    _ ≤ (∑ i, ‖l (b i)‖ ^ 2) * ∑ i, ‖⟪b i, f⟫_ℂ‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by rw [h3]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
theorem sum_norm_sq_eq (b : OrthonormalBasis ι ℂ V) (c : OrthonormalBasis κ ℂ V)
    (l : V →ₗ[ℂ] E) : ∑ i, ‖l (b i)‖ ^ 2 = ∑ j, ‖l (c j)‖ ^ 2 := by
  have key : ∑ i, ⟪l (b i), l (b i)⟫_ℂ = ∑ j, ⟪l (c j), l (c j)⟫_ℂ := by
    have hb : ∀ i, ⟪l (b i), l (b i)⟫_ℂ = ∑ j, ⟪b i, c j⟫_ℂ * ⟪l (c j), l (b i)⟫_ℂ := by
      intro i
      conv_lhs => enter [2]; rw [← c.sum_repr' (b i)]
      simp [map_sum, map_smul, sum_inner, inner_smul_left, mul_comm]
    have hc : ∀ j, ⟪l (c j), l (c j)⟫_ℂ = ∑ i, ⟪b i, c j⟫_ℂ * ⟪l (c j), l (b i)⟫_ℂ := by
      intro j
      conv_lhs => enter [3]; rw [← b.sum_repr' (c j)]
      simp [map_sum, map_smul, inner_sum, inner_smul_right]
    simp_rw [hb, hc]
    exact Finset.sum_comm
  simp_rw [inner_self_eq_norm_sq_to_K] at key
  exact_mod_cast key
end Pointwise
section Hilbert
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
variable {E : X → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
theorem integral_sum_eq_finrank' {ι : Type*} [Fintype ι] (l : ∀ x, V →ₗ[ℂ] E x)
    (hint : ∀ f, Integrable (fun x => ‖l x f‖ ^ 2) μ)
    (hnorm : ∀ f, ‖f‖ ^ 2 = ∫ x, ‖l x f‖ ^ 2 ∂μ) (b : OrthonormalBasis ι ℂ V) :
    ∫ x, ∑ i, ‖l x (b i)‖ ^ 2 ∂μ = finrank ℂ V := by
  rw [integral_finset_sum _ fun i _ => hint (b i)]
  simp_rw [← hnorm, b.orthonormal.1]
  simp [finrank_eq_card_basis b.toBasis]
theorem sum_eq_finrank_of_homogeneous' [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι]
    (l : ∀ x, V →ₗ[ℂ] E x) (hint : ∀ f, Integrable (fun x => ‖l x f‖ ^ 2) μ)
    (hnorm : ∀ f, ‖f‖ ^ 2 = ∫ x, ‖l x f‖ ^ 2 ∂μ)
    (hhom : ∀ x y, ∃ u : V →ₗ[ℂ] V, (∀ f, ‖u f‖ = ‖f‖) ∧ ∀ f, ‖l y (u f)‖ = ‖l x f‖)
    (b : OrthonormalBasis ι ℂ V) (x : X) :
    ∑ i, ‖l x (b i)‖ ^ 2 = finrank ℂ V := by
  haveI : FiniteDimensional ℂ V := Module.Finite.of_basis b.toBasis
  have hconst : ∀ y, ∑ i, ‖l y (b i)‖ ^ 2 = ∑ i, ‖l x (b i)‖ ^ 2 := by
    intro y
    obtain ⟨u, hu, hl⟩ := hhom x y
    let u' : V ≃ₗᵢ[ℂ] V := (⟨u, hu⟩ : V →ₗᵢ[ℂ] V).toLinearIsometryEquiv rfl
    rw [sum_norm_sq_eq b (b.map u') (l y)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hl]
    rfl
  rw [← integral_sum_eq_finrank' l hint hnorm b]
  simp_rw [hconst]
  simp
end Hilbert
section Plain
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
variable {E : X → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
theorem integrable_inner (l : ∀ x, V →ₗ[ℂ] E x)
    (hint : ∀ f, Integrable (fun x => ‖l x f‖ ^ 2) μ) (f g : V) :
    Integrable (fun x => ⟪l x f, l x g⟫_ℂ) μ := by
  have hc : ∀ f, Integrable (fun x => ((‖l x f‖ : ℂ)) ^ 2) μ := fun f => by
    have := (hint f).ofReal (𝕜 := ℂ)
    simpa using this
  have : (fun x => ⟪l x f, l x g⟫_ℂ) = fun x =>
      (((‖l x (f + g)‖ : ℂ)) ^ 2 - ((‖l x (f - g)‖ : ℂ)) ^ 2 +
        (((‖l x (f - Complex.I • g)‖ : ℂ)) ^ 2 - ((‖l x (f + Complex.I • g)‖ : ℂ)) ^ 2)
          * Complex.I) / 4 := by
    funext x
    simpa using inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) (l x f) (l x g)
  rw [this]
  exact (((hc _).sub (hc _)).add (((hc _).sub (hc _)).mul_const _)).div_const _
theorem integral_inner_self (l : ∀ x, V →ₗ[ℂ] E x) (f : V) :
    ∫ x, ⟪l x f, l x f⟫_ℂ ∂μ = ((∫ x, ‖l x f‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  simp [inner_self_eq_norm_sq_to_K]
@[reducible] noncomputable def l2InnerCore (μ : Measure X) (l : ∀ x, V →ₗ[ℂ] E x)
    (hint : ∀ f, Integrable (fun x => ‖l x f‖ ^ 2) μ)
    (hpos : ∀ f, ∫ x, ‖l x f‖ ^ 2 ∂μ = 0 → f = 0) : InnerProductSpace.Core ℂ V where
  inner f g := ∫ x, ⟪l x f, l x g⟫_ℂ ∂μ
  conj_inner_symm f g := by
    rw [← integral_conj]
    simp
  re_inner_nonneg f := by
    rw [integral_inner_self]
    simpa using integral_nonneg fun x => by positivity
  add_left f g h := by
    rw [← integral_add (integrable_inner l hint _ _) (integrable_inner l hint _ _)]
    simp [inner_add_left]
  smul_left f g c := by
    rw [← integral_const_mul]
    simp [inner_smul_left, mul_comm]
  definite f hf := by
    rw [integral_inner_self] at hf
    exact hpos f (by exact_mod_cast hf)
theorem l2_inner_product_norm_sq_eq_integral (l : ∀ x, V →ₗ[ℂ] E x)
    (hint : ∀ f, Integrable (fun x => ‖l x f‖ ^ 2) μ)
    (hpos : ∀ f, ∫ x, ‖l x f‖ ^ 2 ∂μ = 0 → f = 0) (f : V) :
    letI := (l2InnerCore μ l hint hpos).toNormedAddCommGroup
    ‖f‖ ^ 2 = ∫ x, ‖l x f‖ ^ 2 ∂μ := by
  letI := (l2InnerCore μ l hint hpos).toNormedAddCommGroup
  letI : InnerProductSpace ℂ V := InnerProductSpace.ofCore (l2InnerCore μ l hint hpos).toCore
  have h : ⟪f, f⟫_ℂ = ∫ x, ⟪l x f, l x f⟫_ℂ ∂μ := rfl
  rw [integral_inner_self, inner_self_eq_norm_sq_to_K] at h
  exact Complex.ofReal_injective (by simpa using h)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem exists_orthonormal_basis [FiniteDimensional ℂ V] (l : ∀ x, V →ₗ[ℂ] E x)
    (hint : ∀ f, Integrable (fun x => ‖l x f‖ ^ 2) μ)
    (hpos : ∀ f, ∫ x, ‖l x f‖ ^ 2 ∂μ = 0 → f = 0) :
    ∃ b : Basis (Fin (finrank ℂ V)) ℂ V,
      ∀ i j, ∫ x, ⟪l x (b i), l x (b j)⟫_ℂ ∂μ = if i = j then 1 else 0 := by
  letI := (l2InnerCore μ l hint hpos).toNormedAddCommGroup
  letI : InnerProductSpace ℂ V := InnerProductSpace.ofCore (l2InnerCore μ l hint hpos).toCore
  exact ⟨(stdOrthonormalBasis ℂ V).toBasis,
    orthonormal_iff_ite.1 (stdOrthonormalBasis ℂ V).orthonormal⟩
theorem norm_sq_le_bergman_mul (l : ∀ x, V →ₗ[ℂ] E x)
    (hint : ∀ f, Integrable (fun x => ‖l x f‖ ^ 2) μ)
    (hpos : ∀ f, ∫ x, ‖l x f‖ ^ 2 ∂μ = 0 → f = 0) (b : Basis ι ℂ V)
    (hb : ∀ i j, ∫ x, ⟪l x (b i), l x (b j)⟫_ℂ ∂μ = if i = j then 1 else 0) (f : V) (x : X) :
    ‖l x f‖ ^ 2 ≤ (∑ i, ‖l x (b i)‖ ^ 2) * ∫ y, ‖l y f‖ ^ 2 ∂μ := by
  letI := (l2InnerCore μ l hint hpos).toNormedAddCommGroup
  letI : InnerProductSpace ℂ V := InnerProductSpace.ofCore (l2InnerCore μ l hint hpos).toCore
  have := norm_sq_le_sum_mul (b.toOrthonormalBasis (orthonormal_iff_ite.2 hb)) (l x) f
  rw [l2_inner_product_norm_sq_eq_integral l hint hpos f] at this
  simpa using this
section Transitive
variable {G : Type*} [Group G] [MulAction G X] [MulAction.IsPretransitive G X]
  [MeasurableConstSMul G X] [SMulInvariantMeasure G X μ] [IsProbabilityMeasure μ]
theorem bergman_eq_finrank_of_transitive (l : ∀ x, V →ₗ[ℂ] E x)
    (hint : ∀ f, Integrable (fun x => ‖l x f‖ ^ 2) μ)
    (hpos : ∀ f, ∫ x, ‖l x f‖ ^ 2 ∂μ = 0 → f = 0)
    (ρ : G → V →ₗ[ℂ] V) (hρ : ∀ g x f, ‖l (g • x) (ρ g f)‖ = ‖l x f‖) (b : Basis ι ℂ V)
    (hb : ∀ i j, ∫ x, ⟪l x (b i), l x (b j)⟫_ℂ ∂μ = if i = j then 1 else 0) (x : X) :
    ∑ i, ‖l x (b i)‖ ^ 2 = finrank ℂ V := by
  letI := (l2InnerCore μ l hint hpos).toNormedAddCommGroup
  letI : InnerProductSpace ℂ V := InnerProductSpace.ofCore (l2InnerCore μ l hint hpos).toCore
  have := sum_eq_finrank_of_homogeneous' l hint (l2_inner_product_norm_sq_eq_integral l hint hpos) ?_
    (b.toOrthonormalBasis (orthonormal_iff_ite.2 hb)) x
  · simpa using this
  intro x y
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x y
  refine ⟨ρ g, fun f => ?_, hρ g x⟩
  rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, l2_inner_product_norm_sq_eq_integral l hint hpos,
    l2_inner_product_norm_sq_eq_integral l hint hpos, ← integral_smul_eq_self (μ := μ) _ (g := g)]
  simp_rw [hρ]
theorem norm_sq_le_finrank_mul [FiniteDimensional ℂ V] (l : ∀ x, V →ₗ[ℂ] E x)
    (hint : ∀ f, Integrable (fun x => ‖l x f‖ ^ 2) μ)
    (hpos : ∀ f, ∫ x, ‖l x f‖ ^ 2 ∂μ = 0 → f = 0)
    (ρ : G → V →ₗ[ℂ] V) (hρ : ∀ g x f, ‖l (g • x) (ρ g f)‖ = ‖l x f‖) (f : V) (x : X) :
    ‖l x f‖ ^ 2 ≤ finrank ℂ V * ∫ y, ‖l y f‖ ^ 2 ∂μ := by
  obtain ⟨b, hb⟩ := exists_orthonormal_basis l hint hpos
  rw [← bergman_eq_finrank_of_transitive l hint hpos ρ hρ b hb x]
  exact norm_sq_le_bergman_mul l hint hpos b hb f x
end Transitive
end Plain
section Seminorm
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
end Seminorm
section Functions
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
variable [IsProbabilityMeasure μ]
theorem norm_sq_le_finrank_mul_fun {G : Type*} [Group G] [MulAction G X]
    [MulAction.IsPretransitive G X] [MeasurableConstSMul G X] [SMulInvariantMeasure G X μ]
    (V : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ V]
    (hint : ∀ f ∈ V, Integrable (fun x => ‖f x‖ ^ 2) μ)
    (hpos : ∀ f ∈ V, ∫ x, ‖f x‖ ^ 2 ∂μ = 0 → f = 0)
    (hG : ∀ g : G, ∀ f ∈ V, (fun x => f (g • x)) ∈ V) {f : X → ℂ} (hf : f ∈ V) (x : X) :
    ‖f x‖ ^ 2 ≤ finrank ℂ V * ∫ y, ‖f y‖ ^ 2 ∂μ :=
  norm_sq_le_finrank_mul (E := fun _ => ℂ) (G := G)
    (fun x => (LinearMap.proj x).comp V.subtype) (fun f => hint f f.2)
    (fun f hf => Subtype.ext (hpos f f.2 hf))
    (fun g => (LinearMap.funLeft ℂ ℂ fun x => g⁻¹ • x).restrict fun f hf => hG g⁻¹ f hf)
    (fun g x f => by
      change ‖(f : X → ℂ) (g⁻¹ • g • x)‖ = ‖(f : X → ℂ) x‖
      rw [inv_smul_smul]) ⟨f, hf⟩ x
end Functions
example (f : Fin 2 → ℂ) (x : Fin 2) :
    ‖f x‖ ^ 2 ≤ finrank ℂ (⊤ : Submodule ℂ (Fin 2 → ℂ)) *
      ∫ y, ‖f y‖ ^ 2 ∂((2 : ENNReal)⁻¹ • (Measure.count : Measure (Fin 2))) := by
  haveI : IsProbabilityMeasure ((2 : ENNReal)⁻¹ • (Measure.count : Measure (Fin 2))) :=
    ⟨by simp [ENNReal.inv_mul_cancel]⟩
  haveI : MeasurableConstSMul (Equiv.Perm (Fin 2)) (Fin 2) := ⟨fun _ => measurable_from_top⟩
  haveI : SMulInvariantMeasure (Equiv.Perm (Fin 2)) (Fin 2) (Measure.count : Measure (Fin 2)) :=
    ⟨fun g s _ => by
      rw [Measure.count_apply MeasurableSet.of_discrete, Measure.count_apply MeasurableSet.of_discrete]
      exact congrArg _ (Set.encard_preimage_of_bijective g.bijective s)⟩
  refine norm_sq_le_finrank_mul_fun (G := Equiv.Perm (Fin 2)) ⊤ (fun _ _ => Integrable.of_finite)
    (fun f _ hf => ?_) (fun _ _ _ => trivial) trivial x
  rw [integral_smul_measure, integral_count] at hf
  simp only [Fin.sum_univ_two, smul_eq_mul, mul_eq_zero] at hf
  have h : ‖f 0‖ ^ 2 + ‖f 1‖ ^ 2 = 0 := hf.resolve_left (by simp)
  have h0 : ‖f 0‖ = 0 := by nlinarith [norm_nonneg (f 0), norm_nonneg (f 1)]
  have h1 : ‖f 1‖ = 0 := by nlinarith [norm_nonneg (f 0), norm_nonneg (f 1)]
  ext i
  fin_cases i
  · simpa using h0
  · simpa using h1
end GlobalTheory.Bergman


