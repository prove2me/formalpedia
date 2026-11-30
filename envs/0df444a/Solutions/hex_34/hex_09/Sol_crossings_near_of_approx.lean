-- Prove2me | solution 1 for crossings_near_of_approx
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:21:43.700685+00:00
-- url     : https://prove2.me/submissions/026af3f3-017c-434d-92ee-54e5e9aebdbb

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_35.hex_ea.Thm_crossings_in_window
public import Theorems.hex_8b.hex_1d.Thm_inner_compress_gen
public import Theorems.hex_60.hex_79.Thm_compress_gen_isSelfAdjoint
public import Theorems.hex_d7.hex_f7.Thm_norm_sub_smul_le_of_approx
public import Theorems.hex_16.hex_15.Thm_apply_ne_zero_of_approx

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Module Set Metric Filter Topology Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
theorem _root_.solution {ι : F →L[ℂ] E} {π : E →L[ℂ] F}
    (hadj : ∀ x y, ⟪ι x, y⟫_ℂ = ⟪x, π y⟫_ℂ) (hπι : ∀ x, π (ι x) = x)
    {V : ℝ → F →L[ℂ] F} {U L : ℝ → E →L[ℂ] E} {b ε δ h c α t₀ : ℝ}
    (hVu : ∀ t ∈ Icc 0 b, V t ∈ unitary (F →L[ℂ] F))
    (hVd : ∀ t ∈ Icc 0 b, HasDerivWithinAt V (I • (V t * (π ∘L L t ∘L ι))) (Icc 0 b) t)
    (hLp : ∀ t ∈ Icc 0 b, IsPosTraceClass (L t))
    (hclose : ∀ t ∈ Icc 0 b, ‖ι ∘L V t ∘L π + (1 - ι ∘L π) - U t‖ ≤ ε)
    (hwin : Icc (t₀ - h) (t₀ + h) ⊆ Icc 0 b) (hh : 0 < h) (hδ : 0 < δ) (hεc : ε < c)
    (hεδ : ε ^ 2 < 2 - 2 * Real.cos δ)
    (hA : ∀ t ∈ Icc (t₀ - h) (t₀ + h), ∀ x, c * ‖x‖ ≤ ‖(U t - exp ((α + δ : ℝ) * I) • 1) x‖)
    (hB : ∀ θ ∈ Icc α (α + δ), ∀ x, c * ‖x‖ ≤ ‖(U (t₀ - h) - exp ((θ : ℂ) * I) • 1) x‖)
    (hB' : ∀ θ ∈ Icc (α - δ) α, ∀ x, c * ‖x‖ ≤ ‖(U (t₀ + h) - exp ((θ : ℂ) * I) • 1) x‖)
    (K₀ : Submodule ℂ E) [FiniteDimensional ℂ K₀] (hK₀K : ∀ v ∈ K₀, ι (π v) = v)
    (hK₀ : ∀ v ∈ K₀, (U t₀ - exp (α * I) • 1) v = 0) :
    ∃ s : Finset ℝ, ↑s ⊆ Ioo (t₀ - h) (t₀ + h) ∧
      (finrank ℂ K₀ : ℕ∞) ≤ ∑ t ∈ s, crossingMult V α t := by
  have hl : t₀ - h ∈ Icc (t₀ - h) (t₀ + h) := ⟨le_rfl, by linarith⟩
  have hr : t₀ + h ∈ Icc (t₀ - h) (t₀ + h) := ⟨by linarith, le_rfl⟩
  have hb : t₀ + h ≤ b := (hwin hr).2
  have h0 : 0 ≤ t₀ - h := (hwin hl).1
  set Y : Submodule ℂ F := K₀.comap (ι : F →ₗ[ℂ] E) with hY
  have hYrank : finrank ℂ K₀ ≤ finrank ℂ Y := by
    let f : K₀ →ₗ[ℂ] Y :=
      { toFun := fun v => ⟨π v, by
          show ι (π v) ∈ K₀
          rw [hK₀K v v.2]; exact v.2⟩
        map_add' := fun v w => by ext; simp
        map_smul' := fun a v => by ext; simp }
    refine LinearMap.finrank_le_finrank_of_injective (f := f) fun v w hvw => ?_
    have h1 : π v = π w := congrArg Subtype.val hvw
    have h2 := congrArg ι h1
    rw [hK₀K v v.2, hK₀K w w.2] at h2
    exact Subtype.ext h2
  have hVc : ContinuousOn V (Icc (t₀ - h) (t₀ + h)) := fun t ht =>
    ((hVd t (hwin ht)).continuousWithinAt).mono hwin
  have hVd' : ∀ t ∈ Ico (t₀ - h) (t₀ + h),
      HasDerivWithinAt V (I • (V t * (π ∘L L t ∘L ι))) (Ici t) t := fun t ht =>
    (hVd t (hwin (Ico_subset_Icc_self ht))).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE (lt_of_lt_of_le ht.2 hb))
        (Icc_subset_Icc_left (h0.trans ht.1)))
  have hAs : ∀ t ∈ Ico (t₀ - h) (t₀ + h), IsSelfAdjoint (π ∘L L t ∘L ι) := fun t ht =>
    compress_gen_isSelfAdjoint hadj (hLp t (hwin (Ico_subset_Icc_self ht))).1.isSelfAdjoint
  have hApos : ∀ t ∈ Ico (t₀ - h) (t₀ + h), ∀ x : F,
      0 ≤ RCLike.re ⟪x, (π ∘L L t ∘L ι) x⟫_ℂ := fun t ht x => by
    rw [inner_compress_gen hadj]
    exact (hLp t (hwin (Ico_subset_Icc_self ht))).1.re_inner_nonneg_right _
  have hgA : ∀ t ∈ Icc (t₀ - h) (t₀ + h), ∀ y : F, y ≠ 0 →
      (V t - exp ((α + δ : ℝ) * I) • 1) y ≠ 0 := fun t ht y hy =>
    apply_ne_zero_of_approx hadj hπι (V t) (U t) (hclose t (hwin ht)) hεc (hA t ht) y hy
  have hgB : ∀ θ ∈ Icc α (α + δ), ∀ y : F, y ≠ 0 →
      (V (t₀ - h) - exp ((θ : ℂ) * I) • 1) y ≠ 0 := fun θ hθ y hy =>
    apply_ne_zero_of_approx hadj hπι (V (t₀ - h)) (U (t₀ - h)) (hclose _ (hwin hl)) hεc
      (hB θ hθ) y hy
  have hgB' : ∀ θ ∈ Icc (α - δ) α, ∀ y : F, y ≠ 0 →
      (V (t₀ + h) - exp ((θ : ℂ) * I) • 1) y ≠ 0 := fun θ hθ y hy =>
    apply_ne_zero_of_approx hadj hπι (V (t₀ + h)) (U (t₀ + h)) (hclose _ (hwin hr)) hεc
      (hB' θ hθ) y hy
  have hYa : ∀ y ∈ Y, ‖(V t₀ - exp (α * I) • 1) y‖ ≤ ε * ‖y‖ := fun y hy => by
    have h1 := (norm_sub_smul_le_of_approx hadj hπι (V t₀) (U t₀)
      (hclose t₀ (hwin ⟨by linarith, by linarith⟩)) (exp (α * I)) y).2
    rwa [hK₀ (ι y) hy, norm_zero, zero_add] at h1
  obtain ⟨s, hs, hcount⟩ := crossings_in_window (n := finrank ℂ F) rfl
    (by linarith : t₀ - h ≤ t₀) (by linarith : t₀ ≤ t₀ + h)
    (fun t ht => hVu t (hwin ht)) hVc hVd' hAs hApos hδ hgA hgB hgB' hεδ Y hYa
  exact ⟨s, hs, le_trans (by exact_mod_cast hYrank) hcount⟩
