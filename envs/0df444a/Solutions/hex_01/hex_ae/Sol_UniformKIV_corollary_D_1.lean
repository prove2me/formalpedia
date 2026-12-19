-- Prove2me | solution 1 for UniformKIV.corollary_D_1
-- status  : ACCEPTED   (disprove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:45:54.929575+00:00
-- url     : https://prove2.me/submissions/612eb7d1-6747-4af1-a0ef-9b6cf08e1370

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral
import Definitions.hex_39.hex_8e.Def_UniformKIV_Gaussian
import Definitions.hex_cd.hex_87.Def_UniformKIV_Model
import Definitions.hex_cd.hex_48.Def_UniformKIV_Estimator
import Definitions.hex_aa.hex_d2.Def_UniformKIV_Rates

open scoped InnerProductSpace Matrix
open MeasureTheory UniformKIV

universe u v w z

noncomputable local instance : InnerProductSpace ℝ (ULift.{w} ℝ) where
  inner x y := x.down * y.down
  norm_sq_eq_re_inner x := by
    change ‖x.down‖ ^ 2 = x.down * x.down
    rw [Real.norm_eq_abs, sq_abs, sq]
  conj_inner_symm x y := mul_comm _ _
  add_left x y z := add_mul x.down y.down z.down
  smul_left x y r := mul_assoc r x.down y.down

private lemma scalar_power (A : ULift.{w} ℝ →L[ℝ] ULift.{w} ℝ)
    (h : ∀ x, A x = (64 : ℝ) • x) (x : ULift.{w} ℝ) : rpowApply A 1 x = A x := by
  have basis : ∃ (s : Set (ULift.{w} ℝ)) (b : HilbertBasis s ℝ (ULift.{w} ℝ)),
      ∀ i : s, A (b i) = ⟪b i, A (b i)⟫_ℝ • b i := by
    obtain ⟨s, b, _⟩ := exists_hilbertBasis ℝ (ULift.{w} ℝ)
    refine ⟨s, b, fun i => ?_⟩
    rw [h, real_inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i]
    norm_num
  unfold rpowApply
  rw [dif_pos basis]
  let b := basis.choose_spec.choose
  have hsum := (b.hasSum_repr x).mapL A
  refine Eq.trans (tsum_congr (g := fun i => A (b.repr x i • b i)) ?_) hsum.tsum_eq
  intro i
  rw [map_smul, HilbertBasis.repr_apply_apply, Real.rpow_one, mul_comm, mul_smul]
  exact congrArg (⟪b i, x⟫_ℝ • ·) (basis.choose_spec.choose_spec i).symm

private theorem uniformCounterexample : ¬ (∀ {𝒵 : Type u} {𝒳 : Type v}
    {Hx : Type w} {Hz : Type z} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) (κx κz σbar : ℝ) (hM : Standing M κx κz σbar)
    (α : ℝ) (w0 : Hx) (hA1 : SourceCond M α w0) (β r : ℝ) (hA2 : LinkCond M β r)
    (cδ : ℝ) (hcδ0 : 0 ≤ cδ) (hcδ1 : cδ < 1)
    (μ lam : ℝ) (hμ : 0 < μ) (hμlam : μ ≤ lam) (hlam1 : lam ≤ 1)
    (hδ : r * μ ^ β ≤ cδ * lam ^ ((1 : ℝ) / 2)),
    (∀ ι : ℝ, 0 < ι → lam = μ ^ ι → (α ≤ 1 / 2 → 1 / (2 * α + 1) ≤ ι) → (1 / 2 < α → 1 / 2 ≤ ι) →
        (∀ᵐ o ∂M.P, ‖U M μ lam o‖ ≤ aD6 M κx κz σbar μ lam) ∧
          aD6 M κx κz σbar μ lam ≤ MtildeIota κx κz σbar α cδ ‖w0‖ / Real.sqrt (μ * lam)) ∧
      (∀ C : ℝ, 1 ≤ C → μ = lam / C →
        (∀ᵐ o ∂M.P, ‖U M μ lam o‖ ≤ aD6 M κx κz σbar μ lam) ∧
          aD6 M κx κz σbar μ lam ≤ MtildeC κx κz σbar α cδ ‖w0‖ C / Real.sqrt (μ * lam))) := by
  intro claim
  let M : KIVModel (ULift.{u} Bool) (ULift.{v} Unit) (ULift.{w} ℝ) (ULift.{z} ℝ) :=
    { ψ := fun _ => ⟨8⟩
      ϕ := fun i => if i.down then ⟨1⟩ else 0
      P := Measure.dirac (⟨false⟩, ⟨()⟩, 512)
      h0 := ⟨64⟩ }
  have hr : resid M =ᵐ[M.P] 0 := by
    rw [Filter.EventuallyEq, show M.P = _ from rfl, ae_dirac_eq]
    change (512 : ℝ) - 64 * 8 = 0
    norm_num
  have hs : Standing M 8 1 1 := by
    refine ⟨by dsimp [M]; infer_instance, measurable_const, Measurable.of_discrete,
      by norm_num, by norm_num, by norm_num, fun x => ?_, fun i => ?_, ?_, ?_, ?_, ?_⟩
    · change ‖(8 : ℝ)‖ ≤ 8
      norm_num [Real.norm_eq_abs]
    · cases i with
      | up b => cases b <;> norm_num [M, ULift.norm_up, Real.norm_eq_abs]
    · suffices h : Submodule.span ℝ (Set.range M.ψ) = ⊤ by rw [h]; exact dense_univ
      apply Submodule.eq_top_iff'.mpr
      intro x
      have eq : x = (x.down / 8) • M.ψ ⟨()⟩ := by
        apply ULift.down_injective
        change x.down = x.down / 8 * 8
        ring
      rw [eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    · suffices h : Submodule.span ℝ (Set.range M.ϕ) = ⊤ by rw [h]; exact dense_univ
      apply Submodule.eq_top_iff'.mpr
      intro x
      have eq : x = x.down • M.ϕ ⟨true⟩ := by
        apply ULift.down_injective
        change x.down = x.down * 1
        ring
      rw [eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    · filter_upwards [hr] with o ho
      simp [ho]
    · simpa only [condExp_zero] using condExp_congr_ae (m := zSigma) hr
  have hS : S M = 0 := by
    unfold S
    dsimp [M]
    rw [integral_dirac]
    ext x
    simp [outer]
  have hT : ∀ x, T M x = (64 : ℝ) • x := by
    intro x
    let _ := hs.1
    have hz : zSigma ≤ (inferInstance : MeasurableSpace
        (ULift.{u} Bool × ULift.{v} Unit × ℝ)) := measurable_fst.comap_le
    have hc : cme M = fun _ => ULift.up (8 : ℝ) := condExp_const hz _
    unfold T
    rw [hc, integral_const, probReal_univ, one_smul]
    apply ULift.down_injective
    change 8 * x.down * 8 = 64 * x.down
    ring
  have hA : SourceCond M 1 ⟨1⟩ := by
    refine ⟨by norm_num, le_rfl, ?_⟩
    rw [scalar_power _ hT, hT]
    apply ULift.down_injective
    change (64 : ℝ) = 64 * 1
    ring
  have hL : LinkCond M 1 0 := by
    refine ⟨by norm_num, le_rfl, le_rfl, fun h g => ?_⟩
    simp [hS]
  have hbound := (claim M 8 1 1 hs 1 ⟨1⟩ hA 1 0 hL 0 le_rfl (by norm_num)
    1 1 (by norm_num) le_rfl le_rfl (by simp)).2 1 le_rfl (by simp) |>.2
  have hh : hml M 1 1 = 0 := by simp [hml, Tmu, hS]
  have hn : ‖M.h0‖ = 64 := by
    change ‖(64 : ℝ)‖ = 64
    norm_num [Real.norm_eq_abs]
  norm_num [aD6, biasNorm, projBias, hh, hS, MtildeC, specConst, KtildeAlpha, kap,
    hn, ULift.norm_up, Real.norm_eq_abs] at hbound

theorem solution : ¬ (∀ {𝒵 𝒳 Hx Hz : Type} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) (κx κz σbar : ℝ) (hM : Standing M κx κz σbar)
    (α : ℝ) (w0 : Hx) (hA1 : SourceCond M α w0) (β r : ℝ) (hA2 : LinkCond M β r)
    (cδ : ℝ) (hcδ0 : 0 ≤ cδ) (hcδ1 : cδ < 1)
    (μ lam : ℝ) (hμ : 0 < μ) (hμlam : μ ≤ lam) (hlam1 : lam ≤ 1)
    (hδ : r * μ ^ β ≤ cδ * lam ^ ((1 : ℝ) / 2)),
    (∀ ι : ℝ, 0 < ι → lam = μ ^ ι → (α ≤ 1 / 2 → 1 / (2 * α + 1) ≤ ι) → (1 / 2 < α → 1 / 2 ≤ ι) →
        (∀ᵐ o ∂M.P, ‖U M μ lam o‖ ≤ aD6 M κx κz σbar μ lam) ∧
          aD6 M κx κz σbar μ lam ≤ MtildeIota κx κz σbar α cδ ‖w0‖ / Real.sqrt (μ * lam)) ∧
      (∀ C : ℝ, 1 ≤ C → μ = lam / C →
        (∀ᵐ o ∂M.P, ‖U M μ lam o‖ ≤ aD6 M κx κz σbar μ lam) ∧
          aD6 M κx κz σbar μ lam ≤ MtildeC κx κz σbar α cδ ‖w0‖ C / Real.sqrt (μ * lam))) :=
  uniformCounterexample.{0,0,0,0}
