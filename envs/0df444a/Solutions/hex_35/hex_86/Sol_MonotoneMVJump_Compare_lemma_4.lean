-- Prove2me | solution 1 for MonotoneMVJump.Compare.lemma_4
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T02:45:55.522009+00:00
-- url     : https://prove2.me/submissions/7f6ac80e-4fe6-4d9d-a2f3-e09b9c365950
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_0a.hex_e6.Def_MonotoneMVJump_Compare_PDE
import Theorems.hex_9a.hex_75.Thm_MonotoneMVJump_Compare_eq_39
import Theorems.hex_08.hex_99.Thm_MonotoneMVJump_Compare_rep_37
import Theorems.hex_6f.hex_53.Thm_MonotoneMVJump_Compare_moments_RT
import Theorems.hex_2d.hex_77.Thm_MonotoneMVJump_Compare_R_T_nonneg_iff_assumption1

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace MonotoneMVJump.Compare.T8Aux

/-- `(−1/f)'/(−1/f) = −f'/f` at a point where `f ≠ 0`, with Mathlib's `deriv` convention. -/
lemma deriv_neg_inv_div (f : ℝ → ℝ) (w : ℝ) (hf : f w ≠ 0) :
    deriv (fun v => -1 / f v) w / (-1 / f w) = -(deriv f w / f w) := by
  by_cases hd : DifferentiableAt ℝ f w
  · have h1 : (fun v => -1 / f v) = fun v => -(f v)⁻¹ := by
      funext v; rw [neg_div, one_div]
    rw [h1, deriv.fun_neg, deriv_fun_inv'' hd hf]
    field_simp
  · have h0 : deriv f w = 0 := deriv_zero_of_not_differentiableAt hd
    have hd' : ¬ DifferentiableAt ℝ (fun v => -1 / f v) w := by
      intro h
      apply hd
      have hne : (-1 / f w) ≠ 0 := by
        rw [neg_div]; exact neg_ne_zero.mpr (one_div_ne_zero hf)
      have := (differentiableAt_const (-1 : ℝ)).fun_div h hne
      have heq : (fun v => -1 / (-1 / f v)) = f := by
        funext v
        by_cases hv : f v = 0
        · simp [hv]
        · field_simp
      rwa [heq] at this
    rw [deriv_zero_of_not_differentiableAt hd', h0]
    simp

end MonotoneMVJump.Compare.T8Aux

open MonotoneMVJump.Compare

theorem solution {Ω : Type*} [MeasurableSpace Ω] (M : Market Ω) (hM : M.Standing)
    (hP1 : PropOneConditions M) (G : ℝ → ℝ → ℝ) (hG : IsGSolution M G)
    (t : ℝ≥0) (ht : t < M.T) (z : ℝ) (Z : ℝ≥0 → Ω → ℝ) (hZ : M.IsFactor t z Z)
    (θ : ℝ) (hθ : 0 < θ) (x : ℝ) (R : ℝ≥0 → Ω → ℝ) (hR : IsRProcess M G t Z R)
    (hER : ∫ ω, R M.T ω ∂M.P ≠ 1) (hVar : 0 < variance (R M.T) M.P) :
    (∃ π X : ℝ≥0 → Ω → ℝ,
        (∀ᵐ ω ∂M.P, ∀ s : ℝ≥0, t ≤ s → s ≤ M.T →
          π s ω = mvStrategy39 M G (Dstar M.P θ x R M.T) Z X s ω) ∧ M.AdmB t x Z π X) ∧
      ∀ π X : ℝ≥0 → Ω → ℝ,
        (∀ᵐ ω ∂M.P, ∀ s : ℝ≥0, t ≤ s → s ≤ M.T →
          π s ω = mvStrategy39 M G (Dstar M.P θ x R M.T) Z X s ω) → M.AdmB t x Z π X →
        (InDomMono M.P θ (X M.T) ↔ Assumption1 M G t Z) := by
  have hP : IsProbabilityMeasure M.P := hM.prob
  refine ⟨(eq_39 M hM hP1 G hG t ht z Z hZ θ hθ x R hR hER hVar).1, ?_⟩
  intro π X hπ hX
  obtain ⟨F, hF⟩ := hG
  have hGne : ∀ w v, G w v ≠ 0 := fun w v => by
    rw [hF.hopf_cole]; exact neg_ne_zero.mpr (Real.exp_pos _).ne'
  have hGneg : G z t < 0 := by rw [hF.hopf_cole]; exact neg_neg_of_pos (Real.exp_pos _)
  obtain ⟨h1, h2⟩ := moments_RT M hM hP1 G ⟨F, hF⟩ t ht z Z hZ R hR
  have hmeas : AEStronglyMeasurable (R M.T) M.P :=
    ((hR.1 M.T).mono (M.filt.le M.T)).aestronglyMeasurable
  have hH : Hf G z t ≠ 0 := by
    unfold Hf; rw [neg_div]; exact neg_ne_zero.mpr (one_div_ne_zero (hGne _ _))
  have hint2 : Integrable (fun ω => R M.T ω ^ 2) M.P := by
    by_contra hc
    rw [integral_undef hc] at h2
    exact hH h2.symm
  have hL2 : MemLp (R M.T) 2 M.P := (memLp_two_iff_integrable_sq hmeas).mpr hint2
  have hint : Integrable (R M.T) M.P := hL2.integrable one_le_two
  have hvar : variance (R M.T) M.P = Hf G z t - Hf G z t ^ 2 := by
    rw [variance_eq_sub hL2]
    have e2 : M.P[R M.T ^ 2] = ∫ ω, R M.T ω ^ 2 ∂M.P := rfl
    have e1 : M.P[R M.T] = ∫ ω, R M.T ω ∂M.P := rfl
    rw [e2, e1, h1, h2]
  have hGz := hGne z t
  have hD : Dstar M.P θ x R M.T = x - G z t / θ := by
    unfold Dstar
    rw [hvar, h1]
    have hH1 : 1 - Hf G z t ≠ 0 := by
      intro h; apply hER; rw [h1]; linarith
    have hq : (1 - Hf G z t) / (Hf G z t - Hf G z t ^ 2) = 1 / Hf G z t := by
      rw [show Hf G z t - Hf G z t ^ 2 = Hf G z t * (1 - Hf G z t) by ring]
      field_simp
    have hq2 : 1 / Hf G z t = -G z t := by
      unfold Hf; field_simp
    rw [hq, hq2]; ring
  have hπ' : ∀ᵐ ω ∂M.P, ∀ s : ℝ≥0, t ≤ s → s ≤ M.T →
      π s ω = problem3Strategy M G (Dstar M.P θ x R M.T) Z X s ω := by
    filter_upwards [hπ] with ω hω s hts hsT
    rw [hω s hts hsT]
    unfold mvStrategy39 problem3Strategy
    have hbr : dz (Hf G) (Z s ω) s / Hf G (Z s ω) s
        = -(dz G (Z s ω) s / G (Z s ω) s) := by
      unfold dz Hf
      exact T8Aux.deriv_neg_inv_div (fun w => G w s) (Z s ω) (hGne _ _)
    rw [mul_div_assoc, hbr, mul_div_assoc]
    ring
  have hae := rep_37 M hM hP1 G ⟨F, hF⟩ t ht z Z hZ x _ π X hπ' hX R hR M.T ht.le le_rfl
  rw [hD] at hae
  -- `X_T = x − G/θ + (G/θ) R_T` and `E[X_T] = x − G/θ − 1/θ`
  have hae' : X M.T =ᵐ[M.P] fun ω => x - G z t / θ + G z t / θ * R M.T ω := by
    filter_upwards [hae] with ω hω
    rw [hω]; ring
  have hEX : ∫ ω, X M.T ω ∂M.P = x - G z t / θ - 1 / θ := by
    rw [integral_congr_ae hae', integral_add (integrable_const _) (hint.const_mul _),
      integral_const, integral_const_mul, h1]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    unfold Hf
    field_simp
    ring
  have hmem : MemLp (X M.T) 2 M.P := by
    have h3 : MemLp (fun ω => G z t / θ * R M.T ω) 2 M.P := hL2.const_mul _
    have h4 : MemLp (fun ω => x - G z t / θ + G z t / θ * R M.T ω) 2 M.P :=
      (memLp_const (x - G z t / θ)).add h3
    exact h4.ae_eq hae'.symm
  rw [← R_T_nonneg_iff_assumption1 M hM hP1 G ⟨F, hF⟩ t ht z Z hZ R hR]
  unfold InDomMono
  rw [hEX]
  constructor
  · rintro ⟨_, hle⟩
    filter_upwards [hle, hae'] with ω hω hω'
    rw [hω'] at hω
    have hk : G z t / θ * R M.T ω ≤ 0 := by linarith
    have hGθ : G z t / θ < 0 := div_neg_of_neg_of_pos hGneg hθ
    by_contra hneg
    push Not at hneg
    have := mul_pos_of_neg_of_neg hGθ hneg
    linarith
  · intro hnn
    refine ⟨hmem, ?_⟩
    filter_upwards [hnn, hae'] with ω hω hω'
    rw [hω']
    have hGθ : G z t / θ < 0 := div_neg_of_neg_of_pos hGneg hθ
    have : G z t / θ * R M.T ω ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hGθ.le hω
    linarith
