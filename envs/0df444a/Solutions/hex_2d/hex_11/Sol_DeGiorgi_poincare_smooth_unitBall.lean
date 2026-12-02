-- Prove2me | solution 1 for DeGiorgi.poincare_smooth_unitBall
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:45:57.896913+00:00
-- url     : https://prove2.me/submissions/d11d5acc-fb9f-42b0-bcd7-d7edb6c2fda8

import Definitions.hex_ff.hex_2f.Def_DeGiorgi_Common
import Definitions.hex_b7.hex_19.Def_DeGiorgi_WholeSpaceSobolev
import Definitions.hex_14.hex_4f.Def_DeGiorgi_Poincare
import Theorems.hex_0e.hex_54.Thm_DeGiorgi_riesz_kernel_integrable
import Theorems.hex_e5.hex_c8.Thm_DeGiorgi_riesz_kernel_L1_bound
import Theorems.hex_71.hex_b1.Thm_DeGiorgi_representation_formula_smooth
import Theorems.hex_d3.hex_75.Thm_DeGiorgi_weighted_power_mean_setIntegral
section
noncomputable section
open MeasureTheory Metric Filter Set Function
open scoped ENNReal NNReal Topology
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
private theorem lintegral_rpow_norm_eq_eLpNorm_pow'
    {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    [MeasurableSpace F] [BorelSpace F] {μ : Measure α}
    {p : ℝ} (hp : 0 < p) {f : α → F} :
    ∫⁻ x, (ENNReal.ofReal ‖f x‖) ^ p ∂μ = eLpNorm f (ENNReal.ofReal p) μ ^ p := by
  let pnn : ℝ≥0 := Real.toNNReal p
  have hpnn0 : pnn ≠ 0 := by
    intro hzero; have := Real.toNNReal_eq_zero.mp hzero; linarith
  have hpnn_real : (pnn : ℝ) = p := by simp [pnn, Real.toNNReal_of_nonneg (le_of_lt hp)]
  have hpnn_enn : (pnn : ℝ≥0∞) = ENNReal.ofReal p := rfl
  calc ∫⁻ x, (ENNReal.ofReal ‖f x‖) ^ p ∂μ
      = ∫⁻ x, (ENNReal.ofReal ‖f x‖) ^ (pnn : ℝ) ∂μ := by simp [hpnn_real]
    _ = eLpNorm f (pnn : ℝ≥0∞) μ ^ (pnn : ℝ) := by
        simpa using
          (MeasureTheory.eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (f := f) (p := pnn) hpnn0).symm
    _ = eLpNorm f (ENNReal.ofReal p) μ ^ p := by simp [hpnn_real, hpnn_enn]
end DeGiorgi
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set Function
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace DeGiorgi
theorem _root_.solution
    {p : ℝ} (hp : 1 ≤ p)
    {u : E → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    eLpNorm (fun x => u x - ⨍ y in Metric.ball (0 : E) 1, u y ∂volume)
      (ENNReal.ofReal p) (volume.restrict (Metric.ball (0 : E) 1)) ≤
    ENNReal.ofReal (C_poinc_val d) *
      eLpNorm (fun x => ‖fderiv ℝ u x‖) (ENNReal.ofReal p)
        (volume.restrict (Metric.ball (0 : E) 1)) := by
  set B := Metric.ball (0 : E) 1
  set ubar := ⨍ y in B, u y ∂volume
  set f : E → ℝ := fun x => u x - ubar
  set g : E → ℝ := fun x => ‖fderiv ℝ u x‖
  have hpw : ∀ x ∈ B, ‖f x‖ ≤
      (2 : ℝ) ^ d / ((d : ℝ) * (volume (Metric.ball (0 : E) 1)).toReal) *
        ∫ y in B, g y * ‖x - y‖ ^ (1 - (d : ℝ)) ∂volume :=
    fun x hx => representation_formula_smooth one_pos hu x hx
  set μ := volume.restrict B
  set C_rep := (2 : ℝ) ^ d / ((d : ℝ) * (volume (Metric.ball (0 : E) 1)).toReal)
  set K : E → ℝ := fun z => ‖z‖ ^ (1 - (d : ℝ))
  set h : E → ℝ := fun x => ∫ y in B, g y * K (x - y) ∂volume
  have hpw_ae : ∀ᵐ x ∂μ, ‖f x‖ ≤ C_rep * h x := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx_mem
    exact hpw x hx_mem
  have h_step2 : eLpNorm f (ENNReal.ofReal p) μ ≤
      eLpNorm (fun x => C_rep * h x) (ENNReal.ofReal p) μ :=
    eLpNorm_mono_ae_real hpw_ae
  set M := (d : ℝ) * (volume (Metric.ball (0 : E) 1)).toReal * (2 * 1)
  -- Young-type bound: ‖h‖_p ≤ M · ‖g‖_p
  -- Proof outline:
  --   (a) pointwise Jensen: |h(x)|^p ≤ M^{p-1} · ∫_B |g(y)|^p K(x-y) dy
  --   (b) integrate in x, Fubini swap, kernel L¹ bound → ∫_B |h|^p ≤ M^p ∫_B |g|^p
  --   (c) take p-th root: ‖h‖_p ≤ M · ‖g‖_p
  have hYoung : eLpNorm h (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal M * eLpNorm g (ENNReal.ofReal p) μ := by
    have hp_pos : 0 < p := lt_of_lt_of_le one_pos hp
    have hp_nonneg : 0 ≤ p := le_of_lt hp_pos
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
    have hvol_pos : (0 : ℝ) < (volume (Metric.ball (0 : E) 1)).toReal :=
      ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
    have hM_pos : 0 < M := by positivity
    have hM_nonneg : 0 ≤ M := le_of_lt hM_pos
    have h1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
    have hcont_fderiv : Continuous (fderiv ℝ u) := h1.continuous_fderiv (by norm_num)
    have hg_cont : Continuous g := by
      exact continuous_norm.comp hcont_fderiv
    obtain ⟨z₀, hz₀_mem, hz₀_max⟩ :=
      (isCompact_closedBall (0 : E) 1).exists_isMaxOn
        (Metric.nonempty_closedBall.mpr (le_of_lt one_pos)) hg_cont.continuousOn
    set Cg := g z₀
    have hg_le : ∀ y ∈ Metric.closedBall (0 : E) 1, g y ≤ Cg := by
      intro y hy
      exact hz₀_max hy
    -- K ≥ 0
    have hK_nonneg : ∀ z : E, 0 ≤ K z := fun z =>
      Real.rpow_nonneg (norm_nonneg z) _
    have hK_meas : Measurable K := by
      fun_prop
    -- Kernel L¹ bound: for x ∈ B, ∫_B K(x-y) dy ≤ M
    have hK_L1 : ∀ x ∈ B, ∫ y in B, K (x - y) ∂volume ≤ M := by
      intro x hx
      have := riesz_kernel_L1_bound one_pos x hx
      simp only [mul_one] at this
      convert this using 1
      simp [M]
    have hK_int : ∀ x ∈ B, IntegrableOn (fun y => K (x - y)) B volume := by
      intro x hx
      have hball_int : IntegrableOn (fun y => K (x - y)) (Metric.ball x (2 : ℝ)) volume := by
        have hmp := measurePreserving_add_right (volume : Measure E) x
        have hemb := (MeasurableEquiv.addRight x : E ≃ᵐ E).measurableEmbedding
        have hpre : (fun z : E => z + x) ⁻¹' Metric.ball x (2 : ℝ) = Metric.ball (0 : E) (2 : ℝ) := by
          ext z
          simp [Metric.mem_ball]
        rw [← hmp.integrableOn_comp_preimage hemb, hpre]
        exact (riesz_kernel_integrable (by norm_num : (0 : ℝ) < 2)).congr
          (ae_of_all _ fun z => by
            show ‖z‖ ^ (1 - (d : ℝ)) = K (x - (z + x))
            simp [K, norm_neg])
      refine hball_int.mono_set ?_
      intro y hy
      have hx_ball : ‖x‖ < 1 := by
        simpa [B, Metric.mem_ball, dist_zero_right] using hx
      have hy_ball : ‖y‖ < 1 := by
        simpa [B, Metric.mem_ball, dist_zero_right] using hy
      rw [Metric.mem_ball, dist_eq_norm]
      calc
        ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le _ _
        _ < 1 + 1 := add_lt_add hy_ball hx_ball
        _ = (2 : ℝ) := by ring
    -- g is nonneg
    have hg_nonneg : ∀ y, 0 ≤ g y := fun y => norm_nonneg _
    -- h is nonneg (integral of nonneg * nonneg)
    have hh_nonneg : ∀ x, 0 ≤ h x := by
      intro x; apply setIntegral_nonneg measurableSet_ball
      intro y _; exact mul_nonneg (hg_nonneg y) (hK_nonneg (x - y))
    -- |g y| = g y since g ≥ 0
    have habs_g : ∀ y, |g y| = g y := fun y => abs_of_nonneg (hg_nonneg y)
    -- |h x| = h x since h ≥ 0
    have habs_h : ∀ x, |h x| = h x := fun x => abs_of_nonneg (hh_nonneg x)
    -- (a) Pointwise Jensen: |h(x)|^p ≤ M^{p-1} · ∫_B |g(y)|^p · K(x-y) dy
    -- This is the weighted power-mean inequality for integrals:
    --   (∫ f·w)^p ≤ (∫ w)^{p-1} · ∫ f^p·w
    -- Proof: normalize w to probability measure ν = w/(∫w), apply Jensen
    --   (∫ f dν)^p ≤ ∫ f^p dν  (convexity of t^p)
    --   then scale back by (∫ w)^p on left, (∫ w) on right.
    have hJensen : ∀ x ∈ B,
        |h x| ^ p ≤ M ^ (p - 1) * ∫ y in B, |g y| ^ p * K (x - y) ∂volume := by
      intro x hx
      rw [habs_h]
      -- Let W = ∫_B K(x-y) dy, the kernel integral
      set W := ∫ y in B, K (x - y) ∂volume with hW_def
      have hW_nonneg : 0 ≤ W :=
        setIntegral_nonneg measurableSet_ball (fun y _ => hK_nonneg (x - y))
      have hW_le_M : W ≤ M := hK_L1 x hx
      -- Rewrite |g y|^p = (g y)^p since g ≥ 0
      have : ∫ y in B, |g y| ^ p * K (x - y) ∂volume =
          ∫ y in B, (g y) ^ p * K (x - y) ∂volume := by
        congr 1; ext y; rw [habs_g]
      rw [this]
      -- Core weighted power-mean inequality:
      -- (∫ g·K)^p ≤ W^{p-1} · ∫ g^p·K, then use W ≤ M
      -- Weighted power-mean inequality for integrals:
      -- (∫ f·w)^p ≤ (∫ w)^{p-1} · ∫ f^p·w, for nonneg f, w, and p ≥ 1
      -- Proof sketch: normalize w to a probability measure, apply Jensen
      -- (convexOn_rpow hp) to get (∫ f dν)^p ≤ ∫ f^p dν, then rescale.
      -- We bound (∫ K)^{p-1} ≤ M^{p-1} since ∫ K ≤ M.
      --         by Hölder with measure K·vol, exponents p and q = p/(p-1).
      calc (h x) ^ p
          ≤ W ^ (p - 1) * ∫ y in B, (g y) ^ p * K (x - y) ∂volume := by
            -- Weighted power-mean: (∫ g·K)^p ≤ (∫ K)^{p-1} · ∫ g^p·K
            -- via Hölder with f₁ = g · K^{1/p}, f₂ = K^{1/q}, exponents p, q
            -- For p = 1: trivial (LHS = RHS with W^0 = 1)
            by_cases hp1 : p = 1
            · -- p = 1: (h x)^1 = h x = ∫ g·K ≤ 1 · ∫ g·K = W^0 · ∫ g·K
              simp [hp1, h]
            · -- p > 1: use Hölder's inequality on lintegrals
              -- Set up: q = p/(p-1) is the conjugate exponent
              have hp_gt1 : 1 < p := lt_of_le_of_ne hp (Ne.symm hp1)
              have hpq : p.HolderConjugate (p / (p - 1)) := Real.HolderConjugate.conjExponent hp_gt1
              -- Convert Bochner integrals to lintegrals (nonneg functions)
              -- h x = ∫_B g·K = toReal(∫⁻_B ofReal(g·K))
              set μB := volume.restrict B
              -- Hölder: ∫⁻ (f₁ * f₂) ≤ (∫⁻ f₁^p)^{1/p} · (∫⁻ f₂^q)^{1/q}
              -- with f₁ y = ofReal(g y · K(x-y)^{1/p}), f₂ y = ofReal(K(x-y)^{1/q})
              -- f₁ * f₂ = ofReal(g · K^{1/p} · K^{1/q}) = ofReal(g · K)
              -- f₁^p = ofReal(g^p · K), f₂^q = ofReal(K)
              exact weighted_power_mean_setIntegral measurableSet_ball hp_gt1
                hg_nonneg (fun y => hK_nonneg (x - y))
                (hg_cont.aemeasurable.mono_measure Measure.restrict_le_self)
                (hK_int x hx)
                (by
                  have hgpow_cont : Continuous fun y => (g y) ^ p :=
                    hg_cont.rpow_const (fun _ => Or.inr hp_pos.le)
                  simpa [mul_comm] using
                    (hK_int x hx).mul_continuousOn_of_subset hgpow_cont.continuousOn
                      measurableSet_ball (isCompact_closedBall (0 : E) 1)
                      Metric.ball_subset_closedBall)
        _ ≤ M ^ (p - 1) * ∫ y in B, (g y) ^ p * K (x - y) ∂volume := by
            apply mul_le_mul_of_nonneg_right _ (setIntegral_nonneg measurableSet_ball
              (fun y _ => mul_nonneg (Real.rpow_nonneg (hg_nonneg y) _) (hK_nonneg _)))
            exact Real.rpow_le_rpow hW_nonneg hW_le_M (by linarith)
    -- (b) Integrate Jensen bound over B, Fubini, kernel bound → ∫_B |h|^p ≤ M^p · ∫_B |g|^p
    -- Kernel L¹ bound in swapped variables: ∀ y ∈ B, ∫_B K(x-y) dx ≤ M
    have hK_L1_swap : ∀ y ∈ B, ∫ x in B, K (x - y) ∂volume ≤ M := by
      intro y hy
      have hsym : ∫ x in B, K (x - y) ∂volume = ∫ x in B, K (y - x) ∂volume := by
        congr 1; ext x; simp only [K]; congr 1; rw [norm_sub_rev]
      rw [hsym]; exact hK_L1 y hy
    have hgpow_cont : Continuous fun y => |g y| ^ p :=
      (hg_cont.abs.rpow_const (fun _ => Or.inr hp_pos.le))
    have hF_aesm :
        AEStronglyMeasurable
          (fun xy : E × E => |g xy.2| ^ p * K (xy.1 - xy.2))
          ((volume.restrict B).prod (volume.restrict B)) := by
      exact (((hgpow_cont.measurable.comp_aemeasurable measurable_snd.aemeasurable).mul
        (hK_meas.comp_aemeasurable
          (measurable_fst.sub measurable_snd).aemeasurable))).aestronglyMeasurable
    have hprod_int :
        Integrable
          (fun xy : E × E => |g xy.2| ^ p * K (xy.1 - xy.2))
          ((volume.restrict B).prod (volume.restrict B)) := by
      rw [integrable_prod_iff hF_aesm]
      constructor
      · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
        simpa [IntegrableOn, mul_comm] using
          (hK_int x hx).mul_continuousOn_of_subset hgpow_cont.continuousOn
            measurableSet_ball (isCompact_closedBall (0 : E) 1)
            Metric.ball_subset_closedBall
      · have houter_bdd :
            ∀ᵐ x ∂(volume.restrict B).restrict Set.univ,
              ‖∫ y in B, ‖|g y| ^ p * K (x - y)‖ ∂volume‖ ≤ Cg ^ p * M := by
          filter_upwards [show ∀ᵐ x ∂(volume.restrict B).restrict Set.univ, x ∈ B by
            rw [Measure.restrict_univ]; exact ae_restrict_mem (μ := volume) measurableSet_ball] with x hx
          have hslice_int : IntegrableOn (fun y => |g y| ^ p * K (x - y)) B volume := by
            simpa [mul_comm] using
              (hK_int x hx).mul_continuousOn_of_subset hgpow_cont.continuousOn
                measurableSet_ball (isCompact_closedBall (0 : E) 1)
                Metric.ball_subset_closedBall
          have hslice_const_int : IntegrableOn (fun y => Cg ^ p * K (x - y)) B volume := by
            exact (hK_int x hx).const_mul (Cg ^ p)
          rw [Real.norm_of_nonneg
            (setIntegral_nonneg measurableSet_ball (fun y _ => norm_nonneg _))]
          calc
            ∫ y in B, ‖|g y| ^ p * K (x - y)‖ ∂volume
                = ∫ y in B, |g y| ^ p * K (x - y) ∂volume := by
                    congr 1
                    ext y
                    rw [Real.norm_of_nonneg
                      (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hK_nonneg _))]
            _ ≤ ∫ y in B, Cg ^ p * K (x - y) ∂volume := by
                exact setIntegral_mono_on hslice_int hslice_const_int measurableSet_ball
                  (fun y hy =>
                    mul_le_mul_of_nonneg_right
                      (Real.rpow_le_rpow (abs_nonneg _)
                        (by
                          rw [habs_g y]
                          simpa [Cg] using hg_le y (ball_subset_closedBall hy))
                        hp_nonneg)
                      (hK_nonneg _))
            _ = Cg ^ p * ∫ y in B, K (x - y) ∂volume := by
                rw [integral_const_mul]
            _ ≤ Cg ^ p * M := by
                apply mul_le_mul_of_nonneg_left (hK_L1 x hx)
                exact Real.rpow_nonneg (le_trans (hg_nonneg _) (hg_le z₀ hz₀_mem)) _
        simpa [Measure.restrict_univ] using
          (Measure.integrableOn_of_bounded
            (μ := volume.restrict B) (s := Set.univ)
            (by simpa [B] using measure_ball_lt_top.ne)
            (hF_aesm.norm.integral_prod_right') houter_bdd).integrable
    have hFh_aesm :
        AEStronglyMeasurable
          (fun xy : E × E => g xy.2 * K (xy.1 - xy.2))
          ((volume.restrict B).prod (volume.restrict B)) := by
      exact ((hg_cont.measurable.comp_aemeasurable measurable_snd.aemeasurable).mul
        (hK_meas.comp_aemeasurable
          (measurable_fst.sub measurable_snd).aemeasurable)).aestronglyMeasurable
    have hh_aesm : AEStronglyMeasurable h (volume.restrict B) := by
      change AEStronglyMeasurable (fun x => ∫ y, g y * K (x - y) ∂(volume.restrict B))
        (volume.restrict B)
      exact hFh_aesm.integral_prod_right'
    have hh_bound : ∀ x ∈ B, h x ≤ Cg * M := by
      intro x hx
      have hslice_int : IntegrableOn (fun y => g y * K (x - y)) B volume := by
        simpa [mul_comm] using
          (hK_int x hx).mul_continuousOn_of_subset hg_cont.continuousOn
            measurableSet_ball (isCompact_closedBall (0 : E) 1)
            Metric.ball_subset_closedBall
      have hslice_const_int : IntegrableOn (fun y => Cg * K (x - y)) B volume := by
        exact (hK_int x hx).const_mul Cg
      calc
        h x = ∫ y in B, g y * K (x - y) ∂volume := rfl
        _ ≤ ∫ y in B, Cg * K (x - y) ∂volume := by
            exact setIntegral_mono_on hslice_int hslice_const_int measurableSet_ball
              (fun y hy =>
                mul_le_mul_of_nonneg_right
                  (hg_le y (ball_subset_closedBall hy))
                  (hK_nonneg _))
        _ = Cg * ∫ y in B, K (x - y) ∂volume := by
            rw [integral_const_mul]
        _ ≤ Cg * M := by
            apply mul_le_mul_of_nonneg_left (hK_L1 x hx)
            exact le_trans (hg_nonneg _) (hg_le z₀ hz₀_mem)
    have hhpow_int : IntegrableOn (fun x => |h x| ^ p) B volume := by
      change Integrable (fun x => |h x| ^ p) (volume.restrict B)
      have hhpow_aesm : AEStronglyMeasurable (fun x => |h x| ^ p) (volume.restrict B) := by
        exact ((Real.continuous_rpow_const hp_pos.le).measurable.comp_aemeasurable
          hh_aesm.aemeasurable.abs).aestronglyMeasurable
      have hhpow_bdd :
          ∀ᵐ x ∂(volume.restrict B).restrict Set.univ, ‖|h x| ^ p‖ ≤ (Cg * M) ^ p := by
        filter_upwards [show ∀ᵐ x ∂(volume.restrict B).restrict Set.univ, x ∈ B by
          rw [Measure.restrict_univ]; exact ae_restrict_mem (μ := volume) measurableSet_ball] with x hx
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
          abs_of_nonneg (hh_nonneg x)]
        exact Real.rpow_le_rpow (hh_nonneg x) (hh_bound x hx) hp_nonneg
      simpa [Measure.restrict_univ] using
        (Measure.integrableOn_of_bounded
          (μ := volume.restrict B) (s := Set.univ)
          (by simpa [B] using measure_ball_lt_top.ne)
          hhpow_aesm hhpow_bdd).integrable
    have hgpow_int : IntegrableOn (fun y => |g y| ^ p) B volume := by
      exact
        ((hgpow_cont.continuousOn.integrableOn_compact
          (isCompact_closedBall (0 : E) 1)).mono_set Metric.ball_subset_closedBall)
    have hIntBound : ∫ x in B, |h x| ^ p ∂volume ≤
        M ^ p * ∫ y in B, |g y| ^ p ∂volume := by
      have hstep1 : ∫ x in B, |h x| ^ p ∂volume ≤
          ∫ x in B, (M ^ (p - 1) * ∫ y in B, |g y| ^ p * K (x - y) ∂volume) ∂volume := by
        exact setIntegral_mono_on
          (hf := hhpow_int)
          (hg := by
            have houter_int :
                Integrable
                  (fun x => ∫ y, |g y| ^ p * K (x - y) ∂(volume.restrict B))
                  (volume.restrict B) := by
              refine hprod_int.integral_norm_prod_left.congr ?_
              filter_upwards with x
              congr 1
              ext y
              rw [Real.norm_of_nonneg
                (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hK_nonneg _))]
            exact houter_int.const_mul (M ^ (p - 1))
          )
          measurableSet_ball hJensen
      have hFubini : ∫ x in B, (∫ y in B, |g y| ^ p * K (x - y) ∂volume) ∂volume =
          ∫ y in B, (∫ x in B, |g y| ^ p * K (x - y) ∂volume) ∂volume := by
        let μB := volume.restrict B
        change ∫ x, (∫ y, |g y| ^ p * K (x - y) ∂μB) ∂μB =
            ∫ y, (∫ x, |g y| ^ p * K (x - y) ∂μB) ∂μB
        exact integral_integral_swap hprod_int
      have hpull : ∀ y, ∫ x in B, |g y| ^ p * K (x - y) ∂volume =
          |g y| ^ p * ∫ x in B, K (x - y) ∂volume := by
        intro y; exact integral_const_mul _ _
      have hstep4 : ∫ y in B, |g y| ^ p * (∫ x in B, K (x - y) ∂volume) ∂volume ≤
          ∫ y in B, |g y| ^ p * M ∂volume := by
        apply setIntegral_mono_on
        · have hinner_int :
              Integrable
                (fun y => ∫ x, |g y| ^ p * K (x - y) ∂(volume.restrict B))
                (volume.restrict B) := by
            refine hprod_int.integral_norm_prod_right.congr ?_
            filter_upwards with y
            congr 1
            ext x
            rw [Real.norm_of_nonneg
              (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hK_nonneg _))]
          refine hinner_int.congr ?_
          filter_upwards with y
          exact hpull y
        · exact hgpow_int.mul_const M
        · exact measurableSet_ball
        · intro y hy
          apply mul_le_mul_of_nonneg_left (hK_L1_swap y hy)
          exact Real.rpow_nonneg (abs_nonneg _) _
      -- M^{p-1} * M = M^p
      have hMpow : M ^ (p - 1) * M = M ^ p := by
        rw [mul_comm]
        -- Goal: M * M ^ (p - 1) = M ^ p
        -- Convert the leading M to M ^ (1:ℝ) without touching M inside rpow
        change M * M ^ (p - 1) = M ^ p
        conv_lhs => lhs; rw [show (M : ℝ) = M ^ (1 : ℝ) from (Real.rpow_one M).symm]
        rw [← Real.rpow_add hM_pos]
        congr 1; ring
      calc ∫ x in B, |h x| ^ p ∂volume
          ≤ ∫ x in B, (M ^ (p - 1) * ∫ y in B, |g y| ^ p * K (x - y) ∂volume) ∂volume :=
            hstep1
        _ = M ^ (p - 1) * ∫ x in B, (∫ y in B, |g y| ^ p * K (x - y) ∂volume) ∂volume := by
            rw [integral_const_mul]
        _ = M ^ (p - 1) * ∫ y in B, (∫ x in B, |g y| ^ p * K (x - y) ∂volume) ∂volume := by
            rw [hFubini]
        _ = M ^ (p - 1) * ∫ y in B, |g y| ^ p * (∫ x in B, K (x - y) ∂volume) ∂volume := by
            congr 1; congr 1; ext y; exact hpull y
        _ ≤ M ^ (p - 1) * ∫ y in B, |g y| ^ p * M ∂volume := by
            apply mul_le_mul_of_nonneg_left hstep4
            exact Real.rpow_nonneg (le_of_lt hM_pos) _
        _ = M ^ (p - 1) * (M * ∫ y in B, |g y| ^ p ∂volume) := by
            congr 1; simp_rw [mul_comm _ M]; rw [integral_const_mul]
        _ = M ^ p * ∫ y in B, |g y| ^ p ∂volume := by
            rw [← mul_assoc, hMpow]
    -- (c) Convert the integral bound to an `L^p` bound.
    have hIntBoundμ : ∫ x, |h x| ^ p ∂μ ≤ M ^ p * ∫ y, |g y| ^ p ∂μ := by
      simpa [μ] using hIntBound
    have h_pow : eLpNorm h (ENNReal.ofReal p) μ ^ p ≤
        (ENNReal.ofReal M * eLpNorm g (ENNReal.ofReal p) μ) ^ p := by
      rw [← lintegral_rpow_norm_eq_eLpNorm_pow' hp_pos (f := h)]
      rw [ENNReal.mul_rpow_of_nonneg _ _ (le_of_lt hp_pos)]
      rw [← lintegral_rpow_norm_eq_eLpNorm_pow' hp_pos (f := g)]
      simp_rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (le_of_lt hp_pos),
        Real.norm_eq_abs]
      rw [← ofReal_integral_eq_lintegral_ofReal hhpow_int.integrable
          (ae_of_all _ (fun x => Real.rpow_nonneg (abs_nonneg _) _)),
        ← ofReal_integral_eq_lintegral_ofReal hgpow_int.integrable
          (ae_of_all _ (fun x => Real.rpow_nonneg (abs_nonneg _) _))]
      rw [ENNReal.ofReal_rpow_of_nonneg (le_of_lt hM_pos) (le_of_lt hp_pos),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (le_of_lt hM_pos) _)]
      exact ENNReal.ofReal_le_ofReal hIntBoundμ
    have hp_inv : 0 < (1 / p : ℝ) := div_pos one_pos hp_pos
    have hroot := ENNReal.rpow_le_rpow h_pow hp_inv.le
    rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      show p * (1 / p) = 1 from by field_simp [hp_pos.ne'],
      ENNReal.rpow_one, ENNReal.rpow_one] at hroot
  calc eLpNorm f (ENNReal.ofReal p) μ
      ≤ eLpNorm (fun x => C_rep * h x) (ENNReal.ofReal p) μ := h_step2
    _ ≤ ENNReal.ofReal C_rep * eLpNorm h (ENNReal.ofReal p) μ := by
        have : (fun x => C_rep * h x) = C_rep • h := by ext x; simp [Pi.smul_apply, smul_eq_mul]
        rw [this]
        calc eLpNorm (C_rep • h) (ENNReal.ofReal p) μ
            ≤ ‖C_rep‖ₑ * eLpNorm h (ENNReal.ofReal p) μ := eLpNorm_const_smul_le
          _ = ENNReal.ofReal C_rep * eLpNorm h (ENNReal.ofReal p) μ := by
              congr 1
              rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (by positivity)]
    _ ≤ ENNReal.ofReal C_rep * (ENNReal.ofReal M * eLpNorm g (ENNReal.ofReal p) μ) := by
        gcongr
    _ = ENNReal.ofReal (C_rep * M) * eLpNorm g (ENNReal.ofReal p) μ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (C_poinc_val d) * eLpNorm g (ENNReal.ofReal p) μ := by
        gcongr
        simp only [C_rep, M, C_poinc_val]
        have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
        have hvol_pos : (0 : ℝ) < (volume (Metric.ball (0 : E) 1)).toReal :=
          ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
        have hdv_ne : (d : ℝ) * (volume (Metric.ball (0 : E) 1)).toReal ≠ 0 :=
          mul_ne_zero hd_pos.ne' hvol_pos.ne'
        rw [mul_one]
        rw [div_mul_comm, mul_comm ((d : ℝ) * _) 2, mul_div_cancel_of_imp (fun h => absurd h hdv_ne)]
        calc (2 : ℝ) ^ d * 2 * ↑d = 2 * 2 ^ d * ↑d := by ring
          _ ≥ 2 * 2 ^ d * 1 := by
              nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) d,
                show (1 : ℝ) ≤ (d : ℝ) from by
                  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)]
          _ = 2 * 2 ^ d := by ring
end DeGiorgi
