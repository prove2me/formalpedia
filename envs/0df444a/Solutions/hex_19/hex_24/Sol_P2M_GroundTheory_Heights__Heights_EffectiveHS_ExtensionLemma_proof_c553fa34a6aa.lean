-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionLemma_proof_c553fa34a6aa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:41:48.090974+00:00
-- url     : https://prove2.me/submissions/98dcd2ff-822f-4853-a700-78c0f74c4428

import Mathlib
import Definitions.hex_c7.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtDelta
import Definitions.hex_bd.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtCompact
import Definitions.hex_bb.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtNonInt
import Definitions.hex_54.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PExtension
import Theorems.hex_9a.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_continuousOn_of_holoOn_af5c37a2d23c
import Theorems.hex_9e.hex_18.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_chartIntegral_mono_a888a0536f83
import Theorems.hex_4f.hex_b2.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_chartIntegral_const_mul_79c62b350026
import Theorems.hex_72.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_chartIntegral_add_dba2f0ba3fbf
import Theorems.hex_26.hex_e5.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_chartIntegral_le_of_liminf_62f57cd8ba49
import Theorems.hex_b2.hex_61.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_measurable_extFactor_9696d90d035e
import Theorems.hex_bf.hex_92.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_aem_dens_b8c02a1a1004
import Theorems.hex_b7.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_aem_dens__2704d3045f09
import Theorems.hex_9e.hex_39.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_rSq_nonneg_c4d46a3fabf2
import Theorems.hex_d3.hex_db.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_extEv_nonneg_07126423359a
import Theorems.hex_19.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_extEv_le_one_924b09300bc2
import Theorems.hex_d0.hex_3a.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_one_le_factor_b9481a3a0cc0
import Theorems.hex_62.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_MulTower_Raises_pow_f43fcada5b6c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
  GroundTheory.Heights₂.Heights.HilbertSamuel
open scoped ENNReal
noncomputable section
open ExtensionProof
namespace GroundTheory.Heights₂.Heights.EffectiveHS
namespace ExtensionLemma
theorem _root_.solution (hΔ : ExtDelta.Statement) (hC : TopSecCompact.Statement)
    (hN : ExtNonInt.Statement) : ExtensionLemma.Statement := by
  intro D X Z j hD hj g
  have hcD : 0 < cD D := by unfold cD; positivity
  have hr : 0 ≤ rSq Z.c := rSq_nonneg Z.c
  have hsN : 0 ≤ sNormSq X.A Z.S (X.wt j) g := by
    unfold sNormSq
    exact finsum_nonneg fun x => finsum_nonneg fun _ => by positivity
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = cD D * rSq Z.c ^ D * sNormSq X.A Z.S (X.wt j) g := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hKdef]; positivity
  have hgoal : 140 * cD D * rSq Z.c ^ D * sNormSq X.A Z.S (X.wt j) g = 140 * K := by
    rw [hKdef]; ring
  rw [hgoal]
  rcases hK0.lt_or_eq with hKpos | hKzero
  swap
  ·
    have hg0 : ∀ x ∈ Z.S, g x = 0 := by
      intro x hx
      have hprod : rSq Z.c ^ D * sNormSq X.A Z.S (X.wt j) g = 0 := by
        have : cD D * (rSq Z.c ^ D * sNormSq X.A Z.S (X.wt j) g) = 0 := by
          rw [← mul_assoc, ← hKdef, hKzero]
        exact (mul_eq_zero.1 this).resolve_left hcD.ne'
      rcases mul_eq_zero.1 hprod with hr0 | hs0
      · exfalso
        have hr0' : rSq Z.c = 0 := (pow_eq_zero_iff (by omega)).1 hr0
        have hc0 : ∀ i l, Z.c i l = 0 := by
          intro i l
          have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun l _ =>
            by positivity)).1 hr0' i (Finset.mem_univ _)
          have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => by positivity)).1 h1 l
            (Finset.mem_univ _)
          simpa using h2
        apply Z.nondeg x hx
        have hs0 : (fun i => lin X.e (Z.c i)) = fun _ => 0 := by
          funext i; simp [lin, hc0]
        rw [hs0]
        simp [sJac, sJacMap, LinearMap.det_zero]
        omega
      · have hfin : Z.S.Finite := Z.finite
        unfold sNormSq at hs0
        rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at hs0
        have h := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => by positivity)).1 hs0 x
          (hfin.mem_toFinset.2 hx)
        have h2 : ‖g x‖ ^ 2 = 0 := (mul_eq_zero.1 h).resolve_right (Real.exp_pos _).ne'
        simpa using h2
    refine ⟨0, Submodule.zero_mem _, fun x hx => ?_, ?_⟩
    · simp [res, hg0 x hx]
    · simp [topNormSq, chartIntegral]

  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = K / 100 := ⟨_, rfl⟩
  have hθpos : 0 < θ := by rw [hθ]; positivity
  obtain ⟨ε₀, hε₀, hεΔ⟩ := hΔ D X Z j hD hj g θ hθpos
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < ε₀ ∧ (1 + ε ^ 2) ^ D < 1 + 1 / 200 := by
    have h1 : Tendsto (fun ε : ℝ => (1 + ε ^ 2) ^ D) (𝓝 0) (𝓝 1) := by
      have hc : Continuous (fun ε : ℝ => (1 + ε ^ 2) ^ D) := by fun_prop
      simpa using hc.tendsto 0
    exact (Filter.Eventually.and (Iio_mem_nhds hε₀)
      (h1.eventually (gt_mem_nhds (by norm_num)))).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε, ⟨hεlt, hεb⟩, hεpos⟩ := (hev.and self_mem_nhdsWithin).exists
  have hεpos' : 0 < ε := hεpos
  have hεlt' : ε < ε₀ := hεlt
  obtain ⟨F₀, hF₀c, hF₀tr, -, hF₀res, hF₀n, hF₀δ⟩ := hεΔ ε hεpos' hεlt'.le
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℕ → ℝ, δ = fun n : ℕ => ε / ((n : ℝ) + 1) := ⟨_, rfl⟩
  have hδpos : ∀ n, 0 < δ n := fun n => by rw [hδdef]; positivity
  have hδle : ∀ n, δ n ≤ ε := fun n => by
    rw [hδdef]
    exact div_le_self hεpos'.le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hδlim : Tendsto δ atTop (𝓝 0) := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ε
    rw [mul_zero] at this
    rw [hδdef]
    refine this.congr fun n => ?_
    ring
  choose Fn hFnmem hFnbd using fun n => hF₀δ (δ n) (hδpos n) (hδle n)
  obtain ⟨B, hB⟩ : ∃ B : ℝ,
      B = 36 * Real.log 2 * cD D * rSq Z.c ^ D * sNormSq X.A Z.S (X.wt j) g + θ := ⟨_, rfl⟩
  rw [← hB] at hFnbd
  have hBeq : B = (36 * Real.log 2 + 1 / 100) * K := by rw [hB, hθ, hKdef]; ring
  have hl0 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hBnn : 0 ≤ B := by rw [hBeq]; positivity
  obtain ⟨c₁, hc₁⟩ : ∃ c : ℝ, c = 2 * Real.exp 1 * (1 + ε ^ 2) ^ D := ⟨_, rfl⟩
  have hc₁nn : 0 ≤ c₁ := by rw [hc₁]; positivity
  have hcontFn : ∀ n k, ContinuousOn (Fn n k ∘ (X.A.chart k).symm) (X.A.chart k).target :=
    fun n k => continuousOn_of_holoOn X.A k ((hFnmem n).1 k)

  have hFnb : ∀ n, topNormSq X.A (X.wt (D + j)) (F₀ - Fn n) ≤ ENNReal.ofReal (c₁ * B) := by
    intro n
    calc topNormSq X.A (X.wt (D + j)) (F₀ - Fn n)
        ≤ chartIntegral X.A (fun k y => ENNReal.ofReal c₁ * ENNReal.ofReal (2 ^ D *
            ‖F₀ k y - Fn n k y‖ ^ 2 * Real.exp (-X.wt (D + j) k y) *
            extFactor D ε (δ n) (extEv Z k y))) := by
          unfold topNormSq
          refine chartIntegral_mono _ fun k y => ?_
          rw [← ENNReal.ofReal_mul hc₁nn]
          apply ENNReal.ofReal_le_ofReal
          have h1 := one_le_factor (D := D) hεpos' (pow_le_pow_left₀ (hδpos n).le (hδle n) 2)
            (extEv_nonneg Z k y) (extEv_le_one Z k y)
            (add_pos_of_nonneg_of_pos (extEv_nonneg Z k y) (pow_pos (hδpos n) 2)) hD
          rw [← hc₁] at h1
          have h0 : 0 ≤ 2 ^ D * ‖F₀ k y - Fn n k y‖ ^ 2 * Real.exp (-X.wt (D + j) k y) := by
            positivity
          simp only [Pi.sub_apply]
          nlinarith [mul_le_mul_of_nonneg_left h1 h0]
      _ = ENNReal.ofReal c₁ * chartIntegral X.A (fun k y => ENNReal.ofReal (2 ^ D *
            ‖F₀ k y - Fn n k y‖ ^ 2 * Real.exp (-X.wt (D + j) k y) *
            extFactor D ε (δ n) (extEv Z k y))) :=
          chartIntegral_const_mul _ _ ENNReal.ofReal_ne_top _
      _ ≤ ENNReal.ofReal c₁ * ENNReal.ofReal B := by gcongr; exact hFnbd n
      _ = ENNReal.ofReal (c₁ * B) := (ENNReal.ofReal_mul hc₁nn).symm

  have hF₀m : ∀ (c : ℝ≥0∞) (k : Fin X.A.n), AEMeasurable (fun y => c * ENNReal.ofReal (2 ^ D *
      ‖F₀ k ((X.A.chart k).symm y)‖ ^ 2 * Real.exp (-X.wt (D + j) k ((X.A.chart k).symm y))))
      (volume.restrict (piece X.A k)) :=
    fun c k => (aem_dens' X (D + j) k (F₀ k) (hF₀c k)).const_mul c
  have hFnN : ∀ n, topNormSq X.A (X.wt (D + j)) (Fn n) ≤
      ENNReal.ofReal (2 * θ + 2 * (c₁ * B)) := by
    intro n
    calc topNormSq X.A (X.wt (D + j)) (Fn n)
        ≤ chartIntegral X.A (fun k y => ENNReal.ofReal 2 * ENNReal.ofReal (2 ^ D * ‖F₀ k y‖ ^ 2 *
            Real.exp (-X.wt (D + j) k y)) + ENNReal.ofReal 2 * ENNReal.ofReal (2 ^ D *
            ‖(F₀ - Fn n) k y‖ ^ 2 * Real.exp (-X.wt (D + j) k y))) := by
          unfold topNormSq
          refine chartIntegral_mono _ fun k y => ?_
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have htri : ‖Fn n k y‖ ≤ ‖F₀ k y‖ + ‖(F₀ - Fn n) k y‖ := by
            simpa using norm_sub_le (F₀ k y) (F₀ k y - Fn n k y)
          have hp : 0 ≤ 2 ^ D * Real.exp (-X.wt (D + j) k y) := by positivity
          have hsq : ‖Fn n k y‖ ^ 2 ≤ 2 * ‖F₀ k y‖ ^ 2 + 2 * ‖(F₀ - Fn n) k y‖ ^ 2 := by
            nlinarith [norm_nonneg (Fn n k y), norm_nonneg (F₀ k y),
              norm_nonneg ((F₀ - Fn n) k y), sq_nonneg (‖F₀ k y‖ - ‖(F₀ - Fn n) k y‖)]
          nlinarith [mul_le_mul_of_nonneg_right hsq hp]
      _ = ENNReal.ofReal 2 * topNormSq X.A (X.wt (D + j)) F₀ +
            ENNReal.ofReal 2 * topNormSq X.A (X.wt (D + j)) (F₀ - Fn n) := by
          rw [chartIntegral_add _ _ _ (hF₀m _), chartIntegral_const_mul _ _ ENNReal.ofReal_ne_top,
            chartIntegral_const_mul _ _ ENNReal.ofReal_ne_top]
          rfl
      _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal θ + ENNReal.ofReal 2 * ENNReal.ofReal (c₁ * B) := by
          exact add_le_add (mul_le_mul_right hF₀n _) (mul_le_mul_right (hFnb n) _)
      _ = ENNReal.ofReal (2 * θ + 2 * (c₁ * B)) := by
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]

  obtain ⟨φ', hφ', G, hGmem, hGlim⟩ := hC D X (D + j) Fn (2 * θ + 2 * (c₁ * B)) hFnmem hFnN
  have hsub : ∀ k y, Tendsto (fun m => F₀ k y - Fn (φ' m) k y) atTop (𝓝 (F₀ k y - G k y)) :=
    fun k y => tendsto_const_nhds.sub (hGlim k y)
  have hcontG : ∀ k, ContinuousOn (G k ∘ (X.A.chart k).symm) (X.A.chart k).target :=
    fun k => continuousOn_of_holoOn X.A k (hGmem.1 k)

  have hGb : topNormSq X.A (X.wt (D + j)) (F₀ - G) ≤ ENNReal.ofReal (c₁ * B) := by
    unfold topNormSq
    refine chartIntegral_le_of_liminf X.A (fun m k y => ENNReal.ofReal (2 ^ D *
      ‖(F₀ - Fn (φ' m)) k y‖ ^ 2 * Real.exp (-X.wt (D + j) k y))) _ _ (fun m k => ?_)
      (fun m => hFnb (φ' m)) (fun k y => ?_)
    · exact aem_dens' X (D + j) k (fun x => F₀ k x - Fn (φ' m) k x) ((hF₀c k).sub (hcontFn _ k))
    · have ht : Tendsto (fun m => ENNReal.ofReal (2 ^ D * ‖(F₀ - Fn (φ' m)) k y‖ ^ 2 *
          Real.exp (-X.wt (D + j) k y))) atTop (𝓝 (ENNReal.ofReal (2 ^ D * ‖(F₀ - G) k y‖ ^ 2 *
          Real.exp (-X.wt (D + j) k y)))) :=
        ENNReal.tendsto_ofReal ((((hsub k y).norm.pow 2).const_mul _).mul_const _)
      exact ht.liminf_eq.ge

  have hGw : chartIntegral X.A (fun k y => ENNReal.ofReal (2 ^ D * ‖(F₀ - G) k y‖ ^ 2 *
      Real.exp (-X.wt (D + j) k y) * extFactor D ε 0 (extEv Z k y))) ≤ ENNReal.ofReal B := by
    refine chartIntegral_le_of_liminf X.A (fun m k y => ENNReal.ofReal (2 ^ D *
      ‖F₀ k y - Fn (φ' m) k y‖ ^ 2 * Real.exp (-X.wt (D + j) k y) *
      extFactor D ε (δ (φ' m)) (extEv Z k y))) _ _ (fun m k => ?_) (fun m => hFnbd (φ' m))
      (fun k y => ?_)
    · exact aem_dens Z (D + j) k (fun x => F₀ k x - Fn (φ' m) k x)
        ((hF₀c k).sub (hcontFn _ k)) _ (measurable_extFactor D ε _)
    · rcases (extEv_nonneg Z k y).lt_or_eq with htpos | ht0
      · have hfac : Tendsto (fun m => extFactor D ε (δ (φ' m)) (extEv Z k y)) atTop
            (𝓝 (extFactor D ε 0 (extEv Z k y))) := by
          unfold extFactor
          refine Tendsto.div_const (Tendsto.inv₀ ?_ ?_) _
          · exact (tendsto_const_nhds.add ((hδlim.comp hφ'.tendsto_atTop).pow 2)).pow D
          · refine pow_ne_zero _ ?_
            rw [zero_pow two_ne_zero, add_zero]
            exact htpos.ne'
        have ht : Tendsto (fun m => ENNReal.ofReal (2 ^ D * ‖F₀ k y - Fn (φ' m) k y‖ ^ 2 *
            Real.exp (-X.wt (D + j) k y) * extFactor D ε (δ (φ' m)) (extEv Z k y))) atTop
            (𝓝 (ENNReal.ofReal (2 ^ D * ‖(F₀ - G) k y‖ ^ 2 * Real.exp (-X.wt (D + j) k y) *
              extFactor D ε 0 (extEv Z k y)))) :=
          ENNReal.tendsto_ofReal (((((hsub k y).norm.pow 2).const_mul _).mul_const _).mul hfac)
        exact ht.liminf_eq.ge
      · have h0 : extFactor D ε 0 (extEv Z k y) = 0 := by
          rw [← ht0]
          simp [extFactor, zero_pow (show D ≠ 0 by omega)]
        rw [h0, mul_zero, ENNReal.ofReal_zero]
        exact bot_le

  have hres0 := hN D X Z (D + j) ε hD hεpos' (F₀ - G) (fun k => (hF₀c k).sub (hcontG k))
    (fun k l x hx => by
      simp only [Pi.sub_apply]
      rw [hF₀tr k l x hx, hGmem.2.1 k l x hx]
      ring)
    (lt_of_le_of_lt hGw ENNReal.ofReal_lt_top)
  refine ⟨G, hGmem, fun x hx => ?_, ?_⟩
  · have h := hres0 x hx
    have h' : G (chartIdx X.A x) x = F₀ (chartIdx X.A x) x := by
      simp only [Pi.sub_apply, sub_eq_zero] at h
      exact h.symm
    rw [← hF₀res x hx]
    simp only [res, h']
  ·
    have hnum : 201 * θ + 201 / 200 * (c₁ * B) ≤ 140 * K := by
      have he := Real.exp_one_lt_d9
      have hl := Real.log_two_lt_d9
      have he0 := Real.exp_pos 1
      have hq : (1 + ε ^ 2) ^ D ≤ 201 / 200 := by linarith [hεb]
      have hc₁le : c₁ ≤ 2 * Real.exp 1 * (201 / 200) := by
        rw [hc₁]; gcongr
      have hel : Real.exp 1 * Real.log 2 < 1.8842 := by
        nlinarith [mul_lt_mul_of_pos_right he hl0]
      calc 201 * θ + 201 / 200 * (c₁ * B)
          ≤ 201 * θ + 201 / 200 * (2 * Real.exp 1 * (201 / 200) * B) := by
            have := mul_le_mul_of_nonneg_right hc₁le hBnn
            linarith
        _ = K * (2.01 + 1.010025 * (72 * (Real.exp 1 * Real.log 2) + 0.02 * Real.exp 1)) := by
            rw [hBeq, hθ]; ring
        _ ≤ K * 140 := by
            apply mul_le_mul_of_nonneg_left _ hK0
            nlinarith
        _ = 140 * K := by ring
    calc topNormSq X.A (X.wt (D + j)) G
        ≤ chartIntegral X.A (fun k y => ENNReal.ofReal 201 * ENNReal.ofReal (2 ^ D *
            ‖F₀ k y‖ ^ 2 * Real.exp (-X.wt (D + j) k y)) + ENNReal.ofReal (201 / 200) *
            ENNReal.ofReal (2 ^ D * ‖(F₀ - G) k y‖ ^ 2 * Real.exp (-X.wt (D + j) k y))) := by
          unfold topNormSq
          refine chartIntegral_mono _ fun k y => ?_
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have htri : ‖G k y‖ ≤ ‖F₀ k y‖ + ‖(F₀ - G) k y‖ := by
            simpa using norm_sub_le (F₀ k y) (F₀ k y - G k y)
          have hp : 0 ≤ 2 ^ D * Real.exp (-X.wt (D + j) k y) := by positivity
          have hsq : ‖G k y‖ ^ 2 ≤ 201 * ‖F₀ k y‖ ^ 2 + 201 / 200 * ‖(F₀ - G) k y‖ ^ 2 := by
            nlinarith [norm_nonneg (G k y), norm_nonneg (F₀ k y), norm_nonneg ((F₀ - G) k y),
              sq_nonneg (200 * ‖F₀ k y‖ - ‖(F₀ - G) k y‖)]
          nlinarith [mul_le_mul_of_nonneg_right hsq hp]
      _ = ENNReal.ofReal 201 * topNormSq X.A (X.wt (D + j)) F₀ +
            ENNReal.ofReal (201 / 200) * topNormSq X.A (X.wt (D + j)) (F₀ - G) := by
          rw [chartIntegral_add _ _ _ (hF₀m _), chartIntegral_const_mul _ _ ENNReal.ofReal_ne_top,
            chartIntegral_const_mul _ _ ENNReal.ofReal_ne_top]
          rfl
      _ ≤ ENNReal.ofReal 201 * ENNReal.ofReal θ +
            ENNReal.ofReal (201 / 200) * ENNReal.ofReal (c₁ * B) := by
          exact add_le_add (mul_le_mul_right hF₀n _) (mul_le_mul_right hGb _)
      _ = ENNReal.ofReal (201 * θ + 201 / 200 * (c₁ * B)) := by
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ ENNReal.ofReal (140 * K) := ENNReal.ofReal_le_ofReal hnum
end ExtensionLemma
end GroundTheory.Heights₂.Heights.EffectiveHS
