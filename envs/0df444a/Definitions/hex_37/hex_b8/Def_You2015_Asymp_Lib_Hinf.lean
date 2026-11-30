-- Prove2me | Definitions.hex_37.hex_b8.Def_You2015_Asymp_Lib_Hinf
-- name    : You2015_Asymp_Lib_Hinf
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T16:57:31.260581+00:00
-- url     : https://prove2.me/theorems/37b87de0-8259-5a7c-87a6-b67ab4294f59
-- title:
--   Support library for You et al. (2015): $H_\infty$ stability of the sampled hybrid system
-- statement:
--   Under Assumptions 2.1, 2.2 and 3.1 and condition (3.5) of You, Liu, Lu, Mao and Qiu (2015), a solution $x$ of the sampled-data hybrid SDE is $H_\infty$ stable:
--   $$\int_0^\infty\mathbb E|x(s)|^2\,ds<\infty .$$
--
--   This is Theorem 3.2 of the paper. The proof combines the stopped Dynkin inequality with the Young-inequality bound $LU\le\frac{K_3^2}{4\lambda_1}|x-x(\delta)|^2-\lambda_2|x|^2$ and the stopped sampling estimate. It then lets the localization radius and the horizon tend to infinity.
-- source:
--   S. You, Stabilization of Hybrid Systems by Feedback Control Based on Discrete-Time State Observations, PhD thesis, Univ. of Strathclyde, 2015, Ch. 4 (You, Liu, Lu, Mao, Qiu, SIAM J. Control Optim. 53(2) 2015), Section 3 (Theorems 3.1-3.2, Lemma 3.4, (3.15))

import Definitions.hex_91.hex_11.Def_You2015_Asymp_Lib_Dynkin
import Definitions.hex_2d.hex_e1.Def_You2015_Asymp_Lib_Samp
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace You2015.Asymp.Lib
open You2015.Shared
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
theorem hinf_measurable_x {n : ℕ} {𝓕 : Filtration ℝ≥0 mΩ}
    {x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hx : IsStronglyProgressive 𝓕 x) : Measurable (fun z : ℝ≥0 × Ω => x z.1 z.2) := by
  have hk : ∀ k : ℕ, Measurable (fun z : ℝ≥0 × Ω => x (min z.1 k) z.2) := by
    intro k
    have h1 := (hx (k : ℝ≥0)).measurable
    have h2 : Measurable[Subtype.instMeasurableSpace.prod mΩ]
        (fun p : Set.Iic (k : ℝ≥0) × Ω => x p.1 p.2) :=
      h1.mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono (𝓕.le _))) le_rfl
    have h3 : Measurable (fun z : ℝ≥0 × Ω =>
        ((⟨min z.1 k, Set.mem_Iic.2 (min_le_right _ _)⟩ : Set.Iic (k : ℝ≥0)), z.2)) :=
      ((measurable_fst.min measurable_const).subtype_mk).prodMk measurable_snd
    exact h2.comp h3
  refine measurable_of_tendsto_metrizable hk ?_
  rw [tendsto_pi_nhds]
  intro z
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ⌈z.1⌉₊] with k hk
  have : z.1 ≤ (k : ℝ≥0) := (Nat.le_ceil z.1).trans (by exact_mod_cast hk)
  simp [min_eq_left this]
theorem hinf_measurable_delta (τ : ℝ≥0) : Measurable (delta τ) := by
  unfold delta
  exact ((measurable_from_nat (f := fun k : ℕ => (k : ℝ≥0))).comp
    (measurable_id.div_const τ).nat_floor).mul_const τ
theorem hinf_delta_le {τ : ℝ≥0} (t : ℝ≥0) : delta τ t ≤ t := by
  unfold delta
  rcases eq_or_ne τ 0 with h | h
  · simp [h]
  · calc (⌊t / τ⌋₊ : ℝ≥0) * τ ≤ (t / τ) * τ := by
          gcongr; exact Nat.floor_le (by positivity)
      _ = t := div_mul_cancel₀ t h
theorem hinf_isStop_measurable {𝓕 : Filtration ℝ≥0 mΩ} {σ : Ω → ℝ≥0} (h : IsStop 𝓕 σ) :
    Measurable σ :=
  measurable_of_Iic fun t => 𝓕.le t _ (h t)
theorem hinf_meas_stopInt {G : ℝ → Ω → ℝ≥0∞} (hG : Measurable (fun z : ℝ × Ω => G z.1 z.2))
    {σ : Ω → ℝ≥0} (hσ : Measurable σ) :
    Measurable (fun ω => ∫⁻ v in Set.Ico (0 : ℝ) (σ ω), G v ω) := by
  have hset : MeasurableSet {p : Ω × ℝ | 0 ≤ p.2 ∧ p.2 < (σ p.1 : ℝ)} :=
    (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (measurable_coe_nnreal_real.comp (hσ.comp measurable_fst)))
  have hG' : Measurable (fun p : Ω × ℝ => G p.2 p.1) := hG.comp measurable_swap
  have heq : (fun ω => ∫⁻ v in Set.Ico (0 : ℝ) (σ ω), G v ω) = fun ω =>
      ∫⁻ v, Set.indicator {p : Ω × ℝ | 0 ≤ p.2 ∧ p.2 < (σ p.1 : ℝ)}
        (fun p => G p.2 p.1) (ω, v) := by
    funext ω
    rw [← lintegral_indicator measurableSet_Ico]
    congr 1
  rw [heq]
  exact (hG'.indicator hset).lintegral_prod_right'
theorem hinf_ofReal_mul_sq {E : Type*} [NormedAddCommGroup E] {a : ℝ} (ha : 0 ≤ a) (y : E) :
    ENNReal.ofReal (a * ‖y‖ ^ 2) = ENNReal.ofReal a * ‖y‖ₑ ^ 2 := by
  rw [ENNReal.ofReal_mul ha, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
theorem hinf_hitT_mono {n : ℕ} {x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {R R' : ℝ≥0}
    (h : R ≤ R') (T : ℝ≥0) (ω : Ω) : hitT x R T ω ≤ hitT x R' T ω := by
  unfold hitT
  apply csInf_le_csInf (OrderBot.bddBelow _) ⟨T, Or.inr rfl⟩
  intro t ht
  rcases ht with ht | ht
  · left
    simp only [Set.mem_setOf_eq] at ht ⊢
    exact le_trans (by exact_mod_cast h) ht
  · right; exact ht
theorem hinf_const {K₁ K₂ K₃ lam₁ lam₂ τ : ℝ} (hl1 : 0 < lam₁) (hK3 : 0 < K₃) (hτ : 0 < τ)
    (hτK : τ ≤ 1 / (4 * K₃))
    (h : τ * K₃ ^ 2 / lam₁ * (2 * τ * (K₁ ^ 2 + 2 * K₃ ^ 2) + K₂ ^ 2) < lam₂) :
    0 ≤ 2 * τ * (2 * τ * (K₁ ^ 2 + 2 * K₃ ^ 2) + K₂ ^ 2) / (1 - 8 * τ ^ 2 * K₃ ^ 2) ∧
    K₃ ^ 2 / (4 * lam₁) * (2 * τ * (2 * τ * (K₁ ^ 2 + 2 * K₃ ^ 2) + K₂ ^ 2)
      / (1 - 8 * τ ^ 2 * K₃ ^ 2)) < lam₂ := by
  have h1 : τ * K₃ ≤ 1 / 4 := by
    rw [le_div_iff₀ (by positivity)] at hτK
    nlinarith
  have hpos := mul_pos hτ hK3
  have hden : 1 / 2 ≤ 1 - 8 * τ ^ 2 * K₃ ^ 2 := by nlinarith [mul_le_mul h1 h1 hpos.le (by norm_num)]
  set X := 2 * τ * (K₁ ^ 2 + 2 * K₃ ^ 2) + K₂ ^ 2 with hXdef
  have hX : 0 ≤ X := by positivity
  have hκ : 2 * τ * X / (1 - 8 * τ ^ 2 * K₃ ^ 2) ≤ 4 * τ * X := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hden (by positivity : (0 : ℝ) ≤ 4 * τ * X)]
  refine ⟨div_nonneg (by positivity) (by linarith), ?_⟩
  calc K₃ ^ 2 / (4 * lam₁) * (2 * τ * X / (1 - 8 * τ ^ 2 * K₃ ^ 2))
      ≤ K₃ ^ 2 / (4 * lam₁) * (4 * τ * X) := by gcongr
    _ = τ * K₃ ^ 2 / lam₁ * X := by field_simp
    _ < lam₂ := h
theorem hinf_LUs_le {n m N : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ} {r₀ : Fin N}
    {P : Measure Ω} {S : HybridSetup P m N Γ r₀}
    {f u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → Fin m → EuclideanSpace ℝ (Fin n)}
    {K₃ : ℝ} (h22 : Assumption22 u K₃)
    {U Ut : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → ℝ}
    {Ux : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
    {Uxx : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
    {lam₁ lam₂ : ℝ} (h31 : Assumption31 Γ f u g U Ut Ux Uxx lam₁ lam₂)
    {τ : ℝ≥0} {x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (v : ℝ≥0) (ω : Ω) :
    LUs Γ S f u g τ x U Ut Ux Uxx v ω ≤
      K₃ ^ 2 / (4 * lam₁) * ‖x v ω - x (delta τ v) ω‖ ^ 2 - lam₂ * ‖x v ω‖ ^ 2 := by
  obtain ⟨hl1, -, h3⟩ := h31
  have hL := h3 (x v ω) (S.r v ω) v
  have hlip := h22.2.1 (x (delta τ v) ω) (x v ω) (S.r v ω) v
  have key : LUs Γ S f u g τ x U Ut Ux Uxx v ω = LU Γ f u g U Ut Ux Uxx (x v ω) (S.r v ω) v
      + Ux (x v ω) (S.r v ω) v (u (x (delta τ v) ω) (S.r v ω) v - u (x v ω) (S.r v ω) v) := by
    simp only [LUs, LU, drift, map_add, map_sub]
    ring
  have hb : Ux (x v ω) (S.r v ω) v (u (x (delta τ v) ω) (S.r v ω) v - u (x v ω) (S.r v ω) v)
      ≤ ‖Ux (x v ω) (S.r v ω) v‖ * (K₃ * ‖x v ω - x (delta τ v) ω‖) := by
    calc _ ≤ |Ux (x v ω) (S.r v ω) v (u (x (delta τ v) ω) (S.r v ω) v - u (x v ω) (S.r v ω) v)| :=
          le_abs_self _
      _ ≤ ‖Ux (x v ω) (S.r v ω) v‖ * ‖u (x (delta τ v) ω) (S.r v ω) v - u (x v ω) (S.r v ω) v‖ := by
          rw [← Real.norm_eq_abs]; exact (Ux (x v ω) (S.r v ω) v).le_opNorm _
      _ ≤ _ := by
          gcongr
          rw [norm_sub_rev (x v ω)]; exact hlip
  have hy : ‖Ux (x v ω) (S.r v ω) v‖ * (K₃ * ‖x v ω - x (delta τ v) ω‖)
      - lam₁ * ‖Ux (x v ω) (S.r v ω) v‖ ^ 2 ≤ K₃ ^ 2 / (4 * lam₁) * ‖x v ω - x (delta τ v) ω‖ ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (2 * lam₁ * ‖Ux (x v ω) (S.r v ω) v‖ - K₃ * ‖x v ω - x (delta τ v) ω‖)]
  rw [key]
  linarith
theorem h_inf_lib {n m N : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ} (hΓ : IsGenerator Γ) {r₀ : Fin N}
    {P : Measure Ω} [IsProbabilityMeasure P] {S : HybridSetup P m N Γ r₀}
    {f u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → Fin m → EuclideanSpace ℝ (Fin n)}
    {K₁ K₂ K₃ : ℝ} (h21 : Assumption21 f g K₁ K₂) (h22 : Assumption22 u K₃)
    {U Ut : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → ℝ}
    {Ux : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
    {Uxx : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
    (hU : C21 U Ut Ux Uxx) {lam₁ lam₂ : ℝ} (h31 : Assumption31 Γ f u g U Ut Ux Uxx lam₁ lam₂)
    {τ : ℝ≥0} (h35 : Condition35 K₁ K₂ K₃ lam₁ lam₂ τ) {x₀ : EuclideanSpace ℝ (Fin n)}
    {x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {J : Fin m → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hx : IsSol S f u g τ x₀ x J) :
    ∫⁻ s in Set.Ici (0 : ℝ), ∫⁻ ω, ‖x s.toNNReal ω‖ₑ ^ 2 ∂P < ⊤ := by
  obtain ⟨hl1, hl2, h3⟩ := h31
  have hτ : 0 < τ := h35.1
  have hτK : (τ : ℝ) ≤ 1 / (4 * K₃) := h35.2.2
  have hK3 : 0 < K₃ := h22.1
  have hτr : (0 : ℝ) < τ := by exact_mod_cast hτ
  obtain ⟨hκ0, hcκ⟩ := hinf_const hl1 hK3 hτr hτK h35.2.1
  set c : ℝ := K₃ ^ 2 / (4 * lam₁) with hc
  set κ : ℝ := 2 * τ * (2 * τ * (K₁ ^ 2 + 2 * K₃ ^ 2) + K₂ ^ 2) / (1 - 8 * τ ^ 2 * K₃ ^ 2)
    with hκ
  have hc0 : 0 ≤ c := by positivity
  set d : ℝ := lam₂ - c * κ with hd
  have hdpos : 0 < d := by linarith
  have hxm := hinf_measurable_x hx.prog
  have hxδm : Measurable (fun z : ℝ≥0 × Ω => x (delta τ z.1) z.2) :=
    hxm.comp (((hinf_measurable_delta τ).comp measurable_fst).prodMk measurable_snd)
  set F : ℝ → Ω → ℝ≥0∞ := fun v ω => ‖x v.toNNReal ω‖ₑ ^ 2 with hF
  have hFm : Measurable (fun z : ℝ × Ω => F z.1 z.2) :=
    ((hxm.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)).enorm).pow_const 2
  set U' : ℝ≥0∞ := ENNReal.ofReal (U x₀ r₀ 0) with hU'
  have stepB : ∀ T R : ℝ≥0, ‖x₀‖ < R →
      ENNReal.ofReal d * ∫⁻ ω, ∫⁻ v in Set.Ico (0 : ℝ) (hitT x R T ω), F v ω ∂volume ∂P ≤ U' := by
    intro T R hR
    have hσ := hitT_isStop hx R T
    have hσT : ∀ ω, hitT x R T ω ≤ T := hitT_le R T
    have hRb := hitT_bound hx hR T
    have hpm : Measurable (fun z : ℝ≥0 × Ω => c * ‖x z.1 z.2 - x (delta τ z.1) z.2‖ ^ 2) :=
      measurable_const.mul ((hxm.sub hxδm).norm.pow_const 2)
    have hqm : Measurable (fun z : ℝ≥0 × Ω => lam₂ * ‖x z.1 z.2‖ ^ 2) :=
      measurable_const.mul (hxm.norm.pow_const 2)
    have hpb : ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ v < hitT x R T ω,
        c * ‖x v ω - x (delta τ v) ω‖ ^ 2 ≤ C := by
      refine ⟨c * (2 * R) ^ 2, ?_⟩
      filter_upwards [hRb] with ω hω v hv
      have h1 := hω v hv.le
      have h2 := hω (delta τ v) ((hinf_delta_le v).trans hv.le)
      have h3 : ‖x v ω - x (delta τ v) ω‖ ≤ 2 * R := by
        calc _ ≤ ‖x v ω‖ + ‖x (delta τ v) ω‖ := norm_sub_le _ _
          _ ≤ 2 * R := by linarith
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h3 2) hc0
    have hD := dynkin_le hΓ h21 h22 hU hτ hx hσ hσT hRb
      (p := fun v ω => c * ‖x v ω - x (delta τ v) ω‖ ^ 2) (q := fun v ω => lam₂ * ‖x v ω‖ ^ 2)
      hpm hqm (fun v ω => by positivity) (fun v ω => by positivity) hpb
      (Filter.Eventually.of_forall fun ω v _ => hinf_LUs_le h22 ⟨hl1, hl2, h3⟩ v ω)
    have hS := stopped_sampling h21 h22 hx hτ hτK hσ hσT hRb
    have eq_q : (∫⁻ ω, ∫⁻ v in Set.Ico (0 : ℝ) (hitT x R T ω),
        ENNReal.ofReal (lam₂ * ‖x v.toNNReal ω‖ ^ 2) ∂volume ∂P) =
        ENNReal.ofReal lam₂ * ∫⁻ ω, ∫⁻ v in Set.Ico (0 : ℝ) (hitT x R T ω), F v ω ∂volume ∂P := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1; funext ω
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1; funext v
      exact hinf_ofReal_mul_sq hl2.le _
    have eq_p : (∫⁻ ω, ∫⁻ v in Set.Ico (0 : ℝ) (hitT x R T ω),
        ENNReal.ofReal (c * ‖x v.toNNReal ω - x (delta τ v.toNNReal) ω‖ ^ 2) ∂volume ∂P) =
        ENNReal.ofReal c * ∫⁻ ω, ∫⁻ v in Set.Ico (0 : ℝ) (hitT x R T ω),
          ‖x v.toNNReal ω - x (delta τ v.toNNReal) ω‖ₑ ^ 2 ∂volume ∂P := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1; funext ω
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1; funext v
      exact hinf_ofReal_mul_sq hc0 _
    rw [eq_q, eq_p] at hD
    set A := ∫⁻ ω, ∫⁻ v in Set.Ico (0 : ℝ) (hitT x R T ω), F v ω ∂volume ∂P with hA
    have hAfin : A ≠ ⊤ := by
      refine (lt_of_le_of_lt (b := ENNReal.ofReal ((R : ℝ) ^ 2) * ENNReal.ofReal T) ?_ ?_).ne
      · calc A ≤ ∫⁻ _ω, ENNReal.ofReal ((R : ℝ) ^ 2) * ENNReal.ofReal T ∂P := by
              apply lintegral_mono_ae
              filter_upwards [hRb] with ω hω
              calc ∫⁻ v in Set.Ico (0 : ℝ) (hitT x R T ω), F v ω
                  ≤ ∫⁻ v in Set.Ico (0 : ℝ) (hitT x R T ω), ENNReal.ofReal ((R : ℝ) ^ 2) := by
                    apply lintegral_mono_ae
                    refine (ae_restrict_iff' measurableSet_Ico).2 (Filter.Eventually.of_forall ?_)
                    intro v hv
                    have hv' : v.toNNReal ≤ hitT x R T ω :=
                      Real.toNNReal_le_iff_le_coe.2 hv.2.le
                    have := hω _ hv'
                    simp only [hF]
                    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
                    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) this 2)
                _ = ENNReal.ofReal ((R : ℝ) ^ 2) * ENNReal.ofReal (hitT x R T ω) := by
                    rw [setLIntegral_const, Real.volume_Ico, sub_zero]
                _ ≤ ENNReal.ofReal ((R : ℝ) ^ 2) * ENNReal.ofReal T := by
                    gcongr
                    exact_mod_cast hσT ω
          _ = ENNReal.ofReal ((R : ℝ) ^ 2) * ENNReal.ofReal T := by
              rw [lintegral_const, measure_univ, mul_one]
      · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    have h1 : ENNReal.ofReal lam₂ * A ≤ U' + ENNReal.ofReal (c * κ) * A := by
      calc ENNReal.ofReal lam₂ * A ≤ _ + ENNReal.ofReal lam₂ * A := le_add_self
        _ ≤ _ := hD
        _ ≤ U' + ENNReal.ofReal c * (ENNReal.ofReal κ * A) := by gcongr
        _ = U' + ENNReal.ofReal (c * κ) * A := by
            rw [ENNReal.ofReal_mul hc0, mul_assoc]
    have hsub : ENNReal.ofReal d = ENNReal.ofReal lam₂ - ENNReal.ofReal (c * κ) :=
      ENNReal.ofReal_sub _ (mul_nonneg hc0 hκ0)
    rw [hsub, ENNReal.sub_mul (fun _ _ => hAfin)]
    exact tsub_le_iff_right.2 h1
  set K : ℝ≥0∞ := U' / ENNReal.ofReal d with hK
  have hdne : ENNReal.ofReal d ≠ 0 := (ENNReal.ofReal_pos.2 hdpos).ne'
  have stepC : ∀ T : ℝ≥0, ∫⁻ ω, ∫⁻ v in Set.Ico (0 : ℝ) T, F v ω ∂volume ∂P ≤ K := by
    intro T
    set Rk : ℕ → ℝ≥0 := fun k => ‖x₀‖₊ + 1 + k with hRk
    have hRk_gt : ∀ k, ‖x₀‖ < Rk k := by
      intro k
      have : (‖x₀‖₊ : ℝ) < ‖x₀‖₊ + 1 + k := by
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith
      simpa [hRk] using this
    set gk : ℕ → Ω → ℝ≥0∞ := fun k ω => ∫⁻ v in Set.Ico (0 : ℝ) (hitT x (Rk k) T ω), F v ω
      with hgk
    have hgm : ∀ k, Measurable (gk k) := fun k =>
      hinf_meas_stopInt hFm (hinf_isStop_measurable (hitT_isStop hx (Rk k) T))
    have hmono : Monotone gk := by
      intro k k' hkk' ω
      apply lintegral_mono_set
      apply Set.Ico_subset_Ico_right
      have : Rk k ≤ Rk k' := by
        simp only [hRk]; gcongr
      exact_mod_cast hinf_hitT_mono this T ω
    calc ∫⁻ ω, ∫⁻ v in Set.Ico (0 : ℝ) T, F v ω ∂volume ∂P ≤ ∫⁻ ω, ⨆ k, gk k ω ∂P := by
          apply lintegral_mono_ae
          filter_upwards [hitT_eventually hx T] with ω hω
          obtain ⟨R₀, hR₀⟩ := hω
          refine le_iSup_of_le ⌈R₀⌉₊ (le_of_eq ?_)
          have hge : R₀ ≤ Rk ⌈R₀⌉₊ := by
            calc R₀ ≤ (⌈R₀⌉₊ : ℝ≥0) := Nat.le_ceil R₀
              _ ≤ _ := by simp only [hRk]; exact le_add_self
          simp only [hgk, hR₀ _ hge]
      _ = ⨆ k, ∫⁻ ω, gk k ω ∂P := lintegral_iSup hgm hmono
      _ ≤ K := by
          refine iSup_le fun k => ?_
          rw [hK, ENNReal.le_div_iff_mul_le (Or.inl hdne) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
          exact stepB T (Rk k) (hRk_gt k)
  have stepD : ∫⁻ ω, ∫⁻ v in Set.Ici (0 : ℝ), F v ω ∂volume ∂P ≤ K := by
    have hU : Set.Ici (0 : ℝ) = ⋃ k : ℕ, Set.Ico (0 : ℝ) k := by
      ext v
      simp only [Set.mem_Ici, Set.mem_iUnion, Set.mem_Ico]
      constructor
      · intro hv
        obtain ⟨k, hk⟩ := exists_nat_gt v
        exact ⟨k, hv, hk⟩
      · rintro ⟨k, hv, -⟩; exact hv
    have hsmono : Monotone (fun k : ℕ => Set.Ico (0 : ℝ) k) := by
      intro k k' h
      exact Set.Ico_subset_Ico_right (by exact_mod_cast h)
    have hpt : ∀ ω, ∫⁻ v in Set.Ici (0 : ℝ), F v ω = ⨆ k : ℕ, ∫⁻ v in Set.Ico (0 : ℝ) k, F v ω := by
      intro ω
      have hw : ∀ s : Set ℝ, MeasurableSet s →
          ∫⁻ v in s, F v ω = (volume.withDensity (fun v => F v ω)) s := fun s hs =>
        (withDensity_apply _ hs).symm
      rw [hw _ measurableSet_Ici, hU, hsmono.measure_iUnion]
      congr 1; funext k
      rw [hw _ measurableSet_Ico]
    have hmk : ∀ k : ℕ, Measurable (fun ω => ∫⁻ v in Set.Ico (0 : ℝ) k, F v ω) := fun k => by
      have := hinf_meas_stopInt hFm (σ := fun _ => (k : ℝ≥0)) measurable_const
      simpa using this
    have hmonok : Monotone (fun (k : ℕ) (ω : Ω) => ∫⁻ v in Set.Ico (0 : ℝ) k, F v ω) := by
      intro k k' h ω
      exact lintegral_mono_set (hsmono h)
    simp_rw [hpt]
    rw [lintegral_iSup hmk hmonok]
    refine iSup_le fun k => ?_
    have := stepC (k : ℝ≥0)
    simpa using this
  have hswap : (∫⁻ s in Set.Ici (0 : ℝ), ∫⁻ ω, ‖x s.toNNReal ω‖ₑ ^ 2 ∂P) =
      ∫⁻ ω, ∫⁻ v in Set.Ici (0 : ℝ), F v ω ∂volume ∂P :=
    lintegral_lintegral_swap hFm.aemeasurable
  rw [hswap]
  refine lt_of_le_of_lt stepD ?_
  exact ENNReal.div_lt_top ENNReal.ofReal_ne_top hdne
end You2015.Asymp.Lib


