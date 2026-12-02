-- Prove2me | solution 1 for Arxiv1803_10134.near_field_green_tensor
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-01T20:38:55.417698+00:00
-- url     : https://prove2.me/submissions/3699c899-588d-41c5-97cf-e254eea76470

import Mathlib
import Definitions.hex_eb.hex_de.Def_Arxiv1803_10134_Basic

open Complex MeasureTheory Filter Topology
open Arxiv1803_10134

private lemma norm_cexp_I_sub_one_le {z : ℝ} (hz : 0 ≤ z) :
    ‖cexp (I * (z : ℂ)) - 1‖ ≤ z := by
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) z,
      HasDerivWithinAt (fun t : ℝ => cexp (I * (t : ℂ))) (I * cexp (I * (t : ℂ))) (Set.Icc 0 z) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ => I * (t : ℂ)) (I * 1) t :=
      Complex.ofRealCLM.hasDerivAt.const_mul I
    have h2 : HasDerivAt (fun t : ℝ => cexp (I * (t : ℂ))) (cexp (I * (t : ℂ)) * (I * 1)) t :=
      h1.cexp
    exact (h2.congr_deriv (by ring)).hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) z, ‖I * cexp (I * (t : ℂ))‖ ≤ 1 := by
    intro t _
    rw [norm_mul, Complex.norm_I, one_mul, mul_comm I (t : ℂ), Complex.norm_exp_ofReal_mul_I]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hbound (convex_Icc 0 z)
    (Set.left_mem_Icc.mpr hz) (Set.right_mem_Icc.mpr hz)
  simpa [Real.norm_of_nonneg hz] using hmvt

private lemma norm_laurent_remainder_le {z : ℝ} (hz : 0 ≤ z) :
    ‖cexp (I * (z : ℂ)) * ((z : ℂ) ^ 2 + 3 * I * (z : ℂ) - 3) - (-3 - (z : ℂ) ^ 2 / 2)‖ ≤ z ^ 4 := by
  let q : ℝ → ℂ := fun t => 1 - (1 - I * (t : ℂ)) * cexp (I * (t : ℂ))
  have hq_deriv : ∀ t : ℝ, HasDerivAt q (-(t : ℂ) * cexp (I * (t : ℂ))) t := by
    intro t
    have hid : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have hlin : HasDerivAt (fun t : ℝ => (1 : ℂ) - I * (t : ℂ)) (0 - I * 1) t :=
      (hasDerivAt_const t (1 : ℂ)).sub (hid.const_mul I)
    have hexp : HasDerivAt (fun t : ℝ => cexp (I * (t : ℂ))) (cexp (I * (t : ℂ)) * (I * 1)) t :=
      (hid.const_mul I).cexp
    have hsub : HasDerivAt q
        (0 - ((0 - I * 1) * cexp (I * (t : ℂ)) + (1 - I * (t : ℂ)) * (cexp (I * (t : ℂ)) * (I * 1)))) t :=
      (hasDerivAt_const t (1 : ℂ)).sub (hlin.mul hexp)
    exact hsub.congr_deriv (by ring_nf; rw [Complex.I_sq]; ring)
  have hq_bound : ∀ t : ℝ, 0 ≤ t → ‖q t‖ ≤ t ^ 2 := by
    intro t ht
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ => (hq_deriv s).hasDerivWithinAt)
      (fun s hs => by
        rw [norm_mul, norm_neg, Complex.norm_real, mul_comm I (s : ℂ),
          Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_of_nonneg hs.1]
        exact hs.2)
      (convex_Icc 0 t) (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht)
    have hq0 : q 0 = 0 := by simp [q]
    rw [hq0, sub_zero, sub_zero, Real.norm_of_nonneg ht] at hmvt
    nlinarith
  let p : ℝ → ℂ := fun t => cexp (I * (t : ℂ)) * ((t : ℂ) ^ 2 + 3 * I * (t : ℂ) - 3) - (-3 - (t : ℂ) ^ 2 / 2)
  have hp_deriv : ∀ t : ℝ, HasDerivAt p ((t : ℂ) * q t) t := by
    intro t
    have hid : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have hexp : HasDerivAt (fun t : ℝ => cexp (I * (t : ℂ))) (cexp (I * (t : ℂ)) * (I * 1)) t :=
      (hid.const_mul I).cexp
    have hsq : HasDerivAt (fun t : ℝ => (t : ℂ) ^ 2) ((2 : ℕ) * (t : ℂ) ^ (2 - 1) * 1) t :=
      hid.pow 2
    have hpoly : HasDerivAt (fun t : ℝ => (t : ℂ) ^ 2 + 3 * I * (t : ℂ) - 3)
        ((2 : ℕ) * (t : ℂ) ^ (2 - 1) * 1 + 3 * I * 1 - 0) t :=
      (hsq.add (hid.const_mul (3 * I))).sub (hasDerivAt_const t (3 : ℂ))
    have hbase : HasDerivAt (fun t : ℝ => (-3 : ℂ) - (t : ℂ) ^ 2 / 2)
        (0 - ((2 : ℕ) * (t : ℂ) ^ (2 - 1) * 1) / 2) t :=
      (hasDerivAt_const t (-3 : ℂ)).sub (hsq.div_const 2)
    have htot := (hexp.mul hpoly).sub hbase
    exact htot.congr_deriv (by
      dsimp [q]
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hp_deriv s).hasDerivWithinAt)
    (fun s hs => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
      have hqs := hq_bound s hs.1
      have h1 : s * ‖q s‖ ≤ s * s ^ 2 := mul_le_mul_of_nonneg_left hqs hs.1
      have h2 : s ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ hs.1 hs.2 2
      have h3 : s * s ^ 2 ≤ z * z ^ 2 := mul_le_mul hs.2 h2 (sq_nonneg s) hz
      calc s * ‖q s‖ ≤ s * s ^ 2 := h1
        _ ≤ z * z ^ 2 := h3
        _ = z ^ 3 := by ring)
    (convex_Icc 0 z) (Set.left_mem_Icc.mpr hz) (Set.right_mem_Icc.mpr hz)
  have hp0 : p 0 = 0 := by simp [p]
  rw [hp0, sub_zero, sub_zero, Real.norm_of_nonneg hz] at hmvt
  calc ‖p z‖ ≤ z ^ 3 * z := hmvt
    _ = z ^ 4 := by ring

private lemma auxF_scalar_decomp (z : ℝ) (hz : z ≠ 0) :
    cexp (I * (z : ℂ)) / (z : ℂ) * (1 + 3 * I / (z : ℂ) - 3 / (z : ℂ) ^ 2) =
      -3 / (z : ℂ) ^ 3 - 1 / (2 * (z : ℂ)) +
      (cexp (I * (z : ℂ)) * ((z : ℂ) ^ 2 + 3 * I * (z : ℂ) - 3) - (-3 - (z : ℂ) ^ 2 / 2)) / (z : ℂ) ^ 3 := by
  have hzC : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
  field_simp [hzC]
  ring

private lemma outerC_smul_eq {k : ℝ} (hk : 0 < k) {x : Space} (hx : x ≠ 0) :
    ((3 : ℂ) / (‖k • x‖ : ℂ) ^ 2) • outerC (k • x) =
      ((3 : ℂ) / (‖x‖ : ℂ) ^ 2) • outerC x := by
  ext a b
  have hxnorm : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hknorm : ‖k • x‖ = k * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg hk.le]
  simp only [Matrix.smul_apply, smul_eq_mul, outerC, Matrix.vecMulVec_apply, PiLp.smul_apply, hknorm]
  push_cast
  field_simp [hkC, hxnorm]

private lemma norm_P_le (x : Space) (hx : x ≠ 0) (a b : Fin 3) :
    ‖((1 : Matrix (Fin 3) (Fin 3) ℂ) - ((3 : ℂ) / (‖x‖ : ℂ) ^ 2) • outerC x) a b‖ ≤ 4 := by
  have hxa : ‖(x a : ℂ)‖ ≤ ‖x‖ := by
    rw [Complex.norm_real]
    exact PiLp.norm_apply_le x a
  have hxb : ‖(x b : ℂ)‖ ≤ ‖x‖ := by
    rw [Complex.norm_real]
    exact PiLp.norm_apply_le x b
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, outerC,
    Matrix.vecMulVec_apply]
  calc ‖(if a = b then (1 : ℂ) else 0) - 3 / (‖x‖ : ℂ) ^ 2 * ((x a : ℂ) * (x b : ℂ))‖
      ≤ ‖if a = b then (1 : ℂ) else 0‖ + ‖3 / (‖x‖ : ℂ) ^ 2 * ((x a : ℂ) * (x b : ℂ))‖ := norm_sub_le _ _
    _ ≤ 1 + 3 / ‖x‖ ^ 2 * (‖x‖ * ‖x‖) := by
        have h1 : ‖if a = b then (1 : ℂ) else 0‖ ≤ 1 := by split_ifs <;> simp
        rw [norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hnorm_pos.le]
        have h3 : ‖(3 : ℂ)‖ = 3 := by norm_num
        rw [h3]
        have hmul : ‖(x a : ℂ)‖ * ‖(x b : ℂ)‖ ≤ ‖x‖ * ‖x‖ :=
          mul_le_mul hxa hxb (norm_nonneg _) hnorm_pos.le
        have hdiv : 3 / ‖x‖ ^ 2 * (‖(x a : ℂ)‖ * ‖(x b : ℂ)‖) ≤ 3 / ‖x‖ ^ 2 * (‖x‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
        linarith
    _ = 4 := by field_simp [hnorm_pos.ne']; ring

private lemma integrableOn_inv_norm_closedBall (R : ℝ) (hR : 0 < R) :
    IntegrableOn (fun x : Space => ‖x‖⁻¹) (Metric.closedBall 0 R) volume := by
  refine ⟨(continuous_norm.measurable.inv).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  -- Cover closedBall 0 R \ {0} by dyadic shells
  let S : ℕ → Set Space := fun k => {x | R / 2 ^ (k + 1) < ‖x‖ ∧ ‖x‖ ≤ R / 2 ^ k}
  have hcov : Metric.closedBall (0 : Space) R \ {0} ⊆ ⋃ k : ℕ, S k := by
    intro x hx
    have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx.2
    have hnorm_le : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx.1
    have hratio : 1 ≤ R / ‖x‖ := (one_le_div hnorm_pos).mpr hnorm_le
    obtain ⟨k, hk1, hk2⟩ : ∃ k : ℕ, (2 : ℝ) ^ k ≤ R / ‖x‖ ∧ R / ‖x‖ < (2 : ℝ) ^ (k + 1) := by
      have hex : ∃ n : ℕ, R / ‖x‖ < (2 : ℝ) ^ n := by
        obtain ⟨n, hn⟩ := exists_nat_gt (R / ‖x‖)
        exact ⟨n, hn.trans_le (by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le)⟩
      let m := Nat.find hex
      have hm : R / ‖x‖ < (2 : ℝ) ^ m := Nat.find_spec hex
      have hm_ne : m ≠ 0 := by
        intro h0
        rw [h0, pow_zero] at hm
        linarith
      refine ⟨m - 1, ?_, ?_⟩
      · have hlt : m - 1 < m := Nat.sub_lt (Nat.pos_of_ne_zero hm_ne) Nat.one_pos
        exact not_lt.mp (Nat.find_min hex hlt)
      · rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hm_ne)]
    refine Set.mem_iUnion.mpr ⟨k, ?_, ?_⟩
    · rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ (k + 1))]
      rw [div_lt_iff₀ hnorm_pos] at hk2
      linarith
    · rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ k)]
      rw [le_div_iff₀ hnorm_pos] at hk1
      linarith
  have hae_diff : (Metric.closedBall (0 : Space) R \ {0} : Set Space) =ᵐ[volume] Metric.closedBall (0 : Space) R := by
    rw [MeasureTheory.ae_eq_set]
    refine ⟨measure_mono_null (by intro x hx; exact absurd hx.1.1 hx.2) measure_empty, ?_⟩
    refine measure_mono_null (fun x hx => ?_) (measure_singleton (0 : Space))
    by_contra hx0
    exact hx.2 ⟨hx.1, hx0⟩
  have hdiff : ∫⁻ x in Metric.closedBall (0 : Space) R, ‖‖x‖⁻¹‖ₑ =
      ∫⁻ x in Metric.closedBall (0 : Space) R \ {0}, ‖‖x‖⁻¹‖ₑ :=
    (setLIntegral_congr hae_diff).symm
  rw [hdiff]
  calc ∫⁻ x in Metric.closedBall (0 : Space) R \ {0}, ‖‖x‖⁻¹‖ₑ
      ≤ ∫⁻ x in ⋃ k : ℕ, S k, ‖‖x‖⁻¹‖ₑ := lintegral_mono_set hcov
    _ ≤ ∑' k : ℕ, ∫⁻ x in S k, ‖‖x‖⁻¹‖ₑ := lintegral_iUnion_le S _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (8 / 3 * Real.pi * R ^ 2) * ((1 / 4 : ENNReal) ^ k) := by
        refine ENNReal.tsum_le_tsum fun k => ?_
        have hSsub : S k ⊆ Metric.closedBall (0 : Space) (R / 2 ^ k) := by
          intro x hx
          rw [Metric.mem_closedBall, dist_zero_right]
          exact hx.2
        have hbound : ∀ x ∈ S k, ‖‖x‖⁻¹‖ₑ ≤ ENNReal.ofReal (2 ^ (k + 1) / R) := by
          intro x hx
          have hpos : 0 < ‖x‖ := lt_trans (by positivity) hx.1
          rw [Real.enorm_eq_ofReal (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          rw [inv_le_comm₀ hpos (by positivity)]
          have : (2 ^ (k + 1) / R)⁻¹ = R / 2 ^ (k + 1) := by field_simp
          rw [this]
          exact hx.1.le
        calc ∫⁻ x in S k, ‖‖x‖⁻¹‖ₑ
            ≤ ∫⁻ _ in S k, ENNReal.ofReal (2 ^ (k + 1) / R) := setLIntegral_mono' (by
                exact (isOpen_lt continuous_const continuous_norm).measurableSet.inter
                  (isClosed_le continuous_norm continuous_const).measurableSet) hbound
          _ = ENNReal.ofReal (2 ^ (k + 1) / R) * volume (S k) := by rw [setLIntegral_const]
          _ ≤ ENNReal.ofReal (2 ^ (k + 1) / R) * volume (Metric.closedBall (0 : Space) (R / 2 ^ k)) := by
              gcongr
          _ = ENNReal.ofReal (2 ^ (k + 1) / R) *
              (ENNReal.ofReal (R / 2 ^ k) ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3)) := by
              rw [EuclideanSpace.volume_closedBall_fin_three]
          _ = ENNReal.ofReal (8 / 3 * Real.pi * R ^ 2) * ((1 / 4 : ENNReal) ^ k) := by
              have h14 : (1 / 4 : ENNReal) ^ k = ENNReal.ofReal ((1 / 4 : ℝ) ^ k) := by
                rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_div_of_pos (by norm_num)]
                simp
              rw [h14, ← ENNReal.ofReal_pow (by positivity : 0 ≤ R / 2 ^ k),
                ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_mul (by positivity)]
              congr 1
              have hpow : (2 : ℝ) ^ (k + 1) / R * ((R / 2 ^ k) ^ 3 * (Real.pi * 4 / 3)) =
                  8 / 3 * Real.pi * R ^ 2 * (1 / 4 : ℝ) ^ k := by
                rw [pow_succ, div_pow, one_div, inv_pow]
                have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
                have h4k : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
                  rw [← pow_mul, mul_comm, pow_mul]; norm_num
                rw [h4k]
                field_simp [hR.ne', h2k]
                ring
              exact hpow
    _ = ENNReal.ofReal (8 / 3 * Real.pi * R ^ 2) * ∑' k : ℕ, (1 / 4 : ENNReal) ^ k :=
        ENNReal.tsum_mul_left
    _ < ⊤ := by
        refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
        rw [ENNReal.tsum_geometric]
        have hlt : (1 / 4 : ENNReal) < 1 := by
          rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]
          norm_num
        have hne : (1 : ENNReal) - 1 / 4 ≠ 0 := tsub_pos_of_lt hlt |>.ne'
        exact ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hne)

theorem solution (rho0 cp cs om : ℝ) (hrho0 : 0 < rho0) (hcp : 0 < cp)
    (hcs : 0 < cs) (hom : 0 < om) :
    (∀ n : Space, ‖n‖ = 1 →
      Tendsto (fun t : ℝ => ((t ^ 3 : ℝ) : ℂ) • compressivePart cp om (t • n)) (𝓝[>] 0)
        (𝓝 (((3 * (cp / om) ^ 3 : ℝ) : ℂ) • (1 - (3 : ℂ) • outerC n))) ∧
      Tendsto (fun t : ℝ => ((t ^ 3 : ℝ) : ℂ) • shearPart cs om (t • n)) (𝓝[>] 0)
        (𝓝 (((-(3 / 2) * (cs / om) ^ 3 : ℝ) : ℂ) • (1 - (3 : ℂ) • outerC n)))) ∧
    Tendsto (fun x : Space => ((‖x‖ : ℝ) : ℂ) •
        (greenTensor rho0 cp cs om x 0 - nearFieldTensor rho0 cp cs x 0)) (𝓝[≠] 0) (𝓝 0) ∧
    (∀ a b : Fin 3, LocallyIntegrable (fun x : Space => nearFieldTensor rho0 cp cs x 0 a b) volume) := by
  have hkp : 0 < om / cp := div_pos hom hcp
  have hks : 0 < om / cs := div_pos hom hcs
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: t^3 • compressivePart and t^3 • shearPart as t → 0⁺
    intro n hn
    have haux_lim : ∀ (c : ℝ) (hc : 0 < c) (sgn : ℂ),
        Tendsto (fun t : ℝ =>
          ((t ^ 3 : ℝ) : ℂ) • ((cexp (I * ((om / c * ‖t • n‖ : ℝ) : ℂ)) / ((om / c * ‖t • n‖ : ℝ) : ℂ)) •
            (1 + sgn • auxF ((om / c) • (t • n))))) (𝓝[>] 0)
          (𝓝 ((sgn * ((-3 * (c / om) ^ 3 : ℝ) : ℂ)) • (1 - (3 : ℂ) • outerC n))) := by
      intro c hc sgn
      have hk : 0 < om / c := div_pos hom hc
      have hterm1 : Tendsto (fun t : ℝ =>
          ((t ^ 3 : ℝ) : ℂ) * (cexp (I * ((om / c * t : ℝ) : ℂ)) / ((om / c * t : ℝ) : ℂ)))
          (𝓝[>] 0) (𝓝 0) := by
        have hdom : Tendsto (fun t : ℝ => (c / om) * t ^ 2) (𝓝[>] 0) (𝓝 0) := by
          have hc0 : Continuous (fun t : ℝ => (c / om) * t ^ 2) := by fun_prop
          have h := hc0.continuousAt (x := (0 : ℝ)) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
          simpa using h
        refine squeeze_zero_norm' ?_ hdom
        filter_upwards [self_mem_nhdsWithin] with t ht
        have htpos : (0 : ℝ) < t := ht
        rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
          mul_comm I ((om / c * t : ℝ) : ℂ), Complex.norm_exp_ofReal_mul_I,
          Real.norm_of_nonneg (pow_nonneg htpos.le 3),
          Real.norm_of_nonneg (mul_pos hk htpos).le]
        have : t ^ 3 * (1 / (om / c * t)) = c / om * t ^ 2 := by
          field_simp [hc.ne', hom.ne', htpos.ne']
        linarith
      have hterm2 : Tendsto (fun t : ℝ =>
          ((t ^ 3 : ℝ) : ℂ) * (cexp (I * ((om / c * t : ℝ) : ℂ)) / ((om / c * t : ℝ) : ℂ) *
            (1 + 3 * I / ((om / c * t : ℝ) : ℂ) - 3 / ((om / c * t : ℝ) : ℂ) ^ 2)))
          (𝓝[>] 0) (𝓝 (((-3 * (c / om) ^ 3 : ℝ) : ℂ))) := by
        have hrem : Tendsto (fun t : ℝ =>
            ((t ^ 3 : ℝ) : ℂ) * (-1 / (2 * ((om / c * t : ℝ) : ℂ)) +
              (cexp (I * ((om / c * t : ℝ) : ℂ)) * (((om / c * t : ℝ) : ℂ) ^ 2 +
                3 * I * ((om / c * t : ℝ) : ℂ) - 3) - (-3 - ((om / c * t : ℝ) : ℂ) ^ 2 / 2)) /
                ((om / c * t : ℝ) : ℂ) ^ 3))
            (𝓝[>] 0) (𝓝 0) := by
          have hdom : Tendsto (fun t : ℝ => (c / (2 * om)) * t ^ 2 + (om / c) * t ^ 4) (𝓝[>] 0) (𝓝 0) := by
            have hc0 : Continuous (fun t : ℝ => (c / (2 * om)) * t ^ 2 + (om / c) * t ^ 4) := by fun_prop
            have h := hc0.continuousAt (x := (0 : ℝ)) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
            simpa using h
          refine squeeze_zero_norm' ?_ hdom
          filter_upwards [self_mem_nhdsWithin] with t ht
          have htpos : (0 : ℝ) < t := ht
          have hzpos : 0 < om / c * t := mul_pos hk htpos
          rw [mul_add]
          calc ‖((t ^ 3 : ℝ) : ℂ) * (-1 / (2 * ((om / c * t : ℝ) : ℂ))) +
                ((t ^ 3 : ℝ) : ℂ) * ((cexp (I * ((om / c * t : ℝ) : ℂ)) * (((om / c * t : ℝ) : ℂ) ^ 2 +
                  3 * I * ((om / c * t : ℝ) : ℂ) - 3) - (-3 - ((om / c * t : ℝ) : ℂ) ^ 2 / 2)) /
                  ((om / c * t : ℝ) : ℂ) ^ 3)‖
              ≤ ‖((t ^ 3 : ℝ) : ℂ) * (-1 / (2 * ((om / c * t : ℝ) : ℂ)))‖ +
                ‖((t ^ 3 : ℝ) : ℂ) * ((cexp (I * ((om / c * t : ℝ) : ℂ)) * (((om / c * t : ℝ) : ℂ) ^ 2 +
                  3 * I * ((om / c * t : ℝ) : ℂ) - 3) - (-3 - ((om / c * t : ℝ) : ℂ) ^ 2 / 2)) /
                  ((om / c * t : ℝ) : ℂ) ^ 3)‖ := norm_add_le _ _
            _ ≤ c / (2 * om) * t ^ 2 + om / c * t ^ 4 := by
                have hb1 : ‖((t ^ 3 : ℝ) : ℂ) * (-1 / (2 * ((om / c * t : ℝ) : ℂ)))‖ =
                    c / (2 * om) * t ^ 2 := by
                  rw [norm_mul, norm_div, norm_neg, norm_one, norm_mul, Complex.norm_real,
                    Complex.norm_real, Real.norm_of_nonneg (pow_nonneg htpos.le 3),
                    Real.norm_of_nonneg hzpos.le]
                  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
                  rw [h2]
                  field_simp [hc.ne', hom.ne', htpos.ne']
                have hb2 : ‖((t ^ 3 : ℝ) : ℂ) * ((cexp (I * ((om / c * t : ℝ) : ℂ)) *
                    (((om / c * t : ℝ) : ℂ) ^ 2 + 3 * I * ((om / c * t : ℝ) : ℂ) - 3) -
                    (-3 - ((om / c * t : ℝ) : ℂ) ^ 2 / 2)) / ((om / c * t : ℝ) : ℂ) ^ 3)‖ ≤
                    om / c * t ^ 4 := by
                  rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Complex.norm_real,
                    Real.norm_of_nonneg (pow_nonneg htpos.le 3), Real.norm_of_nonneg hzpos.le]
                  have hrem_le := norm_laurent_remainder_le hzpos.le
                  calc t ^ 3 * (‖cexp (I * ((om / c * t : ℝ) : ℂ)) *
                        (((om / c * t : ℝ) : ℂ) ^ 2 + 3 * I * ((om / c * t : ℝ) : ℂ) - 3) -
                        (-3 - ((om / c * t : ℝ) : ℂ) ^ 2 / 2)‖ / (om / c * t) ^ 3)
                      ≤ t ^ 3 * ((om / c * t) ^ 4 / (om / c * t) ^ 3) := by
                        gcongr
                    _ = om / c * t ^ 4 := by field_simp [hc.ne', hom.ne', htpos.ne']
                linarith
        have htot := hrem.const_add (((-3 * (c / om) ^ 3 : ℝ) : ℂ))
        rw [add_zero] at htot
        refine htot.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        have htpos : (0 : ℝ) < t := ht
        have hzpos : 0 < om / c * t := mul_pos hk htpos
        rw [auxF_scalar_decomp _ hzpos.ne']
        have hlead : ((t ^ 3 : ℝ) : ℂ) * (-3 / ((om / c * t : ℝ) : ℂ) ^ 3) =
            ((-3 * (c / om) ^ 3 : ℝ) : ℂ) := by
          push_cast
          field_simp [Complex.ofReal_ne_zero.mpr hc.ne', Complex.ofReal_ne_zero.mpr hom.ne',
            Complex.ofReal_ne_zero.mpr htpos.ne']
        linear_combination -hlead
      have hmat : Tendsto (fun t : ℝ =>
          (((t ^ 3 : ℝ) : ℂ) * (cexp (I * ((om / c * t : ℝ) : ℂ)) / ((om / c * t : ℝ) : ℂ))) •
            (1 : Matrix (Fin 3) (Fin 3) ℂ) +
          (sgn * (((t ^ 3 : ℝ) : ℂ) * (cexp (I * ((om / c * t : ℝ) : ℂ)) / ((om / c * t : ℝ) : ℂ) *
            (1 + 3 * I / ((om / c * t : ℝ) : ℂ) - 3 / ((om / c * t : ℝ) : ℂ) ^ 2)))) •
            (1 - (3 : ℂ) • outerC n))
          (𝓝[>] 0)
          (𝓝 ((0 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) +
            (sgn * ((-3 * (c / om) ^ 3 : ℝ) : ℂ)) • (1 - (3 : ℂ) • outerC n))) :=
        (hterm1.smul_const _).add ((hterm2.const_mul sgn).smul_const _)
      rw [zero_smul, zero_add] at hmat
      refine hmat.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have htpos : (0 : ℝ) < t := ht
      have htn : ‖t • n‖ = t := by rw [norm_smul, Real.norm_of_nonneg htpos.le, hn, mul_one]
      have hkt : ‖(om / c) • (t • n)‖ = om / c * t := by
        rw [norm_smul, Real.norm_of_nonneg hk.le, htn]
      have htn_ne : t • n ≠ 0 := by
        intro h0
        have := congr_arg norm h0
        rw [htn, norm_zero] at this
        linarith
      have houter : ((3 : ℂ) / (‖(om / c) • (t • n)‖ : ℂ) ^ 2) • outerC ((om / c) • (t • n)) =
          (3 : ℂ) • outerC n := by
        rw [outerC_smul_eq hk htn_ne]
        ext a b
        simp only [Matrix.smul_apply, smul_eq_mul, outerC, Matrix.vecMulVec_apply, PiLp.smul_apply, htn]
        push_cast
        field_simp [Complex.ofReal_ne_zero.mpr htpos.ne']
      unfold auxF
      rw [houter, htn, hkt]
      ext a b
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
      ring
    constructor
    · have h := haux_lim cp hcp (-1)
      have hcoeff : (-1 : ℂ) * ((-3 * (cp / om) ^ 3 : ℝ) : ℂ) = ((3 * (cp / om) ^ 3 : ℝ) : ℂ) := by
        push_cast; ring
      rw [hcoeff] at h
      refine h.congr fun t => ?_
      ext a b
      simp only [compressivePart, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
        Matrix.one_apply, smul_eq_mul]
      ring
    · have h := haux_lim cs hcs (1 / 2)
      have hcoeff : (1 / 2 : ℂ) * ((-3 * (cs / om) ^ 3 : ℝ) : ℂ) =
          ((-(3 / 2) * (cs / om) ^ 3 : ℝ) : ℂ) := by
        push_cast; ring
      rw [hcoeff] at h
      refine h.congr fun t => ?_
      ext a b
      simp only [shearPart, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
  · -- Part 2: ‖x‖ • (greenTensor - nearFieldTensor) → 0 as x → 0, x ≠ 0
    refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => ?_
    have hdom2 : Tendsto (fun x : Space =>
        (om / (12 * Real.pi * rho0 * cp ^ 3)) *
          (‖x‖ + 4 * (om / cp) * ‖x‖ ^ 2 +
            2 * (cp / cs) ^ 3 * (‖x‖ + 2 * (om / cs) * ‖x‖ ^ 2)))
        (𝓝[≠] 0) (𝓝 0) := by
      have hc0 : Continuous (fun x : Space =>
          (om / (12 * Real.pi * rho0 * cp ^ 3)) *
            (‖x‖ + 4 * (om / cp) * ‖x‖ ^ 2 +
              2 * (cp / cs) ^ 3 * (‖x‖ + 2 * (om / cs) * ‖x‖ ^ 2))) := by
        fun_prop
      have h := hc0.continuousAt (x := (0 : Space)) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      simpa using h
    refine squeeze_zero_norm' ?_ hdom2
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hrpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    set r : ℝ := ‖x‖
    set zp : ℝ := om / cp * r
    set zs : ℝ := om / cs * r
    have hzp : 0 < zp := mul_pos hkp hrpos
    have hzs : 0 < zs := mul_pos hks hrpos
    set P : Matrix (Fin 3) (Fin 3) ℂ := 1 - ((3 : ℂ) / (r : ℂ) ^ 2) • outerC x
    set Rp : ℂ := cexp (I * (zp : ℂ)) * ((zp : ℂ) ^ 2 + 3 * I * (zp : ℂ) - 3) - (-3 - (zp : ℂ) ^ 2 / 2)
    set Rs : ℂ := cexp (I * (zs : ℂ)) * ((zs : ℂ) ^ 2 + 3 * I * (zs : ℂ) - 3) - (-3 - (zs : ℂ) ^ 2 / 2)
    have hid : (((r : ℝ) : ℂ) • (greenTensor rho0 cp cs om x 0 - nearFieldTensor rho0 cp cs x 0)) a b =
        ((om / (12 * Real.pi * rho0 * cp ^ 3) : ℝ) : ℂ) *
          (((r : ℂ) * ((cexp (I * (zp : ℂ)) - 1) / (zp : ℂ)) * (1 : Matrix (Fin 3) (Fin 3) ℂ) a b -
            (r : ℂ) * (Rp / (zp : ℂ) ^ 3) * P a b) +
           ((2 * (cp / cs) ^ 3 : ℝ) : ℂ) *
            ((r : ℂ) * ((cexp (I * (zs : ℂ)) - 1) / (zs : ℂ)) * (1 : Matrix (Fin 3) (Fin 3) ℂ) a b +
             (1 / 2 : ℂ) * ((r : ℂ) * (Rs / (zs : ℂ) ^ 3) * P a b))) := by
      have hzp_eq : ‖(om / cp) • x‖ = zp := by rw [norm_smul, Real.norm_of_nonneg hkp.le]
      have hzs_eq : ‖(om / cs) • x‖ = zs := by rw [norm_smul, Real.norm_of_nonneg hks.le]
      have hP1 : (1 - ((3 : ℂ) / (‖(om / cp) • x‖ : ℂ) ^ 2) • outerC ((om / cp) • x)) = P := by
        rw [outerC_smul_eq hkp hx]
      have hP2 : (1 - ((3 : ℂ) / (‖(om / cs) • x‖ : ℂ) ^ 2) • outerC ((om / cs) • x)) = P := by
        rw [outerC_smul_eq hks hx]
      have hcomp_ab : compressivePart cp om x a b =
          (1 / (zp : ℂ) + (cexp (I * (zp : ℂ)) - 1) / (zp : ℂ)) * (1 : Matrix (Fin 3) (Fin 3) ℂ) a b -
          (-3 / (zp : ℂ) ^ 3 - 1 / (2 * (zp : ℂ)) + Rp / (zp : ℂ) ^ 3) * P a b := by
        unfold compressivePart auxF
        rw [hP1, hzp_eq]
        change (cexp (I * (zp : ℂ)) / (zp : ℂ)) *
            ((1 : Matrix (Fin 3) (Fin 3) ℂ) a b -
              (1 + 3 * I / (zp : ℂ) - 3 / (zp : ℂ) ^ 2) * P a b) = _
        rw [mul_sub, ← mul_assoc, auxF_scalar_decomp zp hzp.ne']
        have h1 : cexp (I * (zp : ℂ)) / (zp : ℂ) = 1 / (zp : ℂ) + (cexp (I * (zp : ℂ)) - 1) / (zp : ℂ) := by
          field_simp [Complex.ofReal_ne_zero.mpr hzp.ne']
          ring
        rw [h1]
      have hshear_ab : shearPart cs om x a b =
          (1 / (zs : ℂ) + (cexp (I * (zs : ℂ)) - 1) / (zs : ℂ)) * (1 : Matrix (Fin 3) (Fin 3) ℂ) a b +
          (1 / 2 : ℂ) * ((-3 / (zs : ℂ) ^ 3 - 1 / (2 * (zs : ℂ)) + Rs / (zs : ℂ) ^ 3) * P a b) := by
        unfold shearPart auxF
        rw [hP2, hzs_eq]
        change (cexp (I * (zs : ℂ)) / (zs : ℂ)) *
            ((1 : Matrix (Fin 3) (Fin 3) ℂ) a b +
              (1 / 2 : ℂ) * ((1 + 3 * I / (zs : ℂ) - 3 / (zs : ℂ) ^ 2) * P a b)) = _
        have h1 : cexp (I * (zs : ℂ)) / (zs : ℂ) = 1 / (zs : ℂ) + (cexp (I * (zs : ℂ)) - 1) / (zs : ℂ) := by
          field_simp [Complex.ofReal_ne_zero.mpr hzs.ne']
          ring
        have h2 := auxF_scalar_decomp zs hzs.ne'
        rw [mul_add, h1]
        congr 1
        have : (1 / (zs : ℂ) + (cexp (I * (zs : ℂ)) - 1) / (zs : ℂ)) *
            ((1 / 2 : ℂ) * ((1 + 3 * I / (zs : ℂ) - 3 / (zs : ℂ) ^ 2) * P a b)) =
            (1 / 2 : ℂ) * (((cexp (I * (zs : ℂ)) / (zs : ℂ)) *
              (1 + 3 * I / (zs : ℂ) - 3 / (zs : ℂ) ^ 2)) * P a b) := by
          rw [← h1]; ring
        rw [this, h2]
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul,
        greenTensor, nearFieldTensor, sub_zero]
      rw [hcomp_ab, hshear_ab]
      have hP_def : P a b = (1 : Matrix (Fin 3) (Fin 3) ℂ) a b -
          (3 : ℂ) / (r : ℂ) ^ 2 * outerC x a b := by
        simp [P]
      have hleading :
          (r : ℂ) * (((om / (12 * Real.pi * rho0 * cp ^ 3) : ℝ) : ℂ) *
            ((1 / (zp : ℂ) * (1 : Matrix (Fin 3) (Fin 3) ℂ) a b -
              (-3 / (zp : ℂ) ^ 3 - 1 / (2 * (zp : ℂ))) * P a b) +
             ((2 * (cp / cs) ^ 3 : ℝ) : ℂ) *
              (1 / (zs : ℂ) * (1 : Matrix (Fin 3) (Fin 3) ℂ) a b +
               (1 / 2 : ℂ) * ((-3 / (zs : ℂ) ^ 3 - 1 / (2 * (zs : ℂ))) * P a b))) -
            ((1 / (8 * Real.pi * rho0 * cs ^ 2 * r) : ℝ) : ℂ) *
              (((1 + (cs / cp) ^ 2 : ℝ) : ℂ) * (1 : Matrix (Fin 3) (Fin 3) ℂ) a b +
                (((1 - (cs / cp) ^ 2) / r ^ 2 : ℝ) : ℂ) * outerC x a b)) = 0 := by
        rw [hP_def]
        have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        have hrhoC : (rho0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrho0.ne'
        have hcpC : (cp : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcp.ne'
        have hcsC : (cs : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcs.ne'
        have homC : (om : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hom.ne'
        have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrpos.ne'
        simp only [zp, zs]
        push_cast
        field_simp [hpiC, hrhoC, hcpC, hcsC, homC, hrC]
        ring
      linear_combination hleading
    rw [hid, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ om / (12 * Real.pi * rho0 * cp ^ 3))]
    gcongr
    have hP_le : ‖P a b‖ ≤ 4 := norm_P_le x hx a b
    have h1_le : ‖(1 : Matrix (Fin 3) (Fin 3) ℂ) a b‖ ≤ 1 := by
      simp only [Matrix.one_apply]; split_ifs <;> simp
    have hbp1 : ‖(r : ℂ) * ((cexp (I * (zp : ℂ)) - 1) / (zp : ℂ)) * (1 : Matrix (Fin 3) (Fin 3) ℂ) a b‖ ≤ r := by
      rw [norm_mul, norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hrpos.le, Real.norm_of_nonneg hzp.le]
      have he := norm_cexp_I_sub_one_le hzp.le
      calc r * (‖cexp (I * (zp : ℂ)) - 1‖ / zp) * ‖(1 : Matrix (Fin 3) (Fin 3) ℂ) a b‖
          ≤ r * (zp / zp) * 1 := by gcongr
        _ = r := by field_simp [hzp.ne']
    have hbp2 : ‖(r : ℂ) * (Rp / (zp : ℂ) ^ 3) * P a b‖ ≤ 4 * (om / cp) * r ^ 2 := by
      rw [norm_mul, norm_mul, norm_div, norm_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hrpos.le, Real.norm_of_nonneg hzp.le]
      have hRp := norm_laurent_remainder_le hzp.le
      calc r * (‖Rp‖ / zp ^ 3) * ‖P a b‖
          ≤ r * (zp ^ 4 / zp ^ 3) * 4 := by gcongr
        _ = 4 * (om / cp) * r ^ 2 := by
            simp only [zp]
            field_simp [hcp.ne', hom.ne', hrpos.ne']
    have hbs1 : ‖(r : ℂ) * ((cexp (I * (zs : ℂ)) - 1) / (zs : ℂ)) * (1 : Matrix (Fin 3) (Fin 3) ℂ) a b‖ ≤ r := by
      rw [norm_mul, norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hrpos.le, Real.norm_of_nonneg hzs.le]
      have he := norm_cexp_I_sub_one_le hzs.le
      calc r * (‖cexp (I * (zs : ℂ)) - 1‖ / zs) * ‖(1 : Matrix (Fin 3) (Fin 3) ℂ) a b‖
          ≤ r * (zs / zs) * 1 := by gcongr
        _ = r := by field_simp [hzs.ne']
    have hbs2 : ‖(1 / 2 : ℂ) * ((r : ℂ) * (Rs / (zs : ℂ) ^ 3) * P a b)‖ ≤ 2 * (om / cs) * r ^ 2 := by
      have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      rw [norm_mul, hhalf, norm_mul, norm_mul, norm_div, norm_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hrpos.le, Real.norm_of_nonneg hzs.le]
      have hRs := norm_laurent_remainder_le hzs.le
      calc 1 / 2 * (r * (‖Rs‖ / zs ^ 3) * ‖P a b‖)
          ≤ 1 / 2 * (r * (zs ^ 4 / zs ^ 3) * 4) := by gcongr
        _ = 2 * (om / cs) * r ^ 2 := by
            simp only [zs]
            field_simp [hcs.ne', hom.ne', hrpos.ne']
            norm_num
    have hcoeff_s : ‖((2 * (cp / cs) ^ 3 : ℝ) : ℂ)‖ = 2 * (cp / cs) ^ 3 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc ‖((r : ℂ) * ((cexp (I * (zp : ℂ)) - 1) / (zp : ℂ)) * (1 : Matrix (Fin 3) (Fin 3) ℂ) a b -
            (r : ℂ) * (Rp / (zp : ℂ) ^ 3) * P a b) +
          ((2 * (cp / cs) ^ 3 : ℝ) : ℂ) *
            ((r : ℂ) * ((cexp (I * (zs : ℂ)) - 1) / (zs : ℂ)) * (1 : Matrix (Fin 3) (Fin 3) ℂ) a b +
              (1 / 2 : ℂ) * ((r : ℂ) * (Rs / (zs : ℂ) ^ 3) * P a b))‖
        ≤ ‖(r : ℂ) * ((cexp (I * (zp : ℂ)) - 1) / (zp : ℂ)) * (1 : Matrix (Fin 3) (Fin 3) ℂ) a b -
            (r : ℂ) * (Rp / (zp : ℂ) ^ 3) * P a b‖ +
          ‖((2 * (cp / cs) ^ 3 : ℝ) : ℂ) *
            ((r : ℂ) * ((cexp (I * (zs : ℂ)) - 1) / (zs : ℂ)) * (1 : Matrix (Fin 3) (Fin 3) ℂ) a b +
              (1 / 2 : ℂ) * ((r : ℂ) * (Rs / (zs : ℂ) ^ 3) * P a b))‖ := norm_add_le _ _
      _ ≤ (‖(r : ℂ) * ((cexp (I * (zp : ℂ)) - 1) / (zp : ℂ)) * (1 : Matrix (Fin 3) (Fin 3) ℂ) a b‖ +
            ‖(r : ℂ) * (Rp / (zp : ℂ) ^ 3) * P a b‖) +
          2 * (cp / cs) ^ 3 *
            (‖(r : ℂ) * ((cexp (I * (zs : ℂ)) - 1) / (zs : ℂ)) * (1 : Matrix (Fin 3) (Fin 3) ℂ) a b‖ +
              ‖(1 / 2 : ℂ) * ((r : ℂ) * (Rs / (zs : ℂ) ^ 3) * P a b)‖) := by
          rw [norm_mul, hcoeff_s]
          gcongr
          · exact norm_sub_le _ _
          · exact norm_add_le _ _
      _ ≤ (r + 4 * (om / cp) * r ^ 2) + 2 * (cp / cs) ^ 3 * (r + 2 * (om / cs) * r ^ 2) := by
          gcongr
      _ = r + 4 * (om / cp) * r ^ 2 + 2 * (cp / cs) ^ 3 * (r + 2 * (om / cs) * r ^ 2) := by ring
  · -- Part 3: Local integrability of nearFieldTensor in ℝ³
    intro a b
    set C : ℝ := (1 / (8 * Real.pi * rho0 * cs ^ 2)) * (|1 + (cs / cp) ^ 2| + |1 - (cs / cp) ^ 2|)
    have hCnonneg : 0 ≤ C := by positivity
    have hinv_loc : LocallyIntegrable (fun x : Space => C * ‖x‖⁻¹) volume := by
      intro x
      refine ⟨Metric.closedBall 0 (‖x‖ + 1), Metric.closedBall_mem_nhds_of_mem (by
        rw [Metric.mem_ball, dist_zero_right]; linarith), ?_⟩
      exact (integrableOn_inv_norm_closedBall (‖x‖ + 1) (by positivity)).const_mul C
    refine hinv_loc.mono ?_ ?_
    · have hcont : ContinuousOn (fun x : Space => nearFieldTensor rho0 cp cs x 0 a b) ({0}ᶜ) := by
        have h1 : ContinuousOn (fun x : Space => ‖x‖) ({0}ᶜ) := continuous_norm.continuousOn
        have hnz : ∀ x ∈ ({0}ᶜ : Set Space), ‖x‖ ≠ 0 := fun x hx => norm_ne_zero_iff.mpr hx
        unfold nearFieldTensor outerC
        simp only [sub_zero, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
          Matrix.vecMulVec_apply, smul_eq_mul]
        refine ContinuousOn.mul ?_ (ContinuousOn.add continuousOn_const (ContinuousOn.mul ?_ ?_))
        · refine Complex.continuous_ofReal.comp_continuousOn ?_
          exact continuousOn_const.div (continuousOn_const.mul h1) (fun x hx => by
            have := hnz x hx; positivity)
        · refine Complex.continuous_ofReal.comp_continuousOn ?_
          exact continuousOn_const.div (h1.pow 2) (fun x hx => pow_ne_zero 2 (hnz x hx))
        · exact (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) a)).continuousOn.mul
            (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) b)).continuousOn
      have hmeas : MeasurableSet ({0}ᶜ : Set Space) := (isClosed_singleton.isOpen_compl).measurableSet
      have hae : AEStronglyMeasurable (fun x : Space => nearFieldTensor rho0 cp cs x 0 a b)
          (volume.restrict ({0}ᶜ : Set Space)) := hcont.aestronglyMeasurable hmeas
      have hrest : volume.restrict ({0}ᶜ : Set Space) = volume :=
        Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (by
          have : {x : Space | x ∉ ({0}ᶜ : Set Space)} = {0} := by ext x; simp
          rw [this]; exact measure_singleton (0 : Space)))
      rwa [hrest] at hae
    · filter_upwards [ae_iff.mpr (show volume {x : Space | ¬ x ≠ 0} = 0 by
        have : {x : Space | ¬ x ≠ 0} = {0} := by ext x; simp
        rw [this]
        exact measure_singleton (0 : Space))] with x hx
      have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hxa : |x a| ≤ ‖x‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x a
      have hxb : |x b| ≤ ‖x‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x b
      have h1 : ‖(1 : Matrix (Fin 3) (Fin 3) ℂ) a b‖ ≤ 1 := by
        simp only [Matrix.one_apply]; split_ifs <;> simp
      have houter : ‖outerC x a b‖ ≤ ‖x‖ ^ 2 := by
        simp only [outerC, Matrix.vecMulVec_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        nlinarith [abs_nonneg (x a), abs_nonneg (x b)]
      simp only [nearFieldTensor, sub_zero, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      rw [Real.norm_of_nonneg (by positivity : 0 ≤ C * ‖x‖⁻¹)]
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (8 * Real.pi * rho0 * cs ^ 2 * ‖x‖))]
      calc 1 / (8 * Real.pi * rho0 * cs ^ 2 * ‖x‖) *
            ‖((1 + (cs / cp) ^ 2 : ℝ) : ℂ) * (1 : Matrix (Fin 3) (Fin 3) ℂ) a b +
              (((1 - (cs / cp) ^ 2) / ‖x‖ ^ 2 : ℝ) : ℂ) * outerC x a b‖
          ≤ 1 / (8 * Real.pi * rho0 * cs ^ 2 * ‖x‖) *
            (‖((1 + (cs / cp) ^ 2 : ℝ) : ℂ) * (1 : Matrix (Fin 3) (Fin 3) ℂ) a b‖ +
              ‖(((1 - (cs / cp) ^ 2) / ‖x‖ ^ 2 : ℝ) : ℂ) * outerC x a b‖) := by
              gcongr; exact norm_add_le _ _
        _ ≤ 1 / (8 * Real.pi * rho0 * cs ^ 2 * ‖x‖) *
            (|1 + (cs / cp) ^ 2| * 1 + |1 - (cs / cp) ^ 2| / ‖x‖ ^ 2 * ‖x‖ ^ 2) := by
              gcongr
              · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
                gcongr
              · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
                  abs_of_pos (pow_pos hxnorm 2)]
                gcongr
        _ = C * ‖x‖⁻¹ := by
              dsimp [C]
              field_simp [hxnorm.ne', hrho0.ne', hcs.ne', Real.pi_ne_zero]
