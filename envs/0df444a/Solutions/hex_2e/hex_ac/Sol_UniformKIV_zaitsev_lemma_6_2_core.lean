-- Prove2me | solution 1 for UniformKIV.zaitsev_lemma_6_2_core
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T09:50:07.348136+00:00
-- url     : https://prove2.me/submissions/e0c1c4ff-e52f-4691-98dd-1e6722d86579

import Mathlib

open MeasureTheory ProbabilityTheory Real Set Pointwise

namespace Z62C

/-- Gaussian density with mean 0 and standard deviation σ. -/
noncomputable def gd (σ t : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-t ^ 2 / (2 * σ ^ 2))

/-- closed `r`-neighbourhood. -/
def nb (r : ℝ) (S : Set ℝ) : Set ℝ := {t | ∃ s ∈ S, |t - s| ≤ r}

lemma gd_nonneg {σ : ℝ} (hσ : 0 < σ) (t : ℝ) : 0 ≤ gd σ t := by
  unfold gd; positivity

@[fun_prop] lemma measurable_gd (σ : ℝ) : Measurable (gd σ) := by
  unfold gd; fun_prop

lemma W_eq {σ : ℝ} (hσ : 0 < σ) :
    gaussianReal 0 (σ ^ 2).toNNReal =
      volume.withDensity (fun t => ENNReal.ofReal (gd σ t)) := by
  have hv : (σ ^ 2).toNNReal ≠ 0 := by
    simp only [ne_eq, Real.toNNReal_eq_zero, not_le]; positivity
  rw [gaussianReal_of_var_ne_zero _ hv]
  congr 1
  funext t
  simp only [gaussianPDF, gaussianPDFReal, gd]
  congr 2
  · rw [Real.coe_toNNReal _ (by positivity)]
    rw [show 2 * π * σ ^ 2 = (2 * π) * σ ^ 2 by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq hσ.le]
  · rw [Real.coe_toNNReal _ (by positivity)]; ring_nf

lemma isCompact_nb {S : Set ℝ} (hS : IsCompact S) {r : ℝ} (hr : 0 ≤ r) :
    IsCompact (nb r S) := by
  have : nb r S = S + Icc (-r) r := by
    ext t; constructor
    · rintro ⟨s, hs, h⟩
      exact ⟨s, hs, t - s, ⟨by linarith [neg_abs_le (t - s)], by linarith [le_abs_self (t - s)]⟩,
        by ring⟩
    · rintro ⟨s, hs, d, ⟨h1, h2⟩, rfl⟩
      exact ⟨s, hs, by rw [show s + d - s = d by ring]; exact abs_le.2 ⟨h1, h2⟩⟩
  rw [this]; exact hS.add isCompact_Icc

lemma nb_nb {S : Set ℝ} {r1 r2 : ℝ} : nb r1 (nb r2 S) ⊆ nb (r1 + r2) S := by
  rintro t ⟨s, ⟨s', hs', h2⟩, h1⟩
  refine ⟨s', hs', ?_⟩
  calc |t - s'| = |(t - s) + (s - s')| := by ring_nf
    _ ≤ |t - s| + |s - s'| := abs_add_le _ _
    _ ≤ r1 + r2 := add_le_add h1 h2

lemma nb_mono {S : Set ℝ} {r1 r2 : ℝ} (h : r1 ≤ r2) : nb r1 S ⊆ nb r2 S := by
  rintro t ⟨s, hs, h1⟩; exact ⟨s, hs, h1.trans h⟩

lemma self_sub_nb {S : Set ℝ} {r : ℝ} (hr : 0 ≤ r) : S ⊆ nb r S := by
  intro t ht; exact ⟨t, ht, by simpa using hr⟩

/-- Gaussian upper tail via Chernoff. -/
lemma gauss_tail {σ : ℝ} (hσ : 0 < σ) {a : ℝ} (ha : 0 ≤ a) :
    (gaussianReal 0 (σ ^ 2).toNNReal).real {t | a ≤ t} ≤ Real.exp (-a ^ 2 / (2 * σ ^ 2)) := by
  have h := measure_ge_le_exp_mul_mgf (μ := gaussianReal 0 (σ ^ 2).toNNReal) (X := id) a
    (t := a / σ ^ 2) (by positivity) (integrable_exp_mul_gaussianReal _)
  rw [mgf_id_gaussianReal] at h
  simp only [id] at h
  refine h.trans (le_of_eq ?_)
  rw [← Real.exp_add, Real.coe_toNNReal _ (by positivity)]
  congr 1
  field_simp
  ring

lemma gauss_tail_neg {σ : ℝ} (hσ : 0 < σ) {a : ℝ} (ha : 0 ≤ a) :
    (gaussianReal 0 (σ ^ 2).toNNReal).real {t | t ≤ -a} ≤ Real.exp (-a ^ 2 / (2 * σ ^ 2)) := by
  have hm : (gaussianReal 0 (σ ^ 2).toNNReal).map (fun x => -x) = gaussianReal 0 (σ ^ 2).toNNReal := by
    rw [gaussianReal_map_neg]; simp
  have h1 : {t : ℝ | t ≤ -a} = (fun x : ℝ => -x) ⁻¹' {t | a ≤ t} := by
    ext t; simp only [mem_ofPred_eq, mem_preimage]; constructor <;> intro h <;> linarith
  rw [h1, ← map_measureReal_apply (s := {t | a ≤ t}) (by fun_prop) measurableSet_Ici, hm]
  exact gauss_tail hσ ha

end Z62C

namespace Z62C

lemma exp_le_one_add_two {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : Real.exp x ≤ 1 + 2 * x := by
  have h := Real.add_one_le_exp (-x)
  have hpos : 0 < 1 - x := by linarith
  have he : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have : Real.exp x * (1 - x) ≤ 1 := by
    calc Real.exp x * (1 - x) ≤ Real.exp x * Real.exp (-x) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ = 1 := he
  have h2 : 1 ≤ (1 + 2 * x) * (1 - x) := by nlinarith
  have h3 : Real.exp x * (1 - x) ≤ (1 + 2 * x) * (1 - x) := this.trans h2
  exact le_of_mul_le_mul_right h3 hpos

lemma gd_neg (σ t : ℝ) : gd σ (-t) = gd σ t := by unfold gd; rw [neg_sq]

lemma gd_le {σ : ℝ} (hσ : 0 < σ) (t : ℝ) : gd σ t ≤ (Real.sqrt (2 * Real.pi) * σ)⁻¹ := by
  unfold gd
  have : Real.exp (-t ^ 2 / (2 * σ ^ 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; apply div_nonpos_of_nonpos_of_nonneg <;> nlinarith [sq_nonneg t]
  have hc : 0 < (Real.sqrt (2 * Real.pi) * σ)⁻¹ := by positivity
  calc _ ≤ (Real.sqrt (2 * Real.pi) * σ)⁻¹ * 1 := mul_le_mul_of_nonneg_left this hc.le
    _ = _ := mul_one _

lemma gd_ge {σ : ℝ} (hσ : 0 < σ) {t : ℝ} (ht : |t| ≤ 2 * σ) :
    Real.exp (-2) * (Real.sqrt (2 * Real.pi) * σ)⁻¹ ≤ gd σ t := by
  unfold gd
  have hsq : t ^ 2 ≤ (2 * σ) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht 2
  have : -2 ≤ -t ^ 2 / (2 * σ ^ 2) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 this) (by positivity)

variable {σ θ κ : ℝ}

/-- (6.15)-type centre bound. -/
lemma P1 (hσ : 0 < σ) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 8) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 10)
    {t y : ℝ} (ht : |t| ≤ 2 * σ)
    (hy : y ≤ (Real.sqrt (2 * Real.pi) * σ)⁻¹ *
      Real.exp (-t ^ 2 / (2 * σ ^ 2) + (θ + κ * (1 + t ^ 2 / σ ^ 2)))) :
    y ≤ Real.exp θ * gd σ t + 20 * κ * (Real.sqrt (2 * Real.pi) * σ)⁻¹ := by
  set c := (Real.sqrt (2 * Real.pi) * σ)⁻¹ with hc
  have hc0 : 0 < c := by positivity
  have hsq : t ^ 2 ≤ (2 * σ) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht 2
  have hr : t ^ 2 / σ ^ 2 ≤ 4 := by rw [div_le_iff₀ (by positivity)]; nlinarith
  have hE : Real.exp (-t ^ 2 / (2 * σ ^ 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; apply div_nonpos_of_nonpos_of_nonneg <;> nlinarith [sq_nonneg t]
  have h5 : Real.exp (5 * κ) ≤ 1 + 2 * (5 * κ) := exp_le_one_add_two (by linarith) (by linarith)
  have hθ2 : Real.exp θ ≤ 2 := (exp_le_one_add_two hθ0 (by linarith)).trans (by linarith)
  have hk : κ * (1 + t ^ 2 / σ ^ 2) ≤ 5 * κ := by nlinarith
  have hexp : Real.exp (-t ^ 2 / (2 * σ ^ 2) + (θ + κ * (1 + t ^ 2 / σ ^ 2))) ≤
      Real.exp θ * Real.exp (-t ^ 2 / (2 * σ ^ 2)) * (1 + 10 * κ) := by
    calc _ ≤ Real.exp (-t ^ 2 / (2 * σ ^ 2) + θ + 5 * κ) := Real.exp_le_exp.2 (by linarith)
      _ = Real.exp θ * Real.exp (-t ^ 2 / (2 * σ ^ 2)) * Real.exp (5 * κ) := by
          rw [Real.exp_add, Real.exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hprod : Real.exp θ * Real.exp (-t ^ 2 / (2 * σ ^ 2)) ≤ 2 := by
    calc _ ≤ 2 * 1 := mul_le_mul hθ2 hE (Real.exp_pos _).le (by norm_num)
      _ = 2 := by norm_num
  have hgd : gd σ t = c * Real.exp (-t ^ 2 / (2 * σ ^ 2)) := rfl
  rw [hgd]
  calc y ≤ c * (Real.exp θ * Real.exp (-t ^ 2 / (2 * σ ^ 2)) * (1 + 10 * κ)) :=
        hy.trans (mul_le_mul_of_nonneg_left hexp hc0.le)
    _ = Real.exp θ * (c * Real.exp (-t ^ 2 / (2 * σ ^ 2))) +
          10 * κ * c * (Real.exp θ * Real.exp (-t ^ 2 / (2 * σ ^ 2))) := by ring
    _ ≤ Real.exp θ * (c * Real.exp (-t ^ 2 / (2 * σ ^ 2))) + 10 * κ * c * 2 := by
        gcongr
    _ = _ := by ring

/-- (6.14)-type bound outside the centre. -/
lemma P2 (hσ : 0 < σ) (hθ : θ ≤ 1 / 8) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 10)
    {t y : ℝ} (ht : 2 * σ ≤ |t|)
    (hy : y ≤ (Real.sqrt (2 * Real.pi) * σ)⁻¹ *
      Real.exp (-t ^ 2 / (2 * σ ^ 2) + (θ + κ * (1 + t ^ 2 / σ ^ 2)))) :
    y ≤ (Real.sqrt (2 * Real.pi) * σ)⁻¹ := by
  have hsq : (2 * σ) ^ 2 ≤ t ^ 2 := by
    rw [← sq_abs t]; exact pow_le_pow_left₀ (by positivity) ht 2
  have hr : 4 ≤ t ^ 2 / σ ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
  have he : -t ^ 2 / (2 * σ ^ 2) = -(t ^ 2 / σ ^ 2) / 2 := by field_simp
  have : -t ^ 2 / (2 * σ ^ 2) + (θ + κ * (1 + t ^ 2 / σ ^ 2)) ≤ 0 := by
    rw [he]; nlinarith
  refine hy.trans ?_
  calc _ ≤ (Real.sqrt (2 * Real.pi) * σ)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.2 this) (by positivity)
    _ = _ := mul_one _

/-- the key exponent comparison behind (6.12). -/
lemma key_shift (hσ : 0 < σ) (hκ0 : 0 ≤ κ) {sL ε1 t : ℝ} (hε1 : 10 * κ * σ * sL ≤ ε1)
    (h2 : 2 * σ ≤ t) (h4 : t ≤ 4 * σ * sL) (he : ε1 ≤ t) (hε0 : 0 ≤ ε1) :
    -t ^ 2 / (2 * σ ^ 2) + κ * (1 + t ^ 2 / σ ^ 2) ≤ -(t - ε1) ^ 2 / (2 * σ ^ 2) := by
  have hkt : κ * t ≤ 4 * κ * σ * sL := by nlinarith
  have hkey : 2 * κ * (σ ^ 2 + t ^ 2) ≤ ε1 * (2 * t - ε1) := by
    have h1 : σ ^ 2 ≤ t ^ 2 / 4 := by nlinarith
    have h3 : ε1 * t ≤ ε1 * (2 * t - ε1) := by nlinarith [mul_nonneg hε0 (sub_nonneg.2 he)]
    nlinarith
  have hd : -(t - ε1) ^ 2 / (2 * σ ^ 2) - (-t ^ 2 / (2 * σ ^ 2) + κ * (1 + t ^ 2 / σ ^ 2)) =
      (ε1 * (2 * t - ε1) - 2 * κ * (σ ^ 2 + t ^ 2)) / (2 * σ ^ 2) := by
    field_simp; ring
  have : 0 ≤ (ε1 * (2 * t - ε1) - 2 * κ * (σ ^ 2 + t ^ 2)) / (2 * σ ^ 2) :=
    div_nonneg (by linarith) (by positivity)
  linarith

/-- (6.12) first inequality. -/
lemma P3 (hσ : 0 < σ) (hκ0 : 0 ≤ κ) {sL ε1 t y : ℝ} (hε1 : 10 * κ * σ * sL ≤ ε1)
    (h2 : 2 * σ ≤ t) (h4 : t ≤ 4 * σ * sL) (he : ε1 ≤ t) (hε0 : 0 ≤ ε1)
    (hy : y ≤ (Real.sqrt (2 * Real.pi) * σ)⁻¹ *
      Real.exp (-t ^ 2 / (2 * σ ^ 2) + (θ + κ * (1 + t ^ 2 / σ ^ 2)))) :
    y ≤ Real.exp θ * gd σ (t - ε1) := by
  have hk := key_shift hσ hκ0 hε1 h2 h4 he hε0
  refine hy.trans ?_
  unfold gd
  rw [mul_left_comm, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)

/-- (6.12) second inequality. -/
lemma P4 (hσ : 0 < σ) (hκ0 : 0 ≤ κ) {sL ε1 t y : ℝ} (hε1 : 10 * κ * σ * sL ≤ ε1)
    (h2 : 2 * σ ≤ t) (h4 : t ≤ 4 * σ * sL) (he : ε1 ≤ t) (hε0 : 0 ≤ ε1)
    (hy : (Real.sqrt (2 * Real.pi) * σ)⁻¹ *
      Real.exp (-(t - ε1) ^ 2 / (2 * σ ^ 2) - (θ + κ * (1 + (t - ε1) ^ 2 / σ ^ 2))) ≤ y) :
    gd σ t ≤ Real.exp θ * y := by
  have hk := key_shift hσ hκ0 hε1 h2 h4 he hε0
  have hsq : (t - ε1) ^ 2 ≤ t ^ 2 := by nlinarith
  have hq : κ * (1 + (t - ε1) ^ 2 / σ ^ 2) ≤ κ * (1 + t ^ 2 / σ ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ hκ0
    gcongr
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hy (Real.exp_pos _).le)
  unfold gd
  rw [mul_left_comm, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)

end Z62C

namespace Z62C

structure Hyp (σ sL θ κ ε1 : ℝ) (v : ℝ → ℝ) : Prop where
  hσ : 0 < σ
  hsL : 1 ≤ sL
  hθ0 : 0 ≤ θ
  hθ : θ ≤ 1 / 8
  hκ0 : 0 ≤ κ
  hκ : κ ≤ 1 / 10
  hε0 : 0 < ε1
  hε1 : 10 * κ * σ * sL ≤ ε1
  hvm : Measurable v
  hv0 : ∀ t, 0 ≤ v t
  hv1 : ∫⁻ t, ENNReal.ofReal (v t) = 1
  hup : ∀ t, |t| ≤ 4 * σ * sL → v t ≤ (Real.sqrt (2 * Real.pi) * σ)⁻¹ *
      Real.exp (-t ^ 2 / (2 * σ ^ 2) + (θ + κ * (1 + t ^ 2 / σ ^ 2)))
  hlo : ∀ t, |t| ≤ 4 * σ * sL → (Real.sqrt (2 * Real.pi) * σ)⁻¹ *
      Real.exp (-t ^ 2 / (2 * σ ^ 2) - (θ + κ * (1 + t ^ 2 / σ ^ 2))) ≤ v t

lemma shiftL (G : ℝ → ENNReal) (hG : Measurable G) (S : Set ℝ) (hS : MeasurableSet S) (a : ℝ) :
    ∫⁻ x in S, G (x + a) = ∫⁻ y in {y | y - a ∈ S}, G y := by
  have hS' : MeasurableSet {y : ℝ | y - a ∈ S} := (measurable_sub_const a) hS
  rw [← (measurePreserving_add_right (volume : Measure ℝ) a).setLIntegral_comp_preimage hS' hG]
  congr 2
  ext x; simp

variable {σ sL θ κ ε1 : ℝ} {v : ℝ → ℝ}

lemma W_apply {σ : ℝ} (hσ : 0 < σ) {S : Set ℝ} (hS : MeasurableSet S) :
    gaussianReal 0 (σ ^ 2).toNNReal S = ∫⁻ t in S, ENNReal.ofReal (gd σ t) := by
  rw [W_eq hσ, withDensity_apply _ hS]

lemma L_N (H : Hyp σ sL θ κ ε1 v) {N : Set ℝ} (hN : MeasurableSet N)
    (hNs : N ⊆ Icc (-(2 * σ)) (2 * σ)) :
    ∫⁻ t in N, ENNReal.ofReal (v t) ≤
      ENNReal.ofReal (Real.exp θ) * gaussianReal 0 (σ ^ 2).toNNReal N +
        ENNReal.ofReal (80 * κ * σ * (Real.sqrt (2 * Real.pi) * σ)⁻¹) := by
  have hσ := H.hσ
  set c := (Real.sqrt (2 * Real.pi) * σ)⁻¹ with hc
  have hc0 : 0 < c := by positivity
  have hpt : ∀ t ∈ N, ENNReal.ofReal (v t) ≤
      ENNReal.ofReal (Real.exp θ) * ENNReal.ofReal (gd σ t) + ENNReal.ofReal (20 * κ * c) := by
    intro t ht
    have ht2 : |t| ≤ 2 * σ := abs_le.2 (hNs ht)
    have hb := P1 hσ H.hθ0 H.hθ H.hκ0 H.hκ ht2
      (H.hup t (ht2.trans (by nlinarith [H.hsL])))
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_add
      (mul_nonneg (Real.exp_pos _).le (gd_nonneg hσ _)) (by nlinarith [H.hκ0])]
    exact ENNReal.ofReal_le_ofReal hb
  calc ∫⁻ t in N, ENNReal.ofReal (v t)
      ≤ ∫⁻ t in N, (ENNReal.ofReal (Real.exp θ) * ENNReal.ofReal (gd σ t) +
          ENNReal.ofReal (20 * κ * c)) :=
        setLIntegral_mono (by fun_prop) hpt
    _ = ENNReal.ofReal (Real.exp θ) * (∫⁻ t in N, ENNReal.ofReal (gd σ t)) +
          ENNReal.ofReal (20 * κ * c) * volume N := by
        rw [lintegral_add_right _ measurable_const,
          lintegral_const_mul _ (by fun_prop), setLIntegral_const]
    _ ≤ ENNReal.ofReal (Real.exp θ) * gaussianReal 0 (σ ^ 2).toNNReal N +
          ENNReal.ofReal (20 * κ * c) * ENNReal.ofReal (4 * σ) := by
        have hvolN : volume N ≤ ENNReal.ofReal (4 * σ) :=
          calc volume N ≤ volume (Icc (-(2 * σ)) (2 * σ)) := measure_mono hNs
            _ = ENNReal.ofReal (4 * σ) := by rw [Real.volume_Icc]; ring_nf
        rw [W_apply hσ hN]
        exact add_le_add le_rfl (by gcongr)
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by nlinarith [H.hκ0])]; ring_nf

lemma L_K (H : Hyp σ sL θ κ ε1 v) {K : Set ℝ} (hK : MeasurableSet K)
    (hKs : ∀ t ∈ K, 2 * σ < |t| ∧ |t| ≤ 2 * σ + ε1 ∧ |t| ≤ 4 * σ * sL) :
    ∫⁻ t in K, ENNReal.ofReal (v t) ≤
      ENNReal.ofReal (2 * ε1 * (Real.sqrt (2 * Real.pi) * σ)⁻¹) := by
  have hσ := H.hσ
  set c := (Real.sqrt (2 * Real.pi) * σ)⁻¹ with hc
  have hc0 : 0 < c := by positivity
  have hpt : ∀ t ∈ K, ENNReal.ofReal (v t) ≤ ENNReal.ofReal c := by
    intro t ht
    exact ENNReal.ofReal_le_ofReal (P2 hσ H.hθ H.hκ0 H.hκ ((hKs t ht).1.le) (H.hup t ((hKs t ht).2.2)))
  have hsub : K ⊆ Icc (-(2 * σ + ε1)) (-(2 * σ)) ∪ Icc (2 * σ) (2 * σ + ε1) := by
    intro t ht
    obtain ⟨h1, h2, -⟩ := hKs t ht
    rcases le_or_gt 0 t with h | h
    · rw [abs_of_nonneg h] at h1 h2; right; exact ⟨h1.le, h2⟩
    · rw [abs_of_neg h] at h1 h2; left; exact ⟨by linarith, by linarith⟩
  calc ∫⁻ t in K, ENNReal.ofReal (v t) ≤ ∫⁻ t in K, ENNReal.ofReal c :=
        setLIntegral_mono measurable_const hpt
    _ = ENNReal.ofReal c * volume K := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal c * (ENNReal.ofReal ε1 + ENNReal.ofReal ε1) := by
        gcongr
        calc volume K ≤ volume (Icc (-(2 * σ + ε1)) (-(2 * σ)) ∪ Icc (2 * σ) (2 * σ + ε1)) :=
              measure_mono hsub
          _ ≤ volume (Icc (-(2 * σ + ε1)) (-(2 * σ))) + volume (Icc (2 * σ) (2 * σ + ε1)) :=
              measure_union_le _ _
          _ = _ := by rw [Real.volume_Icc, Real.volume_Icc]; ring_nf
    _ = _ := by
        rw [← ENNReal.ofReal_add H.hε0.le H.hε0.le, ← ENNReal.ofReal_mul hc0.le]; ring_nf

/-- right tail, shifted towards the centre. -/
lemma L_Tp (H : Hyp σ sL θ κ ε1 v) {T : Set ℝ} (hT : MeasurableSet T)
    (hTs : ∀ t ∈ T, 2 * σ + ε1 < t ∧ t ≤ 4 * σ * sL) :
    ∫⁻ t in T, ENNReal.ofReal (v t) ≤
      ENNReal.ofReal (Real.exp θ) * gaussianReal 0 (σ ^ 2).toNNReal {x | x + ε1 ∈ T} := by
  have hσ := H.hσ
  have hT' : MeasurableSet {x : ℝ | x + ε1 ∈ T} := (measurable_add_const ε1) hT
  have e1 : ∫⁻ t in T, ENNReal.ofReal (v t) =
      ∫⁻ x in {x | x + ε1 ∈ T}, ENNReal.ofReal (v (x + ε1)) := by
    rw [shiftL (fun y => ENNReal.ofReal (v y)) H.hvm.ennreal_ofReal _ hT' ε1]
    congr 2; ext y; simp
  rw [e1, W_apply hσ hT', ← lintegral_const_mul _ (by fun_prop)]
  apply setLIntegral_mono (by fun_prop)
  intro x hx
  obtain ⟨h1, h2⟩ := hTs _ hx
  have habs : |x + ε1| ≤ 4 * σ * sL := by rw [abs_of_pos (by linarith [H.hε0])]; exact h2
  have := P3 hσ H.hκ0 H.hε1 (by linarith [H.hε0]) h2 (by linarith) H.hε0.le (H.hup _ habs)
  rw [add_sub_cancel_right] at this
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal this

/-- left tail, shifted towards the centre. -/
lemma L_Tm (H : Hyp σ sL θ κ ε1 v) {T : Set ℝ} (hT : MeasurableSet T)
    (hTs : ∀ t ∈ T, t < -(2 * σ + ε1) ∧ -(4 * σ * sL) ≤ t) :
    ∫⁻ t in T, ENNReal.ofReal (v t) ≤
      ENNReal.ofReal (Real.exp θ) * gaussianReal 0 (σ ^ 2).toNNReal {x | x + -ε1 ∈ T} := by
  have hσ := H.hσ
  have hT' : MeasurableSet {x : ℝ | x + -ε1 ∈ T} := (measurable_add_const (-ε1)) hT
  have e1 : ∫⁻ t in T, ENNReal.ofReal (v t) =
      ∫⁻ x in {x | x + -ε1 ∈ T}, ENNReal.ofReal (v (x + -ε1)) := by
    rw [shiftL (fun y => ENNReal.ofReal (v y)) H.hvm.ennreal_ofReal _ hT' (-ε1)]
    congr 2; ext y; simp
  rw [e1, W_apply hσ hT', ← lintegral_const_mul _ (by fun_prop)]
  apply setLIntegral_mono (by fun_prop)
  intro x hx
  obtain ⟨h1, h2⟩ := hTs _ hx
  have habs : |x + -ε1| ≤ 4 * σ * sL := by
    rw [abs_of_neg (by linarith [H.hε0])]; linarith
  have hy := H.hup _ habs
  rw [← neg_sq] at hy
  have := P3 (y := v (x + -ε1)) hσ H.hκ0 H.hε1 (t := -(x + -ε1)) (by linarith [H.hε0])
    (by linarith) (by linarith) H.hε0.le hy
  rw [show -(x + -ε1) - ε1 = -x by ring, gd_neg] at this
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal this

end Z62C

namespace Z62C

/-- an empty gap of length `79 ε1` inside the centre, adjacent to `B` (cases в), г) of the proof). -/
lemma gap_exists {σ ε1 : ℝ} (hε0 : 0 < ε1) {B : Set ℝ} (hB : IsCompact B) {p : ℝ}
    (hp : p ∈ Icc (-(2 * σ)) (2 * σ)) (hpB : ∀ s ∈ B, 80 * ε1 < |p - s|) {b : ℝ} (hb : b ∈ B)
    (hb2 : |b| ≤ 2 * σ + ε1) :
    ∃ a : ℝ, Icc a (a + 79 * ε1) ⊆ Icc (-(2 * σ)) (2 * σ) ∧
      (∀ x ∈ Icc a (a + 79 * ε1), x ∉ B) ∧ Icc a (a + 79 * ε1) ⊆ nb (82 * ε1) B := by
  have hb' := abs_le.1 hb2
  rcases lt_trichotomy b p with hlt | heq | hgt
  · set S := B ∩ Iic p with hS
    have hSc : IsCompact S := hB.inter_right isClosed_Iic
    have hbS : b ∈ S := ⟨hb, hlt.le⟩
    have hne : S.Nonempty := ⟨b, hbS⟩
    have hmem := hSc.sSup_mem hne
    set m := sSup S with hm
    have hbm : b ≤ m := le_csSup hSc.bddAbove hbS
    have hmp : m ≤ p := hmem.2
    have hgap := hpB m hmem.1
    rw [abs_of_nonneg (by linarith)] at hgap
    refine ⟨m + ε1, ?_, ?_, ?_⟩
    · intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2, hp.2]⟩
    · intro x hx hxB
      have hxS : x ∈ S := ⟨hxB, by simp only [mem_Iic]; linarith [hx.2]⟩
      have := le_csSup hSc.bddAbove hxS
      linarith [hx.1]
    · intro x hx
      exact ⟨m, hmem.1, abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
  · have := hpB b hb; rw [heq, sub_self, abs_zero] at this; linarith
  · set S := B ∩ Ici p with hS
    have hSc : IsCompact S := hB.inter_right isClosed_Ici
    have hbS : b ∈ S := ⟨hb, hgt.le⟩
    have hne : S.Nonempty := ⟨b, hbS⟩
    have hmem := hSc.sInf_mem hne
    set m := sInf S with hm
    have hbm : m ≤ b := csInf_le hSc.bddBelow hbS
    have hmp : p ≤ m := hmem.2
    have hgap := hpB m hmem.1
    rw [abs_of_nonpos (by linarith)] at hgap
    refine ⟨m - 80 * ε1, ?_, ?_, ?_⟩
    · intro x hx; exact ⟨by linarith [hx.1, hp.1], by linarith [hx.2]⟩
    · intro x hx hxB
      have hxS : x ∈ S := ⟨hxB, by simp only [mem_Ici]; linarith [hx.1]⟩
      have := csInf_le hSc.bddBelow hxS
      linarith [hx.2]
    · intro x hx
      exact ⟨m, hmem.1, abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩

lemma exp_two_lt : Real.exp 2 < 7.9 := by
  have h := Real.exp_one_lt_d9
  have h0 := Real.exp_pos 1
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  nlinarith

variable {σ sL θ κ ε1 : ℝ} {v : ℝ → ℝ}

theorem core_abs (H : Hyp σ sL θ κ ε1 v) {B : Set ℝ} (hB : IsCompact B)
    (hBs : ∀ t ∈ B, |t| ≤ 4 * σ * sL) :
    ∫⁻ t in B, ENNReal.ofReal (v t) ≤
      gaussianReal 0 (σ ^ 2).toNNReal (nb (82 * ε1) B) +
        ENNReal.ofReal (2 * θ + 2 * Real.exp (-8 * sL ^ 2)) := by
  have hσ := H.hσ
  have hε0 := H.hε0
  have hvm := H.hvm
  set W := gaussianReal 0 (σ ^ 2).toNNReal with hW
  set E := nb (82 * ε1) B with hEdef
  have hEc : IsCompact E := isCompact_nb hB (by linarith)
  have hEm : MeasurableSet E := hEc.isClosed.measurableSet
  have hBm : MeasurableSet B := hB.isClosed.measurableSet
  set c := (Real.sqrt (2 * Real.pi) * σ)⁻¹ with hc
  have hc0 : 0 < c := by positivity
  set μv := volume.withDensity (fun t => ENNReal.ofReal (v t)) with hμvdef
  have hμv : ∀ S, MeasurableSet S → μv S = ∫⁻ t in S, ENNReal.ofReal (v t) :=
    fun S hS => withDensity_apply _ hS
  haveI : IsProbabilityMeasure μv :=
    ⟨by rw [hμv _ MeasurableSet.univ, Measure.restrict_univ, H.hv1]⟩
  have heθ : Real.exp θ ≤ 1 + 2 * θ := exp_le_one_add_two H.hθ0 (by linarith [H.hθ])
  have heθ1 : 1 ≤ Real.exp θ := Real.one_le_exp H.hθ0
  have hWE1 : W E ≤ 1 := prob_le_one
  have he8 : 0 ≤ Real.exp (-8 * sL ^ 2) := (Real.exp_pos _).le
  have hBE : B ⊆ E := self_sub_nb (by linarith)
  by_cases hcase : ∀ p ∈ Icc (-(2 * σ)) (2 * σ), p ∈ nb (80 * ε1) B
  · ------------------------------------------------------------------ case б)
    set Sp := Eᶜ ∩ Ioo (2 * σ + ε1) (4 * σ * sL) with hSp
    set Sm := Eᶜ ∩ Ioo (-(4 * σ * sL)) (-(2 * σ + ε1)) with hSm
    have hSpm : MeasurableSet Sp := hEm.compl.inter measurableSet_Ioo
    have hSmm : MeasurableSet Sm := hEm.compl.inter measurableSet_Ioo
    have hcov : Eᶜ ⊆ {t | 4 * σ * sL ≤ t} ∪ {t | t ≤ -(4 * σ * sL)} ∪ Sp ∪ Sm := by
      intro t ht
      by_cases h1 : 4 * σ * sL ≤ t
      · left; left; left; exact h1
      by_cases h2 : t ≤ -(4 * σ * sL)
      · left; left; right; exact h2
      by_cases h3 : 2 * σ + ε1 < t
      · left; right; exact ⟨ht, h3, by linarith⟩
      by_cases h4 : t < -(2 * σ + ε1)
      · right; exact ⟨ht, by linarith, h4⟩
      exfalso
      push_neg at h3 h4
      set p := max (-(2 * σ)) (min t (2 * σ)) with hp
      have hpI : p ∈ Icc (-(2 * σ)) (2 * σ) :=
        ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
      have htp : |t - p| ≤ ε1 := by
        rw [hp]
        rcases le_total t (2 * σ) with h5 | h5
        · rw [min_eq_left h5]
          rcases le_total (-(2 * σ)) t with h6 | h6
          · rw [max_eq_right h6]; simp; linarith
          · rw [max_eq_left h6]; rw [abs_le]; constructor <;> linarith
        · rw [min_eq_right h5, max_eq_right (by linarith)]; rw [abs_le]; constructor <;> linarith
      obtain ⟨s, hs, hps⟩ := hcase p hpI
      apply ht
      refine ⟨s, hs, ?_⟩
      calc |t - s| = |(t - p) + (p - s)| := by ring_nf
        _ ≤ |t - p| + |p - s| := abs_add_le _ _
        _ ≤ 82 * ε1 := by linarith
    -- the Gaussian mass of the shifted right part
    set Sp' := {y : ℝ | y - -ε1 ∈ Sp} with hSp'
    set Sm' := {y : ℝ | y - ε1 ∈ Sm} with hSm'
    have hSp'm : MeasurableSet Sp' := (measurable_sub_const _) hSpm
    have hSm'm : MeasurableSet Sm' := (measurable_sub_const _) hSmm
    have hWSp : W Sp ≤ ENNReal.ofReal (Real.exp θ) * μv Sp' := by
      rw [W_apply hσ hSpm, hμv _ hSp'm,
        ← shiftL (fun y => ENNReal.ofReal (v y)) H.hvm.ennreal_ofReal _ hSpm (-ε1),
        ← lintegral_const_mul _ (by fun_prop)]
      apply setLIntegral_mono (by fun_prop)
      intro t ht
      obtain ⟨-, h1, h2⟩ := ht
      have habs : |t - ε1| ≤ 4 * σ * sL := by
        rw [abs_of_nonneg (by linarith)]; linarith
      have := P4 hσ H.hκ0 H.hε1 (by linarith) h2.le (by linarith) hε0.le (H.hlo _ habs)
      rw [← sub_eq_add_neg, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      exact ENNReal.ofReal_le_ofReal this
    have hWSm : W Sm ≤ ENNReal.ofReal (Real.exp θ) * μv Sm' := by
      rw [W_apply hσ hSmm, hμv _ hSm'm,
        ← shiftL (fun y => ENNReal.ofReal (v y)) H.hvm.ennreal_ofReal _ hSmm ε1,
        ← lintegral_const_mul _ (by fun_prop)]
      apply setLIntegral_mono (by fun_prop)
      intro t ht
      obtain ⟨-, h1, h2⟩ := ht
      have habs : |t + ε1| ≤ 4 * σ * sL := by
        rw [abs_of_neg (by linarith)]; linarith
      have hy := H.hlo _ habs
      rw [show (t + ε1) = -(-t - ε1) by ring, neg_sq] at hy
      have := P4 (t := -t) hσ H.hκ0 H.hε1 (by linarith) (by linarith) (by linarith) hε0.le hy
      rw [gd_neg, show -(-t - ε1) = t + ε1 by ring] at this
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      exact ENNReal.ofReal_le_ofReal this
    have hSpB : Sp' ⊆ Bᶜ ∩ Ioi (2 * σ) := by
      intro y hy
      simp only [hSp', mem_setOf_eq, sub_neg_eq_add] at hy
      obtain ⟨hyE, h1, -⟩ := hy
      refine ⟨fun hyB => hyE ⟨y, hyB, ?_⟩, by simp only [mem_Ioi]; linarith⟩
      rw [add_sub_cancel_left, abs_of_pos hε0]; linarith
    have hSmB : Sm' ⊆ Bᶜ ∩ Iio (-(2 * σ)) := by
      intro y hy
      simp only [hSm', mem_setOf_eq] at hy
      obtain ⟨hyE, -, h2⟩ := hy
      refine ⟨fun hyB => hyE ⟨y, hyB, ?_⟩, by simp only [mem_Iio]; linarith⟩
      rw [show y - ε1 - y = -ε1 by ring, abs_neg, abs_of_pos hε0]; linarith
    have hdisj : Disjoint Sp' Sm' := by
      rw [Set.disjoint_left]; intro y h1 h2
      have := (hSpB h1).2; have := (hSmB h2).2
      simp only [mem_Ioi, mem_Iio] at *; linarith
    have hμSB : μv Sp' + μv Sm' ≤ μv Bᶜ := by
      rw [← measure_union hdisj hSm'm]
      exact measure_mono (union_subset (fun y hy => (hSpB hy).1) (fun y hy => (hSmB hy).1))
    have htail1 : W {t | 4 * σ * sL ≤ t} ≤ ENNReal.ofReal (Real.exp (-8 * sL ^ 2)) := by
      rw [← ofReal_measureReal]
      apply ENNReal.ofReal_le_ofReal
      refine (gauss_tail hσ (by nlinarith [H.hsL])).trans (le_of_eq ?_)
      congr 1; field_simp; ring
    have htail2 : W {t | t ≤ -(4 * σ * sL)} ≤ ENNReal.ofReal (Real.exp (-8 * sL ^ 2)) := by
      rw [← ofReal_measureReal]
      apply ENNReal.ofReal_le_ofReal
      refine (gauss_tail_neg hσ (by nlinarith [H.hsL])).trans (le_of_eq ?_)
      congr 1; field_simp; ring
    have hWEc : W Eᶜ ≤ ENNReal.ofReal (2 * Real.exp (-8 * sL ^ 2)) +
        ENNReal.ofReal (Real.exp θ) * μv Bᶜ := by
      calc W Eᶜ ≤ W ({t | 4 * σ * sL ≤ t} ∪ {t | t ≤ -(4 * σ * sL)} ∪ Sp ∪ Sm) :=
            measure_mono hcov
        _ ≤ W {t | 4 * σ * sL ≤ t} + W {t | t ≤ -(4 * σ * sL)} + W Sp + W Sm := by
            refine (measure_union_le _ _).trans ?_
            gcongr
            refine (measure_union_le _ _).trans ?_
            gcongr
            exact measure_union_le _ _
        _ ≤ ENNReal.ofReal (Real.exp (-8 * sL ^ 2)) + ENNReal.ofReal (Real.exp (-8 * sL ^ 2)) +
              ENNReal.ofReal (Real.exp θ) * μv Sp' + ENNReal.ofReal (Real.exp θ) * μv Sm' := by
            gcongr
        _ = ENNReal.ofReal (2 * Real.exp (-8 * sL ^ 2)) +
              ENNReal.ofReal (Real.exp θ) * (μv Sp' + μv Sm') := by
            rw [← ENNReal.ofReal_add he8 he8, mul_add]; ring_nf
        _ ≤ _ := by gcongr
    -- pass to real numbers
    have hreal : W.real Eᶜ ≤ 2 * Real.exp (-8 * sL ^ 2) + Real.exp θ * μv.real Bᶜ := by
      have := ENNReal.toReal_mono (by finiteness) hWEc
      rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (Real.exp_pos _).le] at this
      exact this
    rw [probReal_compl_eq_one_sub hEm, probReal_compl_eq_one_sub hBm] at hreal
    have ha0 : 0 ≤ μv.real B := measureReal_nonneg
    have hfin : μv.real B ≤ W.real E + (2 * θ + 2 * Real.exp (-8 * sL ^ 2)) := by
      nlinarith
    rw [← hμv _ hBm, ← ofReal_measureReal (μ := μv), ← ofReal_measureReal (μ := W) (s := E),
      ← ENNReal.ofReal_add measureReal_nonneg (by linarith [H.hθ0])]
    exact ENNReal.ofReal_le_ofReal hfin
  · ------------------------------------------------------------------ cases а), в), г)
    push_neg at hcase
    obtain ⟨p, hp, hpB⟩ := hcase
    have hpB' : ∀ s ∈ B, 80 * ε1 < |p - s| := by
      intro s hs; by_contra h; push_neg at h; exact hpB ⟨s, hs, h⟩
    set N := B ∩ Icc (-(2 * σ)) (2 * σ) with hN
    set K := B ∩ ({t : ℝ | 2 * σ < |t|} ∩ {t | |t| ≤ 2 * σ + ε1}) with hK
    set Tp := B ∩ Ioi (2 * σ + ε1) with hTp
    set Tm := B ∩ Iio (-(2 * σ + ε1)) with hTm
    have hNm : MeasurableSet N := hBm.inter measurableSet_Icc
    have hKm : MeasurableSet K := hBm.inter ((measurableSet_lt measurable_const
      continuous_abs.measurable).inter (measurableSet_le continuous_abs.measurable measurable_const))
    have hTpm : MeasurableSet Tp := hBm.inter measurableSet_Ioi
    have hTmm : MeasurableSet Tm := hBm.inter measurableSet_Iio
    have hcover : B ⊆ N ∪ K ∪ Tp ∪ Tm := by
      intro t ht
      by_cases h1 : |t| ≤ 2 * σ
      · left; left; left; exact ⟨ht, abs_le.1 h1⟩
      by_cases h2 : |t| ≤ 2 * σ + ε1
      · left; left; right; exact ⟨ht, lt_of_not_ge h1, h2⟩
      push_neg at h2
      rcases le_or_gt 0 t with h | h
      · rw [abs_of_nonneg h] at h2; left; right; exact ⟨ht, h2⟩
      · rw [abs_of_neg h] at h2; right; exact ⟨ht, by simp only [mem_Iio]; linarith⟩
    have hsplit : ∫⁻ t in B, ENNReal.ofReal (v t) ≤
        (∫⁻ t in N, ENNReal.ofReal (v t)) + (∫⁻ t in K, ENNReal.ofReal (v t)) +
          (∫⁻ t in Tp, ENNReal.ofReal (v t)) + (∫⁻ t in Tm, ENNReal.ofReal (v t)) := by
      rw [← hμv _ hBm, ← hμv _ hNm, ← hμv _ hKm, ← hμv _ hTpm, ← hμv _ hTmm]
      refine (measure_mono hcover).trans ?_
      refine (measure_union_le _ _).trans ?_
      gcongr
      refine (measure_union_le _ _).trans ?_
      gcongr
      exact measure_union_le _ _
    -- the gap
    obtain ⟨G, hGm, hGc, hGB, hGE, hNK⟩ : ∃ G : Set ℝ, MeasurableSet G ∧
        G ⊆ Icc (-(2 * σ)) (2 * σ) ∧ (∀ x ∈ G, x ∉ B) ∧ G ⊆ E ∧
        (∫⁻ t in N, ENNReal.ofReal (v t)) + (∫⁻ t in K, ENNReal.ofReal (v t)) ≤
          ENNReal.ofReal (Real.exp θ) * W N + W G := by
      by_cases hb : ∃ b ∈ B, |b| ≤ 2 * σ + ε1
      · obtain ⟨b, hbB, hb2⟩ := hb
        obtain ⟨a, hGc, hGB, hGE⟩ := gap_exists hε0 hB hp hpB' hbB hb2
        refine ⟨Icc a (a + 79 * ε1), measurableSet_Icc, hGc, hGB, hGE, ?_⟩
        have hLN := L_N H hNm inter_subset_right
        have hLK := L_K H hKm (fun t ht => ⟨ht.2.1, ht.2.2, hBs t ht.1⟩)
        have hWG : ENNReal.ofReal (Real.exp (-2) * c * (79 * ε1)) ≤ W (Icc a (a + 79 * ε1)) := by
          rw [W_apply hσ measurableSet_Icc, ENNReal.ofReal_mul (by positivity)]
          calc ENNReal.ofReal (Real.exp (-2) * c) * ENNReal.ofReal (79 * ε1)
              = ∫⁻ t in Icc a (a + 79 * ε1), ENNReal.ofReal (Real.exp (-2) * c) := by
                rw [setLIntegral_const, Real.volume_Icc]; ring_nf
            _ ≤ _ := by
                apply setLIntegral_mono (by fun_prop)
                intro t ht
                exact ENNReal.ofReal_le_ofReal (gd_ge hσ (abs_le.2 (hGc ht)))
        have hnum : 80 * κ * σ * c + 2 * ε1 * c ≤ Real.exp (-2) * c * (79 * ε1) := by
          have h1 : 10 * κ * σ ≤ ε1 := by nlinarith [H.hε1, H.hsL, H.hκ0]
          have h2 : 10 / 79 ≤ Real.exp (-2) := by
            rw [Real.exp_neg]
            rw [le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
            have := exp_two_lt
            rw [inv_div]; linarith
          nlinarith [mul_le_mul_of_nonneg_right h1 hc0.le,
            mul_le_mul_of_nonneg_right h2 (by positivity : (0:ℝ) ≤ c * (79 * ε1))]
        calc (∫⁻ t in N, ENNReal.ofReal (v t)) + (∫⁻ t in K, ENNReal.ofReal (v t))
            ≤ (ENNReal.ofReal (Real.exp θ) * W N + ENNReal.ofReal (80 * κ * σ * c)) +
                ENNReal.ofReal (2 * ε1 * c) := add_le_add hLN hLK
          _ = ENNReal.ofReal (Real.exp θ) * W N +
                ENNReal.ofReal (80 * κ * σ * c + 2 * ε1 * c) := by
              rw [ENNReal.ofReal_add (by have := H.hκ0; positivity) (by positivity), add_assoc]
          _ ≤ _ := by gcongr; exact (ENNReal.ofReal_le_ofReal hnum).trans hWG
      · push_neg at hb
        have hN0 : N = ∅ := by
          ext t; simp only [hN, mem_inter_iff, mem_Icc, mem_empty_iff_false, iff_false, not_and]
          intro ht h1 h2; have := hb t ht; have := abs_le.2 ⟨h1, h2⟩; linarith
        have hK0 : K = ∅ := by
          ext t; simp only [hK, mem_inter_iff, mem_setOf_eq, mem_empty_iff_false, iff_false,
            not_and]
          intro ht _ h2; have := hb t ht; linarith
        refine ⟨∅, MeasurableSet.empty, empty_subset _, fun x hx => hx.elim, empty_subset _, ?_⟩
        rw [hN0, hK0, Measure.restrict_empty, lintegral_zero_measure]; simp
    have hLTp := L_Tp H hTpm (fun t ht => ⟨ht.2, (abs_le.1 (hBs t ht.1)).2⟩)
    have hLTm := L_Tm H hTmm (fun t ht => ⟨ht.2, (abs_le.1 (hBs t ht.1)).1⟩)
    set Tp' := {x : ℝ | x + ε1 ∈ Tp} with hTp'
    set Tm' := {x : ℝ | x + -ε1 ∈ Tm} with hTm'
    have hTp'm : MeasurableSet Tp' := (measurable_add_const _) hTpm
    have hTm'm : MeasurableSet Tm' := (measurable_add_const _) hTmm
    have hTp'I : Tp' ⊆ Ioi (2 * σ) := by
      intro x hx; have := hx.2; simp only [mem_Ioi] at *; linarith
    have hTm'I : Tm' ⊆ Iio (-(2 * σ)) := by
      intro x hx; have := hx.2; simp only [mem_Iio] at *; linarith
    have hTp'E : Tp' ⊆ E := by
      intro x hx
      refine ⟨x + ε1, hx.1, ?_⟩
      rw [show x - (x + ε1) = -ε1 by ring, abs_neg, abs_of_pos hε0]; linarith
    have hTm'E : Tm' ⊆ E := by
      intro x hx
      refine ⟨x + -ε1, hx.1, ?_⟩
      rw [show x - (x + -ε1) = ε1 by ring, abs_of_pos hε0]; linarith
    have hNI : N ⊆ Icc (-(2 * σ)) (2 * σ) := inter_subset_right
    have hD : W N + W Tp' + W Tm' + W G ≤ W E := by
      have d1 : Disjoint N Tp' := by
        rw [Set.disjoint_left]; intro x h1 h2
        have := (hNI h1).2; have := hTp'I h2; simp only [mem_Ioi] at *; linarith
      have d2 : Disjoint (N ∪ Tp') Tm' := by
        rw [Set.disjoint_left]; intro x h1 h2
        have h3 := hTm'I h2; simp only [mem_Iio] at h3
        rcases h1 with h1 | h1
        · have := (hNI h1).1; linarith
        · have := hTp'I h1; simp only [mem_Ioi] at this; linarith
      have d3 : Disjoint (N ∪ Tp' ∪ Tm') G := by
        rw [Set.disjoint_left]; intro x h1 h2
        have h3 := hGc h2
        rcases h1 with (h1 | h1) | h1
        · exact hGB x h2 h1.1
        · have := hTp'I h1; simp only [mem_Ioi] at this; linarith [h3.2]
        · have := hTm'I h1; simp only [mem_Iio] at this; linarith [h3.1]
      rw [← measure_union d1 hTp'm, ← measure_union d2 hTm'm, ← measure_union d3 hGm]
      exact measure_mono (union_subset (union_subset (union_subset (inter_subset_left.trans hBE)
        hTp'E) hTm'E) hGE)
    have hWG1 : W G ≤ ENNReal.ofReal (Real.exp θ) * W G := by
      calc W G = 1 * W G := (one_mul _).symm
        _ ≤ _ := by gcongr; rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal heθ1
    calc ∫⁻ t in B, ENNReal.ofReal (v t)
        ≤ (ENNReal.ofReal (Real.exp θ) * W N + W G) +
            ENNReal.ofReal (Real.exp θ) * W Tp' + ENNReal.ofReal (Real.exp θ) * W Tm' := by
          refine hsplit.trans ?_
          gcongr
      _ ≤ (ENNReal.ofReal (Real.exp θ) * W N + ENNReal.ofReal (Real.exp θ) * W G) +
            ENNReal.ofReal (Real.exp θ) * W Tp' + ENNReal.ofReal (Real.exp θ) * W Tm' := by
          gcongr
      _ = ENNReal.ofReal (Real.exp θ) * (W N + W Tp' + W Tm' + W G) := by ring
      _ ≤ ENNReal.ofReal (Real.exp θ) * W E := by gcongr
      _ ≤ ENNReal.ofReal (1 + 2 * θ) * W E := by gcongr
      _ = W E + ENNReal.ofReal (2 * θ) * W E := by
          rw [ENNReal.ofReal_add zero_le_one (by linarith [H.hθ0]), ENNReal.ofReal_one, add_mul,
            one_mul]
      _ ≤ W E + ENNReal.ofReal (2 * θ) * 1 := by gcongr
      _ ≤ _ := by
          rw [mul_one]; gcongr; linarith

end Z62C

theorem solution :
    ∀ C0 C3 C4 : ℝ, 0 < C0 → 0 < C3 → 0 < C4 →
    ∃ c1 c2 c3 c4 : ℝ, 0 < c1 ∧ 0 < c2 ∧ 0 < c3 ∧ 0 < c4 ∧
      ∀ (k : ℕ) (τ σ : ℝ), 1 ≤ k → 0 < τ → τ ≤ c1 / k → τ ≤ Real.exp (-1) → 0 < σ →
      c2 * (k : ℝ) ^ 3 * τ ^ 2 * |Real.log τ| ≤ σ ^ 2 →
      ∀ u : ℝ → ℝ, Measurable u → (∀ t, 0 ≤ u t) → Integrable u → ∫ t, u t = 1 →
      ∀ ak : ℝ, |ak| ≤ C0 * k * τ * |Real.log τ| →
      (∀ t : ℝ, |t| ≤ 4 * σ * Real.sqrt |Real.log τ| →
        u (t + ak) ≤ (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-t ^ 2 / (2 * σ ^ 2) +
          (C3 * τ + C4 * k * Real.sqrt k * τ * Real.sqrt |Real.log τ| / σ * (1 + t ^ 2 / σ ^ 2))) ∧
        (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-t ^ 2 / (2 * σ ^ 2) -
          (C3 * τ + C4 * k * Real.sqrt k * τ * Real.sqrt |Real.log τ| / σ * (1 + t ^ 2 / σ ^ 2))) ≤
          u (t + ak)) →
      ∀ A : Set ℝ, IsClosed A →
        A ⊆ Set.Icc (-(2 * σ * Real.sqrt |Real.log τ|)) (2 * σ * Real.sqrt |Real.log τ|) →
        ∫ t in A, u t ≤
          (gaussianReal 0 (σ ^ 2).toNNReal
            {t | ∃ s ∈ A, |t - s| ≤ c3 * k * Real.sqrt k * τ * |Real.log τ|}).toReal + c4 * τ := by
  intro C0 C3 C4 hC0 hC3 hC4
  refine ⟨1 / (8 * C3), (10 * C4 + C0) ^ 2, 820 * C4 + C0, 2 * C3 + 2, by positivity,
    by positivity, by positivity, by positivity, ?_⟩
  intro k τ σ hk hτ0 hτ1 hτe hσ hvar u hum hu0 huint hu1 ak hak hbd A hAc hAs
  -- basic quantities
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set L := |Real.log τ| with hL
  have hlog : Real.log τ ≤ -1 := (Real.log_le_iff_le_exp hτ0).2 hτe
  have hL1 : 1 ≤ L := by rw [hL, abs_of_neg (by linarith)]; linarith
  set sL := Real.sqrt L with hsL
  have hsL1 : 1 ≤ sL := Real.one_le_sqrt.2 hL1
  have hsL2 : sL ^ 2 = L := Real.sq_sqrt (by linarith)
  set sk := Real.sqrt (k : ℝ) with hsk
  have hsk1 : 1 ≤ sk := Real.one_le_sqrt.2 hk1
  have hsk2 : sk ^ 2 = k := Real.sq_sqrt (by linarith)
  set K := (k : ℝ) * sk with hK
  have hK1 : (k : ℝ) ≤ K := by nlinarith
  have hK0 : 0 < K := by positivity
  have hτc : τ ≤ 1 / (8 * C3) := hτ1.trans (div_le_self (by positivity) hk1)
  -- σ is large
  set M := (10 * C4 + C0) * K * τ * sL with hM
  have hM0 : 0 ≤ M := by positivity
  have hσM : M ≤ σ := by
    have hM2 : M ^ 2 = (10 * C4 + C0) ^ 2 * (k : ℝ) ^ 3 * τ ^ 2 * L := by
      rw [hM, hK]
      have : ((10 * C4 + C0) * (↑k * sk) * τ * sL) ^ 2 =
          (10 * C4 + C0) ^ 2 * (k : ℝ) ^ 2 * sk ^ 2 * τ ^ 2 * sL ^ 2 := by ring
      rw [this, hsk2, hsL2]; ring
    by_contra h
    push_neg at h
    nlinarith
  set θ := C3 * τ with hθ
  set κ := C4 * k * sk * τ * sL / σ with hκ
  set ε1 := 10 * C4 * K * τ * L with hε1
  have hκσ : κ * σ = C4 * K * τ * sL := by
    rw [hκ, hK]; field_simp
  have hH : Z62C.Hyp σ sL θ κ ε1 (fun t => u (t + ak)) := by
    refine ⟨hσ, hsL1, by positivity, ?_, by positivity, ?_, by positivity, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hθ]; calc C3 * τ ≤ C3 * (1 / (8 * C3)) := by gcongr
        _ = 1 / 8 := by field_simp
    · rw [hκ, div_le_iff₀ hσ]
      have : C4 * ↑k * sk * τ * sL = C4 * (K * τ * sL) := by rw [hK]; ring
      rw [this]
      have hP : 0 ≤ K * τ * sL := by positivity
      have hMP : M = (10 * C4 + C0) * (K * τ * sL) := by rw [hM]; ring
      have := mul_nonneg hC0.le hP
      linarith
    · have : 10 * κ * σ * sL = ε1 := by
        rw [show 10 * κ * σ * sL = 10 * (κ * σ) * sL by ring, hκσ, hε1, ← hsL2]; ring
      exact this.le
    · exact hum.comp (measurable_add_const ak)
    · intro t; exact hu0 _
    · rw [lintegral_add_right_eq_self (fun t => ENNReal.ofReal (u t)) ak,
        ← ofReal_integral_eq_lintegral_ofReal huint (ae_of_all _ hu0), hu1, ENNReal.ofReal_one]
    · intro t ht; exact (hbd t ht).1
    · intro t ht; exact (hbd t ht).2
  -- the enlarged set
  have hAk : IsCompact A := (isCompact_Icc).of_isClosed_subset hAc hAs
  have hakb : |ak| ≤ C0 * K * τ * L := by
    refine hak.trans ?_
    have := mul_le_mul_of_nonneg_left hK1 (by positivity : (0:ℝ) ≤ C0)
    have h2 : 0 ≤ τ * L := by positivity
    rw [show C0 * ↑k * τ * L = (C0 * ↑k) * (τ * L) by ring,
      show C0 * K * τ * L = (C0 * K) * (τ * L) by ring]
    exact mul_le_mul_of_nonneg_right this h2
  have hakσ : |ak| ≤ σ * sL := by
    refine hakb.trans ?_
    have : C0 * K * τ * L = (C0 * K * τ * sL) * sL := by rw [← hsL2]; ring
    rw [this]
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    have : C0 * K * τ * sL ≤ M := by
      have hP : 0 ≤ K * τ * sL := by positivity
      have hMP : M = (10 * C4 + C0) * (K * τ * sL) := by rw [hM]; ring
      have := mul_nonneg hC4.le hP
      have e1 : C0 * K * τ * sL = C0 * (K * τ * sL) := by ring
      have e2 : (10 * C4 + C0) * (K * τ * sL) = 10 * (C4 * (K * τ * sL)) + C0 * (K * τ * sL) := by
        ring
      linarith
    linarith
  set B := Z62C.nb |ak| A with hB
  have hBc : IsCompact B := Z62C.isCompact_nb hAk (abs_nonneg _)
  have hBs : ∀ t ∈ B, |t| ≤ 4 * σ * sL := by
    rintro t ⟨s, hs, hts⟩
    have h1 := abs_le.2 (hAs hs)
    calc |t| = |(t - s) + s| := by ring_nf
      _ ≤ |t - s| + |s| := abs_add_le _ _
      _ ≤ |ak| + 2 * σ * sL := add_le_add hts h1
      _ ≤ 4 * σ * sL := by
          have := mul_nonneg hσ.le (by linarith : (0:ℝ) ≤ sL)
          linarith
  have hcore := Z62C.core_abs hH hBc hBs
  -- ∫_A u ≤ ∫_B v
  have hAB : ∫⁻ t in A, ENNReal.ofReal (u t) ≤ ∫⁻ t in B, ENNReal.ofReal (u (t + ak)) := by
    have hS : MeasurableSet {x : ℝ | x + ak ∈ A} := (measurable_add_const ak) hAc.measurableSet
    have e := Z62C.shiftL (fun y => ENNReal.ofReal (u y)) hum.ennreal_ofReal _ hS ak
    have hset : {y : ℝ | y - ak ∈ {x : ℝ | x + ak ∈ A}} = A := by ext y; simp
    rw [hset] at e
    rw [← e]
    apply lintegral_mono_set
    intro x hx
    refine ⟨x + ak, hx, ?_⟩
    rw [show x - (x + ak) = -ak by ring, abs_neg]
  have hnb : Z62C.nb (82 * ε1) B ⊆
      {t | ∃ s ∈ A, |t - s| ≤ (820 * C4 + C0) * k * Real.sqrt k * τ * |Real.log τ|} := by
    intro t ht
    obtain ⟨s, hs, h⟩ := Z62C.nb_nb ht
    refine ⟨s, hs, h.trans ?_⟩
    have : (820 * C4 + C0) * ↑k * Real.sqrt ↑k * τ * |Real.log τ| =
        82 * ε1 + C0 * K * τ * L := by rw [hε1, hK, hsk, hL]; ring
    rw [this]; linarith
  have herr : 2 * θ + 2 * Real.exp (-8 * sL ^ 2) ≤ (2 * C3 + 2) * τ := by
    have : Real.exp (-8 * sL ^ 2) ≤ τ := by
      rw [hsL2, hL, abs_of_neg (by linarith)]
      calc Real.exp (-8 * -Real.log τ) = Real.exp (8 * Real.log τ) := by ring_nf
        _ ≤ Real.exp (Real.log τ) := Real.exp_le_exp.2 (by linarith)
        _ = τ := Real.exp_log hτ0
    have e : 2 * θ = 2 * C3 * τ := by rw [hθ]; ring
    have e2 : (2 * C3 + 2) * τ = 2 * C3 * τ + 2 * τ := by ring
    linarith
  have hmain : ∫⁻ t in A, ENNReal.ofReal (u t) ≤
      gaussianReal 0 (σ ^ 2).toNNReal
        {t | ∃ s ∈ A, |t - s| ≤ (820 * C4 + C0) * k * Real.sqrt k * τ * |Real.log τ|} +
        ENNReal.ofReal ((2 * C3 + 2) * τ) :=
    hAB.trans (hcore.trans (add_le_add (measure_mono hnb) (ENNReal.ofReal_le_ofReal herr)))
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hu0) hum.aestronglyMeasurable]
  have := ENNReal.toReal_mono (by finiteness) hmain
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_ofReal (by positivity)] at this
  exact this
