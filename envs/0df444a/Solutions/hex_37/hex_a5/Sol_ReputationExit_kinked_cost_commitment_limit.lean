-- Prove2me | solution 1 for ReputationExit.kinked_cost_commitment_limit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T10:21:59.220693+00:00
-- url     : https://prove2.me/submissions/bd3508f4-480b-48df-b8fd-28085fbde919

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Theorems.hex_4c.hex_35.Thm_ReputationExit_commitment_set_converges_unique_maximizer

set_option autoImplicit false


/-! # A kinked cost makes `c = 1` the unique maximizer of the limit value

`W₀(c) = F(c)(1 - κ(c)) / (1 - F(c))` with `F(c) = P(θ ≥ 1/(1+c))`.  For the cost
`κ(c) = κ₁ c²` on `[0,1]` and `κ(c) = κ₁ + B (c - 1)` beyond, `c = 1` is the unique maximizer
on `[0, cmax]` as soon as `κ₁` is small and `B` is large relative to simple bounds on the prior. -/

namespace ReputationExit.HM

open MeasureTheory Set Filter Topology Real

noncomputable section

/-- The kinked cost. -/
def kink (κ1 B : ℝ) (c : ℝ) : ℝ := κ1 * min c 1 ^ 2 + B * max (c - 1) 0

section integrals
variable {p : ℝ → ℝ} (hpi : Integrable p) (hp0 : ∀ θ, 0 ≤ p θ) (hp1 : ∫ θ, p θ = 1)
include hpi hp1

lemma Ici_eq (x : ℝ) : ∫ θ in Ici x, p θ = 1 - ∫ θ in Iio x, p θ := by
  have h := integral_add_compl (μ := volume) (measurableSet_Iio (a := x)) hpi
  rw [compl_Iio, hp1] at h
  linarith

omit hp1 in
lemma Iio_split {a b : ℝ} (hab : a ≤ b) :
    ∫ θ in Iio b, p θ = (∫ θ in Iio a, p θ) + ∫ θ in Ico a b, p θ := by
  have hd : Disjoint (Iio a) (Ico a b) :=
    Set.disjoint_left.2 fun x hx hy => lt_irrefl _ (lt_of_lt_of_le (mem_Iio.1 hx) hy.1)
  rw [← Iio_union_Ico_eq_Iio hab, setIntegral_union hd measurableSet_Ico
    hpi.integrableOn hpi.integrableOn]

end integrals

lemma Ico_lower {p : ℝ → ℝ} (hpi : Integrable p) {a b m : ℝ} (hab : a ≤ b)
    (hm : ∀ θ ∈ Ico a b, m ≤ p θ) : m * (b - a) ≤ ∫ θ in Ico a b, p θ := by
  have := setIntegral_ge_of_const_le_real (μ := volume) measurableSet_Ico
    (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top) hm hpi.integrableOn
  rwa [Measure.real, Real.volume_Ico, ENNReal.toReal_ofReal (by linarith)] at this

lemma Ico_upper {p : ℝ → ℝ} (hpi : Integrable p) {a b M : ℝ} (hab : a ≤ b)
    (hM : ∀ θ ∈ Ico a b, p θ ≤ M) : ∫ θ in Ico a b, p θ ≤ M * (b - a) := by
  have hfin : volume (Ico a b) ≠ ⊤ := by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
  have := setIntegral_mono_on hpi.integrableOn (integrableOn_const hfin) measurableSet_Ico hM
  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ico,
    ENNReal.toReal_ofReal (by linarith)] at this
  linarith

set_option maxHeartbeats 1000000 in
/-- Algebra for costs below the kink. -/
lemma alg_lo {G0 Gx U m κ1 c : ℝ} (hG0 : 0 < G0) (hGU : G0 ≤ U) (hU : U ≤ 1 / 2)
    (hm : 0 < m) (hκ1 : 0 < κ1) (hκ1h : κ1 ≤ 1 / 2) (hκm : 16 * κ1 * U < m)
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hGx : G0 + m * ((1 - c) / 4) ≤ Gx) (hGx1 : Gx ≤ 1) :
    (1 - Gx) * (1 - κ1 * c ^ 2) / Gx < (1 - G0) * (1 - κ1) / G0 := by
  have hGxp : 0 < Gx := by nlinarith
  rw [div_lt_div_iff₀ hGxp hG0]
  have h1c : 0 < 1 - c := by linarith
  have hk : 0 < 1 - κ1 * c ^ 2 := by nlinarith
  -- (1 - Gx) ≤ (1 - G0)
  have hF : 1 - Gx ≤ 1 - G0 := by nlinarith
  have hF0 : 0 ≤ 1 - Gx := by linarith
  have step1 : (1 - Gx) * (1 - κ1 * c ^ 2) * G0 ≤ (1 - G0) * (1 - κ1 * c ^ 2) * G0 := by
    apply mul_le_mul_of_nonneg_right _ hG0.le
    exact mul_le_mul_of_nonneg_right hF hk.le
  have key : (1 - κ1 * c ^ 2) * G0 < (1 - κ1) * Gx := by
    have e1 : (1 - κ1 * c ^ 2) * G0 = (1 - κ1) * G0 + κ1 * (1 - c) * (1 + c) * G0 := by ring
    have h2 : κ1 * (1 - c) * (1 + c) * G0 ≤ κ1 * (1 - c) * 2 * U := by
      have : (1 + c) * G0 ≤ 2 * U := by nlinarith
      have hk1 : 0 ≤ κ1 * (1 - c) := by positivity
      nlinarith
    have h3 : κ1 * (1 - c) * 2 * U < (1 - κ1) * (m * ((1 - c) / 4)) := by
      have : κ1 * 2 * U < (1 - κ1) * (m / 4) := by nlinarith
      nlinarith
    have h4 : (1 - κ1) * (G0 + m * ((1 - c) / 4)) ≤ (1 - κ1) * Gx :=
      mul_le_mul_of_nonneg_left hGx (by linarith)
    nlinarith
  have hF1 : 0 < 1 - G0 := by linarith
  calc (1 - Gx) * (1 - κ1 * c ^ 2) * G0 ≤ (1 - G0) * ((1 - κ1 * c ^ 2) * G0) := by nlinarith
    _ < (1 - G0) * ((1 - κ1) * Gx) := mul_lt_mul_of_pos_left key hF1
    _ = (1 - G0) * (1 - κ1) * Gx := by ring

set_option maxHeartbeats 1000000 in
/-- Algebra for costs above the kink. -/
lemma alg_hi {G0 Gx I L M U κ1 B δ cm : ℝ} (hL : 0 < L) (hLG : L ≤ Gx) (hGU : G0 ≤ U)
    (hU : U ≤ 1 / 2) (hM : 0 ≤ M) (hκ1 : 0 < κ1) (hκ1h : κ1 ≤ 1 / 2)
    (hδ : 0 < δ) (hδc : δ ≤ cm) (hI0 : 0 ≤ I) (hI : I ≤ M * (δ / 4)) (hGx : G0 = Gx + I)
    (hB : M / 2 + M / (4 * L) + M ^ 2 * cm / (8 * L) < B) :
    (1 - Gx) * (1 - (κ1 + B * δ)) / Gx < (1 - G0) * (1 - κ1) / G0 := by
  have hGx0 : 0 < Gx := by linarith
  have hG0 : 0 < G0 := by linarith
  have hF1 : 1 / 2 ≤ 1 - G0 := by linarith
  have hrhs : 0 < (1 - G0) * (1 - κ1) / G0 := by
    apply div_pos _ hG0; apply mul_pos <;> linarith
  by_cases hneg : 1 - (κ1 + B * δ) ≤ 0
  · have : (1 - Gx) * (1 - (κ1 + B * δ)) / Gx ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ hGx0.le
      apply mul_nonpos_of_nonneg_of_nonpos _ hneg
      linarith
    linarith
  push Not at hneg
  set k := 1 - (κ1 + B * δ) with hk
  -- bounds
  have hMd : 0 ≤ M * (δ / 4) := by positivity
  have hnum : 1 - Gx ≤ (1 - G0) * (1 + M * (δ / 2)) := by
    have : 1 - Gx = (1 - G0) + I := by linarith
    rw [this]
    have : I ≤ (1 - G0) * (M * (δ / 2)) := by nlinarith
    nlinarith
  have hden : G0 ≤ Gx * (1 + M * (δ / 4) / L) := by
    have : I ≤ Gx * (M * (δ / 4) / L) := by
      have h1 : M * (δ / 4) / L * L = M * (δ / 4) := by field_simp
      have h2 : M * (δ / 4) ≤ Gx * (M * (δ / 4) / L) := by
        calc M * (δ / 4) = M * (δ / 4) / L * L := h1.symm
          _ ≤ M * (δ / 4) / L * Gx := mul_le_mul_of_nonneg_left hLG (by positivity)
          _ = Gx * (M * (δ / 4) / L) := by ring
      linarith
    nlinarith
  -- the product of the two factors
  set α := M / 2 + M / (4 * L) + M ^ 2 * cm / (8 * L) with hα
  have hα0 : 0 ≤ α := by
    have hcm : 0 ≤ cm := by linarith
    simp only [hα]; positivity
  have hprod : (1 + M * (δ / 2)) * (1 + M * (δ / 4) / L) ≤ 1 + δ * α := by
    have e : (1 + M * (δ / 2)) * (1 + M * (δ / 4) / L) =
        1 + δ * (M / 2 + M / (4 * L)) + δ * (δ * (M ^ 2 / (8 * L))) := by field_simp; ring
    rw [e]
    have : δ * (M ^ 2 / (8 * L)) ≤ M ^ 2 * cm / (8 * L) := by
      rw [mul_div_assoc']; apply div_le_div_of_nonneg_right _ (by positivity)
      have := sq_nonneg M; nlinarith
    have : δ * (δ * (M ^ 2 / (8 * L))) ≤ δ * (M ^ 2 * cm / (8 * L)) :=
      mul_le_mul_of_nonneg_left this hδ.le
    simp only [hα]; nlinarith
  have hfin : (1 + δ * α) * k < 1 - κ1 := by
    have : (1 + δ * α) * k = (1 - κ1) + δ * (α * (1 - κ1) - B) - α * B * δ ^ 2 := by
      simp only [hk]; ring
    rw [this]
    have h1 : α * (1 - κ1) - B < 0 := by nlinarith
    have h2 : 0 ≤ α * B * δ ^ 2 := by
      have : 0 < B := by linarith
      positivity
    nlinarith
  rw [div_lt_div_iff₀ hGx0 hG0]
  have hk0 : 0 < k := hneg
  calc (1 - Gx) * k * G0 ≤ ((1 - G0) * (1 + M * (δ / 2))) * k * (Gx * (1 + M * (δ / 4) / L)) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right hnum hk0.le) hden hG0.le
        apply mul_nonneg _ hk0.le; nlinarith
    _ = (1 - G0) * Gx * ((1 + M * (δ / 2)) * (1 + M * (δ / 4) / L) * k) := by ring
    _ ≤ (1 - G0) * Gx * ((1 + δ * α) * k) := by
        apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hprod hk0.le)
        apply mul_nonneg <;> linarith
    _ < (1 - G0) * Gx * (1 - κ1) := by
        apply mul_lt_mul_of_pos_left hfin; apply mul_pos <;> linarith
    _ = (1 - G0) * (1 - κ1) * Gx := by ring

set_option maxHeartbeats 1000000 in
/-- **The kinked cost has the unique maximizer `c = 1`.** -/
theorem kink_unique_max {p : ℝ → ℝ} (hpi : Integrable p) (hp0 : ∀ θ, 0 ≤ p θ) (hp1 : ∫ θ, p θ = 1)
    {cmax κ1 B m M U L : ℝ} (hcmax : 1 < cmax) (hκ1 : 0 < κ1) (hκ1h : κ1 ≤ 1 / 2)
    (hκm : 16 * κ1 * U < m) (hm0 : 0 < m) (hm : ∀ θ ∈ Icc (1 / 2 : ℝ) 1, m ≤ p θ)
    (hM0 : 0 ≤ M) (hM : ∀ θ ∈ Icc (1 / (1 + cmax)) (1 / 2 : ℝ), p θ ≤ M)
    (hU : ∫ θ in Iio (1 / 2 : ℝ), p θ ≤ U) (hUh : U ≤ 1 / 2)
    (hL0 : 0 < L) (hL : L ≤ ∫ θ in Iio (1 / (1 + cmax)), p θ)
    (hB : M / 2 + M / (4 * L) + M ^ 2 * (cmax - 1) / (8 * L) < B) :
    ∀ c ∈ Icc 0 cmax, c ≠ 1 →
      (∫ θ in Ici (1 / (1 + c)), p θ) * (1 - kink κ1 B c) / (1 - ∫ θ in Ici (1 / (1 + c)), p θ) <
        (∫ θ in Ici (1 / (1 + 1 : ℝ)), p θ) * (1 - kink κ1 B 1) /
          (1 - ∫ θ in Ici (1 / (1 + 1 : ℝ)), p θ) := by
  intro c hc hc1
  have hxm : (1 : ℝ) / (1 + cmax) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have h12 : (1 : ℝ) / (1 + 1) = 1 / 2 := by norm_num
  rw [Ici_eq hpi hp1, Ici_eq hpi hp1, h12, sub_sub_cancel, sub_sub_cancel]
  have hk1 : kink κ1 B 1 = κ1 := by unfold kink; norm_num
  rw [hk1]
  set G0 := ∫ θ in Iio (1 / 2 : ℝ), p θ with hG0
  have hIco_nonneg : ∀ a b : ℝ, 0 ≤ ∫ θ in Ico a b, p θ := fun a b =>
    setIntegral_nonneg measurableSet_Ico fun θ _ => hp0 θ
  have hG0L : L ≤ G0 := by
    have := Iio_split hpi hxm (p := p)
    have := hIco_nonneg (1 / (1 + cmax)) (1 / 2)
    rw [hG0]; linarith
  have hG0pos : 0 < G0 := by linarith
  have hGU : G0 ≤ U := hU
  rcases lt_or_gt_of_ne hc1 with hlt | hgt
  · -- below the kink
    have hkc : kink κ1 B c = κ1 * c ^ 2 := by
      unfold kink; rw [min_eq_left hlt.le, max_eq_right (by linarith)]; ring
    rw [hkc]
    have hx1 : (1 : ℝ) / 2 ≤ 1 / (1 + c) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith [hc.1])]; linarith
    have hx2 : 1 / (1 + c) ≤ (1 : ℝ) := by
      rw [div_le_one (by linarith [hc.1])]; linarith [hc.1]
    have hsplit := Iio_split hpi hx1 (p := p)
    have hlow := Ico_lower hpi hx1 (m := m) fun θ hθ => hm θ ⟨hθ.1, hθ.2.le.trans hx2⟩
    have hd : (1 - c) / 4 ≤ 1 / (1 + c) - 1 / 2 := by
      rw [div_sub_div _ _ (by linarith [hc.1]) (by norm_num), le_div_iff₀ (by nlinarith [hc.1])]
      nlinarith [hc.1]
    have hGx : G0 + m * ((1 - c) / 4) ≤ ∫ θ in Iio (1 / (1 + c)), p θ := by
      rw [hsplit]; nlinarith
    have hGx1 : ∫ θ in Iio (1 / (1 + c)), p θ ≤ 1 := by
      rw [← hp1]; exact setIntegral_le_integral hpi (Eventually.of_forall hp0)
    exact alg_lo hG0pos hGU hUh hm0 hκ1 hκ1h hκm hc.1 hlt hGx hGx1
  · -- above the kink
    have hkc : kink κ1 B c = κ1 + B * (c - 1) := by
      unfold kink; rw [min_eq_right hgt.le, max_eq_left (by linarith)]; ring
    rw [hkc]
    have hx1 : 1 / (1 + c) ≤ (1 : ℝ) / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hx0 : 1 / (1 + cmax) ≤ 1 / (1 + c) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith [hc.2]
    have hsplit := Iio_split hpi hx1 (p := p)
    have hsplit2 := Iio_split hpi hx0 (p := p)
    have hup := Ico_upper hpi hx1 (M := M) fun θ hθ => hM θ ⟨hx0.trans hθ.1, hθ.2.le⟩
    have hd : 1 / 2 - 1 / (1 + c) ≤ (c - 1) / 4 := by
      rw [div_sub_div _ _ (by norm_num) (by linarith), div_le_div_iff₀ (by nlinarith) (by norm_num)]
      nlinarith
    have hI : ∫ θ in Ico (1 / (1 + c)) (1 / 2 : ℝ), p θ ≤ M * ((c - 1) / 4) :=
      hup.trans (mul_le_mul_of_nonneg_left hd hM0)
    have hLG : L ≤ ∫ θ in Iio (1 / (1 + c)), p θ := by
      have := hIco_nonneg (1 / (1 + cmax)) (1 / (1 + c)); linarith
    exact alg_hi hL0 hLG hGU hUh hM0 hκ1 hκ1h (by linarith) (by linarith [hc.2])
      (hIco_nonneg _ _) hI hsplit hB

end

end ReputationExit.HM


/-! # The kinked cost pins the limit commitment action at `c = 1` -/

namespace ReputationExit.HM

open MeasureTheory Set Filter Topology Real

noncomputable section

lemma kink_cont (κ1 B : ℝ) : Continuous (kink κ1 B) := by
  unfold kink; fun_prop

lemma kink_zero (κ1 B : ℝ) : kink κ1 B 0 = 0 := by unfold kink; norm_num

lemma kink_one (κ1 B : ℝ) : kink κ1 B 1 = κ1 := by unfold kink; norm_num

lemma kink_strictMonoOn {κ1 B : ℝ} (hκ1 : 0 < κ1) (hB : 0 < B) :
    StrictMonoOn (kink κ1 B) (Ici 0) := by
  intro a ha b hb hab
  have ha0 : (0 : ℝ) ≤ a := ha
  unfold kink
  have h1 : min a 1 ≤ min b 1 := min_le_min_right 1 hab.le
  have h2 : max (a - 1) 0 ≤ max (b - 1) 0 := max_le_max_right 0 (by linarith)
  have h0 : 0 ≤ min a 1 := le_min ha0 zero_le_one
  have hsq : min a 1 ^ 2 ≤ min b 1 ^ 2 := pow_le_pow_left₀ h0 h1 2
  rcases le_or_gt b 1 with hb1 | hb1
  · rw [min_eq_left (hab.le.trans hb1), min_eq_left hb1]
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    have : a ^ 2 < b ^ 2 := by nlinarith
    nlinarith [mul_lt_mul_of_pos_left this hκ1]
  · have : max (a - 1) 0 < max (b - 1) 0 := by
      rw [max_eq_left (by linarith : (0 : ℝ) ≤ b - 1)]
      rcases le_or_gt a 1 with ha1 | ha1
      · rw [max_eq_right (by linarith)]; linarith
      · rw [max_eq_left (by linarith)]; linarith
    nlinarith

lemma kink_deriv_zero (κ1 B : ℝ) : HasDerivAt (kink κ1 B) 0 0 := by
  have h : HasDerivAt (fun c : ℝ => κ1 * c ^ 2) 0 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).pow 2).const_mul κ1
    simpa using this
  apply h.congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)] with c hc
  unfold kink
  rw [min_eq_left (le_of_lt hc), max_eq_right (by linarith [mem_Iio.1 hc])]
  ring

/-- **Kinked cost: the commitment actions converge to `1`.** -/
theorem kink_commitment (G : RegimeGame) {κ1 B : ℝ} (hk : G.kappa = kink κ1 B)
    (hcmax : 1 < G.cmax) (hκ1 : 0 < κ1) (hκ1h : κ1 ≤ 1 / 2) (hcost : 1 < κ1 + B * (G.cmax - 1))
    (ς1 : ℝ) (hς1 : 0 < ς1) (hA3 : ∀ ς ∈ Set.Ioo 0 ς1, G.Assumption3 ς)
    {m M U L : ℝ} (hκm : 16 * κ1 * U < m) (hm0 : 0 < m)
    (hm : ∀ θ ∈ Icc (1 / 2 : ℝ) 1, m ≤ G.p θ)
    (hM0 : 0 ≤ M) (hM : ∀ θ ∈ Icc (1 / (1 + G.cmax)) (1 / 2 : ℝ), G.p θ ≤ M)
    (hU : ∫ θ in Iio (1 / 2 : ℝ), G.p θ ≤ U) (hUh : U ≤ 1 / 2)
    (hL0 : 0 < L) (hL : L ≤ ∫ θ in Iio (1 / (1 + G.cmax)), G.p θ)
    (hB : M / 2 + M / (4 * L) + M ^ 2 * (G.cmax - 1) / (8 * L) < B) :
    G.CostStanding ∧ HasDerivAt G.kappa 0 0 ∧ G.kappa 1 < 1 ∧ G.cstarZero ⊆ {1} ∧
      ∀ ε > 0, ∃ ς0 > 0, ∀ ς ∈ Set.Ioo 0 ς0, ∀ c ∈ G.commitmentSet ς, |c - 1| < ε := by
  obtain ⟨-, -, -, hp0, -, -, -, -, hpi, hp1, -⟩ := hA3 (ς1 / 2) ⟨by linarith, by linarith⟩
  have hBpos : 0 < B := by
    have : 0 ≤ M / 2 + M / (4 * L) + M ^ 2 * (G.cmax - 1) / (8 * L) := by
      have : 0 ≤ G.cmax - 1 := by linarith
      positivity
    linarith
  have hcs : G.CostStanding := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hk]; exact (kink_cont κ1 B).continuousOn
    · rw [hk]; exact (kink_strictMonoOn hκ1 hBpos).mono fun x hx => hx.1
    · rw [hk]; exact kink_zero κ1 B
    · rw [hk]; unfold kink
      rw [min_eq_right hcmax.le, max_eq_left (by linarith)]; linarith
  refine ⟨hcs, by rw [hk]; exact kink_deriv_zero κ1 B, by rw [hk, kink_one]; linarith, ?_⟩
  have hmax := kink_unique_max hpi (fun θ => (hp0 θ).le) hp1 hcmax hκ1 hκ1h hκm hm0 hm hM0 hM hU hUh
    hL0 hL hB
  have h := ReputationExit.commitment_set_converges_unique_maximizer G hcs ς1 hς1 hA3 1
    (by rw [hk]; exact hmax) ⟨zero_le_one, hcmax.le⟩
  exact h

end

end ReputationExit.HM


open MeasureTheory Set Filter Topology ReputationExit in
theorem solution (G : RegimeGame) (κ1 B : ℝ)
    (hk : G.kappa = fun c => κ1 * min c 1 ^ 2 + B * max (c - 1) 0)
    (hcmax : 1 < G.cmax) (hκ1 : 0 < κ1) (hκ1h : κ1 ≤ 1 / 2) (hcost : 1 < κ1 + B * (G.cmax - 1))
    (ς1 : ℝ) (hς1 : 0 < ς1) (hA3 : ∀ ς ∈ Set.Ioo 0 ς1, G.Assumption3 ς)
    (m M U L : ℝ) (hκm : 16 * κ1 * U < m) (hm0 : 0 < m)
    (hm : ∀ θ ∈ Set.Icc (1 / 2 : ℝ) 1, m ≤ G.p θ)
    (hM0 : 0 ≤ M) (hM : ∀ θ ∈ Set.Icc (1 / (1 + G.cmax)) (1 / 2 : ℝ), G.p θ ≤ M)
    (hU : ∫ θ in Set.Iio (1 / 2 : ℝ), G.p θ ≤ U) (hUh : U ≤ 1 / 2)
    (hL0 : 0 < L) (hL : L ≤ ∫ θ in Set.Iio (1 / (1 + G.cmax)), G.p θ)
    (hB : M / 2 + M / (4 * L) + M ^ 2 * (G.cmax - 1) / (8 * L) < B) :
    G.CostStanding ∧ HasDerivAt G.kappa 0 0 ∧ G.kappa 1 < 1 ∧ G.cstarZero ⊆ {1} ∧
      ∀ ε > 0, ∃ ς0 > 0, ∀ ς ∈ Set.Ioo 0 ς0, ∀ c ∈ G.commitmentSet ς, |c - 1| < ε := by
  exact ReputationExit.HM.kink_commitment G hk hcmax hκ1 hκ1h hcost ς1 hς1 hA3 hκm hm0 hm hM0 hM hU hUh hL0 hL hB
