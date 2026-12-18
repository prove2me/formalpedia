-- Prove2me | solution 1 for OracleDistill.lemma_43
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:22:49.942613+00:00
-- url     : https://prove2.me/submissions/6fde4449-a37e-41fb-a085-c24ff3376dbd

import Mathlib
import Definitions.hex_84.hex_4d.Def_OracleDistill_Entropy

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

open OracleDistill
attribute [local instance] Classical.propDecidable

namespace L22

open Real

/-- The real binary relative entropy `D(l‖q)` in bits. -/
noncomputable def dq (q l : ℝ) : ℝ := l * logb 2 (l / q) + (1 - l) * logb 2 ((1 - l) / (1 - q))

lemma klB_eq (l p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) : klB l p = ((dq p l : ℝ) : EReal) := by
  unfold klB klTerm dq
  have hp0' : p ≠ 0 := hp0.ne'
  have hp1' : 1 - p ≠ 0 := by linarith
  by_cases h0 : l = 0
  · subst h0; simp [hp1']
  · by_cases h1 : 1 - l = 0
    · rw [if_neg h0, if_neg hp0', if_pos h1, h1]
      simp
    · rw [if_neg h0, if_neg hp0', if_neg h1, if_neg hp1']
      rfl

/-- `D(l‖q) ln 2 = l ln l + (1-l) ln(1-l) − l ln q − (1-l) ln(1-q)` on `[0,1]`. -/
lemma dq_eq (q l : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    dq q l = (l * log l + (1 - l) * log (1 - l) - l * log q - (1 - l) * log (1 - q)) / log 2 := by
  unfold dq logb
  by_cases h0 : l = 0
  · subst h0; simp
  by_cases h1 : 1 - l = 0
  · rw [h1]; simp
    have : l = 1 := by linarith
    subst this; simp
  rw [log_div h0 hq0.ne', log_div h1 (by linarith)]
  ring

lemma dq_self (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) : dq q q = 0 := by
  unfold dq
  rw [div_self hq0.ne', div_self (by linarith : (1 - q) ≠ 0)]
  simp

lemma dq_nonneg (q l : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    0 ≤ dq q l := by
  rw [dq_eq q l hq0 hq1]
  apply div_nonneg _ (log_nonneg (by norm_num))
  -- `l log(q/l) + (1-l) log((1-q)/(1-l)) ≤ 0`
  have h1 : l * log l - l * log q ≥ l - q := by
    rcases eq_or_lt_of_le hl0 with h | h
    · subst h; simp; linarith
    · have := log_le_sub_one_of_pos (div_pos hq0 h)
      rw [log_div hq0.ne' h.ne'] at this
      have := mul_le_mul_of_nonneg_left this h.le
      have e : l * (q / l - 1) = q - l := by field_simp
      nlinarith
  have h2 : (1 - l) * log (1 - l) - (1 - l) * log (1 - q) ≥ (1 - l) - (1 - q) := by
    rcases eq_or_lt_of_le (by linarith : (0 : ℝ) ≤ 1 - l) with h | h
    · rw [← h]; simp; linarith
    · have := log_le_sub_one_of_pos (div_pos (by linarith : (0 : ℝ) < 1 - q) h)
      rw [log_div (by linarith) h.ne'] at this
      have := mul_le_mul_of_nonneg_left this h.le
      have e : (1 - l) * ((1 - q) / (1 - l) - 1) = (1 - q) - (1 - l) := by field_simp
      nlinarith
  nlinarith

/-- Convexity of `D(·‖q)` on `[0,1]`. -/
lemma dq_convex (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    ConvexOn ℝ (Set.Icc 0 1) (dq q) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hc := Real.convexOn_mul_log.2
  have h1 := hc (Set.mem_Ici.mpr hx.1) (Set.mem_Ici.mpr hy.1) ha hb hab
  have h2 := hc (Set.mem_Ici.mpr (by linarith [hx.2] : (0 : ℝ) ≤ 1 - x))
    (Set.mem_Ici.mpr (by linarith [hy.2] : (0 : ℝ) ≤ 1 - y)) ha hb hab
  simp only [smul_eq_mul] at h1 h2 ⊢
  have e : a * (1 - x) + b * (1 - y) = 1 - (a * x + b * y) := by
    have : b = 1 - a := by linarith
    subst this; ring
  rw [e] at h2
  rw [dq_eq q _ hq0 hq1, dq_eq q _ hq0 hq1, dq_eq q _ hq0 hq1]
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  rw [mul_div_assoc', mul_div_assoc', ← add_div, div_le_div_iff_of_pos_right hl2]
  have : b = 1 - a := by linarith
  subst this
  nlinarith

/-- `D(·‖q)` is nondecreasing on `[q, 1]`. -/
lemma dq_mono_right (q l l' : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (hql : q ≤ l) (hll : l ≤ l')
    (hl1 : l' ≤ 1) : dq q l ≤ dq q l' := by
  rcases eq_or_lt_of_le (hql.trans hll) with h | h
  · have : l = l' := by linarith
    rw [this]
  · set θ := (l' - l) / (l' - q) with hθ
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
    have hθ1 : θ ≤ 1 := by rw [hθ, div_le_one (by linarith)]; linarith
    have hl : l = θ * q + (1 - θ) * l' := by rw [hθ]; field_simp; ring
    have hconv := (dq_convex q hq0 hq1).2 (⟨hq0.le, hq1.le⟩ : q ∈ Set.Icc (0 : ℝ) 1)
      (⟨by linarith, hl1⟩ : l' ∈ Set.Icc (0 : ℝ) 1) hθ0 (by linarith : (0 : ℝ) ≤ 1 - θ)
      (by ring)
    simp only [smul_eq_mul] at hconv
    rw [← hl, dq_self q hq0 hq1] at hconv
    have := dq_nonneg q l' hq0 hq1 (by linarith) hl1
    nlinarith

/-- `D(·‖q)` is nonincreasing on `[0, q]`. -/
lemma dq_mono_left (q l l' : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (hl0 : 0 ≤ l) (hll : l ≤ l')
    (hlq : l' ≤ q) : dq q l' ≤ dq q l := by
  rcases eq_or_lt_of_le (hll.trans hlq) with h | h
  · have : l = l' := by linarith
    rw [this]
  · set θ := (l' - l) / (q - l) with hθ
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
    have hθ1 : θ ≤ 1 := by rw [hθ, div_le_one (by linarith)]; linarith
    have hl : l' = θ * q + (1 - θ) * l := by rw [hθ]; field_simp; ring
    have hconv := (dq_convex q hq0 hq1).2 (⟨hq0.le, hq1.le⟩ : q ∈ Set.Icc (0 : ℝ) 1)
      (⟨hl0, by linarith⟩ : l ∈ Set.Icc (0 : ℝ) 1) hθ0 (by linarith : (0 : ℝ) ≤ 1 - θ)
      (by ring)
    simp only [smul_eq_mul] at hconv
    rw [← hl, dq_self q hq0 hq1] at hconv
    have := dq_nonneg q l hq0 hq1 hl0 (by linarith)
    nlinarith

section
variable (p : ℝ)

/-- `g(l) = D(l‖p) − H̄(l)`. -/
noncomputable def g (l : ℝ) : ℝ := dq p l - Hbar l

/-- The minimizer `λ* = √p/(√p + √(1−p))`. -/
noncomputable def ls : ℝ := Real.sqrt p / (Real.sqrt p + Real.sqrt (1 - p))

/-- `s = √p + √(1−p)`. -/
noncomputable def sp : ℝ := Real.sqrt p + Real.sqrt (1 - p)

end

lemma sp_pos {p : ℝ} (hp0 : 0 < p) : 0 < sp p := by
  unfold sp; have := Real.sqrt_pos.mpr hp0; positivity

lemma ls_props {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    0 < ls p ∧ ls p ≤ 1 / 2 ∧ 1 - ls p = Real.sqrt (1 - p) / sp p := by
  have h1 := Real.sqrt_pos.mpr hp0
  have h2 : 0 < Real.sqrt (1 - p) := Real.sqrt_pos.mpr (by linarith)
  have hs := sp_pos hp0
  refine ⟨div_pos h1 hs, ?_, ?_⟩
  · unfold ls
    rw [div_le_iff₀ (by positivity)]
    have : Real.sqrt p ≤ Real.sqrt (1 - p) := Real.sqrt_le_sqrt (by linarith)
    linarith
  · have hs' : 0 < Real.sqrt p + Real.sqrt (1 - p) := by positivity
    unfold ls sp
    field_simp
    ring

lemma g_low {p l : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (hl0 : 0 ≤ l) (hl1 : l ≤ 1 / 2) :
    g p l = 2 * dq (ls p) l - 2 * logb 2 (sp p) := by
  obtain ⟨hls0, hls1, hls2⟩ := ls_props hp0 hp1
  have hs := sp_pos hp0
  have h1 := Real.sqrt_pos.mpr hp0
  have h2 : 0 < Real.sqrt (1 - p) := Real.sqrt_pos.mpr (by linarith)
  unfold g Hbar H2
  rw [min_eq_left hl1, dq_eq p l hp0 (by linarith), dq_eq (ls p) l hls0 (by linarith)]
  unfold logb Real.binEntropy
  rw [Real.log_inv, Real.log_inv]
  have hlogp : log p = 2 * log (ls p) + 2 * log (sp p) := by
    have : ls p * sp p = Real.sqrt p := by
      have hs' : 0 < Real.sqrt p + Real.sqrt (1 - p) := by positivity
      unfold ls sp; field_simp
    rw [← mul_add, ← Real.log_mul hls0.ne' hs.ne', this, Real.log_sqrt hp0.le]
    ring
  have hlogq : log (1 - p) = 2 * log (1 - ls p) + 2 * log (sp p) := by
    have : (1 - ls p) * sp p = Real.sqrt (1 - p) := by rw [hls2]; field_simp
    rw [← mul_add, ← Real.log_mul (by linarith) hs.ne', this, Real.log_sqrt (by linarith)]
    ring
  rw [hlogp, hlogq]
  field_simp
  ring

lemma g_high {p l : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (hl : 1 / 2 ≤ l) :
    g p l = dq p l - 1 := by
  unfold g Hbar H2
  rw [min_eq_right hl]
  have : Real.binEntropy (1 / 2) = Real.log 2 := by
    rw [one_div]; exact Real.binEntropy_two_inv
  rw [this, div_self (Real.log_pos (by norm_num)).ne']

lemma g_ls {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    g p (ls p) = -Real.logb 2 (1 + 2 * Real.sqrt (p * (1 - p))) := by
  obtain ⟨hls0, hls1, hls2⟩ := ls_props hp0 hp1
  rw [g_low hp0 hp1 hls0.le hls1, dq_self _ hls0 (by linarith), mul_zero, zero_sub]
  have hs := sp_pos hp0
  have e : sp p ^ 2 = 1 + 2 * Real.sqrt (p * (1 - p)) := by
    unfold sp
    rw [add_sq, Real.sq_sqrt hp0.le, Real.sq_sqrt (by linarith), Real.sqrt_mul hp0.le]
    ring
  rw [← e, Real.logb_pow]
  push_cast
  ring

/-- `g` is nonincreasing on `[0, λ*]`. -/
lemma g_dec {p l l' : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (hl0 : 0 ≤ l) (hll : l ≤ l')
    (hl' : l' ≤ ls p) : g p l' ≤ g p l := by
  obtain ⟨hls0, hls1, hls2⟩ := ls_props hp0 hp1
  rw [g_low hp0 hp1 hl0 (by linarith), g_low hp0 hp1 (by linarith) (by linarith)]
  have := dq_mono_left (ls p) l l' hls0 (by linarith) hl0 hll hl'
  linarith

/-- `g` is nondecreasing on `[λ*, 1]`. -/
lemma g_inc {p l l' : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (hl : ls p ≤ l) (hll : l ≤ l')
    (hl' : l' ≤ 1) : g p l ≤ g p l' := by
  obtain ⟨hls0, hls1, hls2⟩ := ls_props hp0 hp1
  have lowpart : ∀ a b : ℝ, ls p ≤ a → a ≤ b → b ≤ 1 / 2 → g p a ≤ g p b := by
    intro a b ha hab hb
    rw [g_low hp0 hp1 (by linarith) (by linarith), g_low hp0 hp1 (by linarith) hb]
    have := dq_mono_right (ls p) a b hls0 (by linarith) ha hab (by linarith)
    linarith
  have highpart : ∀ a b : ℝ, 1 / 2 ≤ a → a ≤ b → b ≤ 1 → g p a ≤ g p b := by
    intro a b ha hab hb
    rw [g_high hp0 hp1 ha, g_high hp0 hp1 (by linarith)]
    have := dq_mono_right p a b hp0 (by linarith) (by linarith) hab hb
    linarith
  by_cases h1 : l' ≤ 1 / 2
  · exact lowpart l l' hl hll h1
  · by_cases h2 : 1 / 2 ≤ l
    · exact highpart l l' h2 hll hl'
    · push_neg at h1 h2
      exact (lowpart l (1 / 2) hl h2.le le_rfl).trans (highpart (1 / 2) l' le_rfl h1.le hl')

lemma cond_iff {p l : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    p ≤ l ^ 2 / (l ^ 2 + (1 - l) ^ 2) ↔ ls p ≤ l := by
  have hs := sp_pos hp0
  have h1 := Real.sqrt_pos.mpr hp0
  have h2 : 0 < Real.sqrt (1 - p) := Real.sqrt_pos.mpr (by linarith)
  have hden : 0 < l ^ 2 + (1 - l) ^ 2 := by nlinarith
  rw [le_div_iff₀ hden]
  unfold ls
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < Real.sqrt p + Real.sqrt (1 - p))]
  -- `√p (1-l) ≤ l √(1-p)` iff squares
  have key : Real.sqrt p * (1 - l) ≤ l * Real.sqrt (1 - p) ↔
      p * (1 - l) ^ 2 ≤ l ^ 2 * (1 - p) := by
    have ha : 0 ≤ Real.sqrt p * (1 - l) := mul_nonneg h1.le (by linarith)
    have hb : 0 ≤ l * Real.sqrt (1 - p) := mul_nonneg hl0 h2.le
    rw [← pow_le_pow_iff_left₀ ha hb two_ne_zero, mul_pow, mul_pow, Real.sq_sqrt hp0.le,
      Real.sq_sqrt (by linarith)]
  constructor
  · intro h
    have : p * (1 - l) ^ 2 ≤ l ^ 2 * (1 - p) := by nlinarith
    have := key.mpr this
    nlinarith
  · intro h
    have : Real.sqrt p * (1 - l) ≤ l * Real.sqrt (1 - p) := by nlinarith
    have := key.mp this
    nlinarith

lemma cond_iff2 {p l : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    l ^ 2 / (l ^ 2 + (1 - l) ^ 2) ≤ p ↔ l ≤ ls p := by
  have h1 := Real.sqrt_pos.mpr hp0
  have h2 : 0 < Real.sqrt (1 - p) := Real.sqrt_pos.mpr (by linarith)
  have hden : 0 < l ^ 2 + (1 - l) ^ 2 := by nlinarith
  rw [div_le_iff₀ hden]
  unfold ls
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < Real.sqrt p + Real.sqrt (1 - p))]
  have key : l * Real.sqrt (1 - p) ≤ Real.sqrt p * (1 - l) ↔
      l ^ 2 * (1 - p) ≤ p * (1 - l) ^ 2 := by
    have ha : 0 ≤ Real.sqrt p * (1 - l) := mul_nonneg h1.le (by linarith)
    have hb : 0 ≤ l * Real.sqrt (1 - p) := mul_nonneg hl0 h2.le
    rw [← pow_le_pow_iff_left₀ hb ha two_ne_zero, mul_pow, mul_pow, Real.sq_sqrt hp0.le,
      Real.sq_sqrt (by linarith)]
  constructor
  · intro h
    have : l ^ 2 * (1 - p) ≤ p * (1 - l) ^ 2 := by nlinarith
    have := key.mpr this
    nlinarith
  · intro h
    have : l * Real.sqrt (1 - p) ≤ Real.sqrt p * (1 - l) := by nlinarith
    have := key.mp this
    nlinarith

end L22

namespace L23

open Real L22

/-- The minimizer `λ_min(p)` of Lemma 22. -/
noncomputable def lmin (l₁ l₂ p : ℝ) : ℝ := min (max (ls p) l₁) l₂

/-- The minimum `E(p)` as a real number. -/
noncomputable def Er (l₁ l₂ p : ℝ) : ℝ := g p (lmin l₁ l₂ p)

lemma lmin_mem {l₁ l₂ p : ℝ} (h12 : l₁ ≤ l₂) : lmin l₁ l₂ p ∈ Set.Icc l₁ l₂ :=
  ⟨le_min (le_max_right _ _) h12, min_le_right _ _⟩

lemma lmin_min {l₁ l₂ p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (h0 : 0 ≤ l₁) (h12 : l₁ ≤ l₂)
    (h1 : l₂ ≤ 1) : ∀ l ∈ Set.Icc l₁ l₂, g p (lmin l₁ l₂ p) ≤ g p l := by
  intro l hl
  have hlmin : lmin l₁ l₂ p = min (max (ls p) l₁) l₂ := rfl
  by_cases hA : ls p ≤ l₁
  · have : lmin l₁ l₂ p = l₁ := by rw [hlmin, max_eq_right hA, min_eq_left h12]
    rw [this]; exact g_inc hp0 hp1 hA hl.1 (hl.2.trans h1)
  · push_neg at hA
    by_cases hB : l₂ ≤ ls p
    · have : lmin l₁ l₂ p = l₂ := by rw [hlmin, max_eq_left hA.le, min_eq_right hB]
      rw [this]; exact g_dec hp0 hp1 (h0.trans hl.1) hl.2 hB
    · push_neg at hB
      have : lmin l₁ l₂ p = ls p := by rw [hlmin, max_eq_left hA.le, min_eq_left hB.le]
      rw [this]
      by_cases hl' : l ≤ ls p
      · exact g_dec hp0 hp1 (h0.trans hl.1) hl' le_rfl
      · push_neg at hl'
        exact g_inc hp0 hp1 le_rfl hl'.le (hl.2.trans h1)

lemma G_eq {l p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    klB l p - ((Hbar l : ℝ) : EReal) = ((g p l : ℝ) : EReal) := by
  rw [klB_eq l p hp0 hp1]
  unfold g
  rw [EReal.coe_sub]

lemma E_eq {l₁ l₂ p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (h0 : 0 ≤ l₁) (h12 : l₁ ≤ l₂)
    (h1 : l₂ ≤ 1) :
    (⨅ l ∈ Set.Icc l₁ l₂, (klB l p - ((Hbar l : ℝ) : EReal))) = ((Er l₁ l₂ p : ℝ) : EReal) := by
  have hp1' : p < 1 := by linarith
  apply le_antisymm
  · have := iInf₂_le (f := fun l (_ : l ∈ Set.Icc l₁ l₂) => klB l p - ((Hbar l : ℝ) : EReal))
      (lmin l₁ l₂ p) (lmin_mem h12)
    rw [G_eq hp0 hp1'] at this
    exact this
  · apply le_iInf₂
    intro l hl
    rw [G_eq hp0 hp1']
    exact EReal.coe_le_coe_iff.mpr (lmin_min hp0 hp1 h0 h12 h1 l hl)

/-- The upper bound `E(p) ≤ g_p(l)` for every `l` of the interval. -/
lemma Er_le {l₁ l₂ p l : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (h0 : 0 ≤ l₁) (h12 : l₁ ≤ l₂)
    (h1 : l₂ ≤ 1) (hl : l ∈ Set.Icc l₁ l₂) : Er l₁ l₂ p ≤ g p l :=
  lmin_min hp0 hp1 h0 h12 h1 l hl

end L23

namespace L43

open L22 L23

lemma H2_cont : Continuous H2 := by
  unfold H2; exact Real.binEntropy_continuous.div_const _

lemma H2_zero : H2 0 = 0 := by unfold H2; simp

lemma H2_strictMono {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1 / 2) : H2 x < H2 y := by
  unfold H2
  apply div_lt_div_of_pos_right _ (Real.log_pos (by norm_num))
  exact Real.binEntropy_strictMonoOn ⟨hx, by linarith⟩ ⟨by linarith, by linarith⟩ hxy

lemma H2_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ H2 x := by
  unfold H2
  exact div_nonneg (Real.binEntropy_nonneg hx0 hx1) (Real.log_pos (by norm_num)).le

lemma thr_ge (α αseq h B ν p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) (3 / 4))
    (hb : BelowThr α αseq h B ν p) : p ≤ thr α αseq h B ν :=
  le_csSup ⟨3 / 4, fun q hq => hq.1.2.le⟩ ⟨hp, hb⟩

/-- From `p < thr` we get a point of the defining set above `p`. -/
lemma exists_above (α αseq h B ν p : ℝ) (hp0 : 0 ≤ p) (hp : p < thr α αseq h B ν) :
    ∃ p' ∈ Set.Ioo (0 : ℝ) (3 / 4), BelowThr α αseq h B ν p' ∧ p < p' := by
  unfold thr at hp
  by_cases hne : {p : ℝ | p ∈ Set.Ioo 0 (3 / 4) ∧ BelowThr α αseq h B ν p}.Nonempty
  · obtain ⟨p', ⟨hp'1, hp'2⟩, hp'3⟩ := exists_lt_of_lt_csSup hne hp
    exact ⟨p', hp'1, hp'2, hp'3⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty] at hp
    linarith

lemma g_cont (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) : Continuous (g q) := by
  have h1 : (g q) = fun l => (l * Real.log l + (1 - l) * Real.log (1 - l) - l * Real.log q -
      (1 - l) * Real.log (1 - q)) / Real.log 2 - H2 (min l (1 / 2)) := by
    funext l
    unfold g Hbar
    rw [dq_eq q l hq0 hq1]
  rw [h1]
  apply Continuous.sub
  · apply Continuous.div_const
    have c1 : Continuous fun l : ℝ => l * Real.log l := Real.continuous_mul_log
    have c2 : Continuous fun l : ℝ => (1 - l) * Real.log (1 - l) :=
      Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
    exact ((c1.add c2).sub (continuous_id.mul continuous_const)).sub
      ((continuous_const.sub continuous_id).mul continuous_const)
  · exact H2_cont.comp (continuous_id.min continuous_const)

lemma dq_cont_left (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) : Continuous (fun l => dq q l) := by
  have h1 : (fun l => dq q l) = fun l => (l * Real.log l + (1 - l) * Real.log (1 - l) -
      l * Real.log q - (1 - l) * Real.log (1 - q)) / Real.log 2 := by
    funext l; rw [dq_eq q l hq0 hq1]
  rw [h1]
  apply Continuous.div_const
  have c1 : Continuous fun l : ℝ => l * Real.log l := Real.continuous_mul_log
  have c2 : Continuous fun l : ℝ => (1 - l) * Real.log (1 - l) :=
    Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
  exact ((c1.add c2).sub (continuous_id.mul continuous_const)).sub
    ((continuous_const.sub continuous_id).mul continuous_const)

lemma ereal_min_coe (x y : ℝ) : min (x : EReal) (y : EReal) = ((min x y : ℝ) : EReal) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (EReal.coe_le_coe_iff.mpr h)]
  · rw [min_eq_right h, min_eq_right (EReal.coe_le_coe_iff.mpr h)]

/-- (C40) as a real inequality. -/
lemma below_iff {α αseq h B ν p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) (3 / 4)) (hα0 : 0 ≤ α)
    (hαs : α ≤ αseq) (hαs1 : αseq ≤ 1) :
    BelowThr α αseq h B ν p ↔ peffOf p ≤ αseq ∧
      h + ν < min (B + Er α αseq (peffOf p)) (dq (peffOf p) αseq) := by
  have hq0 : 0 < peffOf p := by unfold peffOf; nlinarith [hp.1, hp.2]
  have hq1 : peffOf p < 1 / 2 := by unfold peffOf; nlinarith [hp.1, hp.2, sq_nonneg (4 * p / 3 - 1)]
  unfold BelowThr E0
  rw [E_eq hq0 hq1.le hα0 hαs hαs1, klB_eq αseq _ hq0 (by linarith), ← EReal.coe_add,
    ereal_min_coe, EReal.coe_lt_coe_iff]

/-- Left continuity of `α ↦ sup{α ∈ S : f(α) ≤ γ}` in the form needed below. -/
lemma alpha_approx (f : ℝ → ℝ) (a0 : ℝ) (S : ℝ → Set ℝ)
    (hS : ∀ γ, S γ = {α : ℝ | α ∈ Set.Ioo 0 a0 ∧ f α ≤ γ} ∨ S γ = {α : ℝ | α ∈ Set.Ioc 0 a0 ∧ f α ≤ γ})
    (hf : StrictMonoOn f (Set.Icc 0 a0)) (hf0 : ∀ α ∈ Set.Icc 0 a0, 0 ≤ f α)
    (γ₀ : ℝ) (hγ₀ : 0 < γ₀) (hne : (S γ₀).Nonempty) (hbdd : ∀ γ, BddAbove (S γ))
    (hmono : ∀ γ γ', γ ≤ γ' → S γ ⊆ S γ')
    (hmem : ∀ γ α, α ∈ Set.Ioo 0 a0 → f α ≤ γ → α ∈ S γ)
    (hsub : ∀ γ α, α ∈ S γ → α ∈ Set.Ioc 0 a0 ∧ f α ≤ γ)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ γ ∈ Set.Ioo 0 γ₀, sSup (S γ₀) - δ < sSup (S γ) ∧ sSup (S γ) ≤ sSup (S γ₀) ∧
      0 < sSup (S γ) := by
  set α₀ := sSup (S γ₀) with hα₀
  obtain ⟨x, hx⟩ := hne
  have hx' := hsub γ₀ x hx
  have hα₀pos : 0 < α₀ := lt_of_lt_of_le hx'.1.1 (le_csSup (hbdd γ₀) hx)
  set α₁ := max (α₀ - δ / 2) (α₀ / 2) with hα₁
  have hα₁lt : α₁ < α₀ := max_lt (by linarith) (by linarith)
  have hα₁pos : 0 < α₁ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  obtain ⟨α₂, hα₂S, hα₂⟩ := exists_lt_of_lt_csSup ⟨x, hx⟩ hα₁lt
  have hα₂' := hsub γ₀ α₂ hα₂S
  have hfα₁ : f α₁ < γ₀ := by
    have := hf ⟨hα₁pos.le, by linarith [hα₂'.1.2]⟩ ⟨hα₂'.1.1.le, hα₂'.1.2⟩ hα₂
    linarith [hα₂'.2]
  set γ := (f α₁ + γ₀) / 2 with hγ
  have hfα₁0 : 0 ≤ f α₁ := hf0 α₁ ⟨hα₁pos.le, by linarith [hα₂'.1.2]⟩
  have hγmem : γ ∈ Set.Ioo 0 γ₀ := ⟨by rw [hγ]; linarith, by rw [hγ]; linarith⟩
  have hα₁S : α₁ ∈ S γ := hmem γ α₁ ⟨hα₁pos, by linarith [hα₂'.1.2]⟩ (by rw [hγ]; linarith)
  have hle1 : α₁ ≤ sSup (S γ) := le_csSup (hbdd γ) hα₁S
  have hle2 : sSup (S γ) ≤ α₀ :=
    csSup_le_csSup (hbdd γ₀) ⟨α₁, hα₁S⟩ (hmono γ γ₀ hγmem.2.le)
  refine ⟨γ, hγmem, ?_, hle2, by linarith⟩
  have : α₀ - δ < α₁ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  linarith

end L43

/-- **Lemma 43** (Constant error rate stays below the threshold at a smaller overhead exponent;
arXiv:2609.31596v1, Lemma 43, p. 92). For any constant overhead exponent `γ₀ ∈ (0, 1)`, any decay
rate `ν ∈ [0, ∞)`, and any constant error rate `p < p_th(γ₀, ν)`, there is a constant overhead
exponent `γ ∈ (0, γ₀)` with `p < p_th(γ, ν)`. (`p ≥ 0`.) -/
theorem solution (γ₀ : ℝ) (h0 : 0 < γ₀) (h1 : γ₀ < 1) (ν : ℝ) (hν : 0 ≤ ν) (p : ℝ) (hp0 : 0 ≤ p)
    (hp : p < pth γ₀ ν) : ∃ γ ∈ Set.Ioo 0 γ₀, p < pth γ ν := by
  unfold pth at hp ⊢
  rcases lt_max_iff.mp hp with h3 | h2
  · -- the first branch `p^{(3)}_th(α^{(3)}, 1/2 − α^{(3)}, ν)`
    unfold p3th at h3
    set S : ℝ → Set ℝ := fun γ => {α : ℝ | α ∈ Set.Ioc 0 (4 / 25) ∧ H2 α + 2 * α ≤ γ} with hS
    have hbdd : ∀ γ, BddAbove (S γ) := fun γ => ⟨4 / 25, fun x hx => hx.1.2⟩
    have hα3 : ∀ γ, alpha3 γ = sSup (S γ) := fun γ => rfl
    have hrange : ∀ γ, 0 ≤ alpha3 γ ∧ alpha3 γ ≤ 4 / 25 := by
      intro γ
      rw [hα3]
      by_cases hne : (S γ).Nonempty
      · obtain ⟨x, hx⟩ := hne
        exact ⟨le_trans hx.1.1.le (le_csSup (hbdd γ) hx), csSup_le ⟨x, hx⟩ (fun y hy => hy.1.2)⟩
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]; norm_num
    obtain ⟨p', hp'mem, hbel, hpp'⟩ := L43.exists_above _ _ _ _ _ p hp0 h3
    set α₀ := alpha3 γ₀ with hα₀
    obtain ⟨hα₀0, hα₀1⟩ := hrange γ₀
    rw [L43.below_iff hp'mem hα₀0 (by linarith) (by linarith)] at hbel
    obtain ⟨hq, hmargin⟩ := hbel
    set q := peffOf p' with hqdef
    have hq0 : 0 < q := by rw [hqdef]; unfold peffOf; nlinarith [hp'mem.1, hp'mem.2]
    have hq1 : q < 1 / 2 := by
      rw [hqdef]; unfold peffOf; nlinarith [hp'mem.1, hp'mem.2, sq_nonneg (4 * p' / 3 - 1)]
    set Φ : ℝ → ℝ := fun α => min (6 * α + α ^ 2 + H2 (2 * α) + L23.Er α (1 / 2 - α) q)
      (L22.dq q (1 / 2 - α)) - (H2 α + 2 * α + ν) with hΦ
    have hΦc : Continuous Φ := by
      have hEr : Continuous fun α => L23.Er α (1 / 2 - α) q := by
        have : (fun α => L23.Er α (1 / 2 - α) q) =
            fun α => L22.g q (min (max (L22.ls q) α) (1 / 2 - α)) := rfl
        rw [this]
        exact (L43.g_cont q hq0 (by linarith)).comp
          ((continuous_const.max continuous_id).min (continuous_const.sub continuous_id))
      have hD : Continuous fun α => L22.dq q (1 / 2 - α) :=
        (L43.dq_cont_left q hq0 (by linarith)).comp (continuous_const.sub continuous_id)
      have hH : Continuous fun α : ℝ => H2 (2 * α) := L43.H2_cont.comp (continuous_const.mul continuous_id)
      exact ((((continuous_const.mul continuous_id).add (continuous_id.pow 2)).add hH |>.add hEr).min
        hD).sub ((L43.H2_cont.add (continuous_const.mul continuous_id)).add continuous_const)
    have hΦ0 : 0 < Φ α₀ := by simp only [hΦ]; linarith
    have hev := (hΦc.tendsto α₀).eventually (lt_mem_nhds hΦ0)
    obtain ⟨δ, hδ, hδball⟩ := Metric.eventually_nhds_iff.mp hev
    by_cases hne : (S γ₀).Nonempty
    · have hfmono : StrictMonoOn (fun α => H2 α + 2 * α) (Set.Icc 0 (4 / 25)) := by
        intro x hx y hy hxy
        have := L43.H2_strictMono hx.1 hxy (by linarith [hy.2])
        simp only; linarith
      have hf0 : ∀ α ∈ Set.Icc (0 : ℝ) (4 / 25), 0 ≤ H2 α + 2 * α := by
        intro α hα; have := L43.H2_nonneg hα.1 (by linarith [hα.2]); linarith [hα.1]
      obtain ⟨γ, hγ, hlo, hhi, hpos⟩ := L43.alpha_approx (fun α => H2 α + 2 * α) (4 / 25) S
        (fun γ => Or.inr rfl) hfmono hf0 γ₀ h0 hne hbdd
        (fun γ γ' hγγ' x hx => ⟨hx.1, le_trans hx.2 hγγ'⟩)
        (fun γ α hα hfα => ⟨⟨hα.1, hα.2.le⟩, hfα⟩) (fun γ α hα => hα) δ hδ
      refine ⟨γ, hγ, ?_⟩
      apply lt_max_of_lt_left
      unfold p3th
      set α := alpha3 γ with hαdef
      have hαle : α ≤ α₀ := by rw [hαdef, hα₀, hα3, hα3]; exact hhi
      have hαgt : α₀ - δ < α := by rw [hαdef, hα₀, hα3, hα3]; exact hlo
      obtain ⟨hα0, hα1⟩ := hrange γ
      have hΦα : 0 < Φ α := by
        apply hδball
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith
      have hbelα : BelowThr α (1 / 2 - α) (H2 α + 2 * α) (6 * α + α ^ 2 + H2 (2 * α)) ν p' := by
        rw [L43.below_iff hp'mem hα0 (by linarith) (by linarith)]
        refine ⟨by rw [← hqdef]; linarith, ?_⟩
        rw [← hqdef]
        simp only [hΦ] at hΦα
        linarith
      exact lt_of_lt_of_le hpp' (L43.thr_ge _ _ _ _ _ p' hp'mem hbelα)
    · -- empty set: `α^{(3)}` is `0` on `(0, γ₀]`
      have hγ : γ₀ / 2 ∈ Set.Ioo 0 γ₀ := ⟨by linarith, by linarith⟩
      refine ⟨γ₀ / 2, hγ, ?_⟩
      apply lt_max_of_lt_left
      have hemp : S γ₀ = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      have hemp2 : S (γ₀ / 2) = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro x hx
        have : x ∈ S γ₀ := ⟨hx.1, le_trans hx.2 (by linarith)⟩
        rw [hemp] at this; exact this
      have : alpha3 (γ₀ / 2) = alpha3 γ₀ := by rw [hα3, hα3, hemp, hemp2]
      unfold p3th
      rw [this]
      exact h3
  · -- the second branch `p^{(2)}_th(α^{(2)}, 1, ν)`
    unfold p2th at h2
    set S : ℝ → Set ℝ := fun γ => {α : ℝ | α ∈ Set.Ioo 0 (1 / 4) ∧ H2 (2 * α) ≤ γ} with hS
    have hbdd : ∀ γ, BddAbove (S γ) := fun γ => ⟨1 / 4, fun x hx => hx.1.2.le⟩
    have hα2 : ∀ γ, alpha2 γ = sSup (S γ) := fun γ => rfl
    have hrange : ∀ γ, 0 ≤ alpha2 γ ∧ alpha2 γ ≤ 1 / 4 := by
      intro γ
      rw [hα2]
      by_cases hne : (S γ).Nonempty
      · obtain ⟨x, hx⟩ := hne
        exact ⟨le_trans hx.1.1.le (le_csSup (hbdd γ) hx), csSup_le ⟨x, hx⟩ (fun y hy => hy.1.2.le)⟩
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]; norm_num
    obtain ⟨p', hp'mem, hbel, hpp'⟩ := L43.exists_above _ _ _ _ _ p hp0 h2
    set α₀ := alpha2 γ₀ with hα₀
    obtain ⟨hα₀0, hα₀1⟩ := hrange γ₀
    rw [L43.below_iff hp'mem hα₀0 (by linarith) le_rfl] at hbel
    obtain ⟨hq, hmargin⟩ := hbel
    set q := peffOf p' with hqdef
    have hq0 : 0 < q := by rw [hqdef]; unfold peffOf; nlinarith [hp'mem.1, hp'mem.2]
    have hq1 : q < 1 / 2 := by
      rw [hqdef]; unfold peffOf; nlinarith [hp'mem.1, hp'mem.2, sq_nonneg (4 * p' / 3 - 1)]
    set Φ : ℝ → ℝ := fun α => min (2 * H2 (2 * α) + L23.Er α 1 q) (L22.dq q 1) - (H2 (2 * α) + ν)
      with hΦ
    have hΦc : Continuous Φ := by
      have hEr : Continuous fun α => L23.Er α 1 q := by
        have : (fun α => L23.Er α 1 q) = fun α => L22.g q (min (max (L22.ls q) α) 1) := rfl
        rw [this]
        exact (L43.g_cont q hq0 (by linarith)).comp
          ((continuous_const.max continuous_id).min continuous_const)
      have hH : Continuous fun α : ℝ => H2 (2 * α) := L43.H2_cont.comp (continuous_const.mul continuous_id)
      exact (((continuous_const.mul hH).add hEr).min continuous_const).sub (hH.add continuous_const)
    have hΦ0 : 0 < Φ α₀ := by simp only [hΦ]; linarith
    have hev := (hΦc.tendsto α₀).eventually (lt_mem_nhds hΦ0)
    obtain ⟨δ, hδ, hδball⟩ := Metric.eventually_nhds_iff.mp hev
    by_cases hne : (S γ₀).Nonempty
    · have hfmono : StrictMonoOn (fun α => H2 (2 * α)) (Set.Icc 0 (1 / 4)) := by
        intro x hx y hy hxy
        exact L43.H2_strictMono (by linarith [hx.1]) (by linarith) (by linarith [hy.2])
      have hf0 : ∀ α ∈ Set.Icc (0 : ℝ) (1 / 4), 0 ≤ H2 (2 * α) := by
        intro α hα; exact L43.H2_nonneg (by linarith [hα.1]) (by linarith [hα.2])
      obtain ⟨γ, hγ, hlo, hhi, hpos⟩ := L43.alpha_approx (fun α => H2 (2 * α)) (1 / 4) S
        (fun γ => Or.inl rfl) hfmono hf0 γ₀ h0 hne hbdd
        (fun γ γ' hγγ' x hx => ⟨hx.1, le_trans hx.2 hγγ'⟩)
        (fun γ α hα hfα => ⟨hα, hfα⟩) (fun γ α hα => ⟨⟨hα.1.1, hα.1.2.le⟩, hα.2⟩) δ hδ
      refine ⟨γ, hγ, ?_⟩
      apply lt_max_of_lt_right
      unfold p2th
      set α := alpha2 γ with hαdef
      have hαle : α ≤ α₀ := by rw [hαdef, hα₀, hα2, hα2]; exact hhi
      have hαgt : α₀ - δ < α := by rw [hαdef, hα₀, hα2, hα2]; exact hlo
      obtain ⟨hα0, hα1⟩ := hrange γ
      have hΦα : 0 < Φ α := by
        apply hδball
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith
      have hbelα : BelowThr α 1 (H2 (2 * α)) (2 * H2 (2 * α)) ν p' := by
        rw [L43.below_iff hp'mem hα0 (by linarith) le_rfl]
        refine ⟨by rw [← hqdef]; linarith, ?_⟩
        rw [← hqdef]
        simp only [hΦ] at hΦα
        linarith
      exact lt_of_lt_of_le hpp' (L43.thr_ge _ _ _ _ _ p' hp'mem hbelα)
    · have hγ : γ₀ / 2 ∈ Set.Ioo 0 γ₀ := ⟨by linarith, by linarith⟩
      refine ⟨γ₀ / 2, hγ, ?_⟩
      apply lt_max_of_lt_right
      have hemp : S γ₀ = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      have hemp2 : S (γ₀ / 2) = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro x hx
        have : x ∈ S γ₀ := ⟨hx.1, le_trans hx.2 (by linarith)⟩
        rw [hemp] at this; exact this
      have : alpha2 (γ₀ / 2) = alpha2 γ₀ := by rw [hα2, hα2, hemp, hemp2]
      unfold p2th
      rw [this]
      exact h2

