-- Prove2me | solution 1 for SYKCavity.lemma_60
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:16:00.549701+00:00
-- url     : https://prove2.me/submissions/799ec2e8-d7cb-434e-ba2e-6aa41a27fb7a

import Mathlib
import Definitions.hex_84.hex_88.Def_SYKCavity_Ladder

open MeasureTheory

open SYKCavity

namespace L60

lemma saddle_prob (β : ℝ) : IsProbabilityMeasure (saddle β) := by
  unfold saddle
  split_ifs with h
  · exact h.choose_spec.1
  · infer_instance

lemma Gstar_abs_le (β t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : |Gstar β t| ≤ 1 / 2 := by
  haveI := saddle_prob β
  unfold Gstar Gmu
  have h : ∀ x : ℝ, ‖Real.cosh (x * (1 / 2 - t)) / (2 * Real.cosh (x / 2))‖ ≤ 1 / 2 := by
    intro x
    have hc : 0 < Real.cosh (x / 2) := Real.cosh_pos _
    have hle : Real.cosh (x * (1 / 2 - t)) ≤ Real.cosh (x / 2) := by
      rw [Real.cosh_le_cosh, abs_mul, abs_div, abs_two]
      have h1 : |1 / 2 - t| ≤ 1 / 2 := by
        rw [abs_le]; constructor <;> linarith
      have h2 := abs_nonneg x
      nlinarith
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.cosh_pos _), abs_of_pos (by positivity)]
    rw [div_le_iff₀ (by positivity)]
    linarith
  have := norm_integral_le_of_norm_le_const (μ := saddle β) (Filter.Eventually.of_forall h)
  rw [Real.norm_eq_abs] at this
  simpa using this

lemma gExt_abs_le (β x : ℝ) : |gExt β x| ≤ 1 / 2 := by
  unfold gExt
  split_ifs with h
  · simp
  · rw [abs_mul]
    have h1 : |(-1 : ℝ) ^ ⌊x⌋| = 1 := by simp [abs_zpow]
    rw [h1, one_mul]
    exact Gstar_abs_le β _ (Int.fract_nonneg x) (Int.fract_lt_one x).le

lemma sq_prob : IsProbabilityMeasure sq := by
  constructor
  simp only [SYKCavity.sq, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
  simp

end L60

open L60 in
theorem solution (β : ℝ) (hβ : 0 ≤ β) (hreg : SYKCavity.IsRegular β) (c : ℝ) (hc : 0 ≤ c)
    (hinv : ∀ Y : ℝ × ℝ → ℝ, MemLp Y 2 sq → Antisym Y →
      eLpNorm Y 2 sq ≤ ENNReal.ofReal c * eLpNorm (ladder β Y) 2 sq)
    (X Y : ℝ × ℝ → ℝ) (hX : MemLp X 2 sq) (hXa : Antisym X) (hY : MemLp Y 2 sq)
    (hYa : Antisym Y) (hLY : ladder β Y =ᵐ[sq] X) :
    eLpNorm Y ⊤ sq ≤
      ENNReal.ofReal (1 + 3 * β ^ 2 / 16 + 9 * β ^ 4 / 256 * c) * eLpNorm X ⊤ sq := by
  haveI : IsProbabilityMeasure sq := sq_prob
  set K : ℝ := 3 * β ^ 2 / 16 with hK
  have hK0 : 0 ≤ K := by positivity
  set TY : ℝ × ℝ → ℝ := fun p => 3 * β ^ 2 *
    ∫ q, gExt β (p.1 - q.1) * gExt β (q.1 - q.2) ^ 2 * Y q * gExt β (q.2 - p.2) ∂sq with hTY
  have hladder : ∀ p, ladder β Y p = Y p - TY p := fun p => rfl
  have hYi : Integrable Y sq := hY.integrable (by norm_num)
  have hXi : Integrable X sq := hX.integrable (by norm_num)
  set IY : ℝ := ∫ q, |Y q| ∂sq with hIY
  have hIY0 : 0 ≤ IY := integral_nonneg (fun q => abs_nonneg _)
  -- pointwise bound on the integral term
  have hTYle : ∀ p, |TY p| ≤ K * IY := by
    intro p
    have h1 : ‖∫ q, gExt β (p.1 - q.1) * gExt β (q.1 - q.2) ^ 2 * Y q * gExt β (q.2 - p.2) ∂sq‖ ≤
        ∫ q, (1 / 16 : ℝ) * |Y q| ∂sq := by
      apply norm_integral_le_of_norm_le (hYi.abs.const_mul _)
      refine Filter.Eventually.of_forall (fun q => ?_)
      rw [Real.norm_eq_abs]
      have ha := gExt_abs_le β (p.1 - q.1)
      have hb := gExt_abs_le β (q.1 - q.2)
      have hc' := gExt_abs_le β (q.2 - p.2)
      rw [abs_mul, abs_mul, abs_mul, abs_pow]
      have hb2 : |gExt β (q.1 - q.2)| ^ 2 ≤ 1 / 4 := by
        nlinarith [abs_nonneg (gExt β (q.1 - q.2))]
      calc |gExt β (p.1 - q.1)| * |gExt β (q.1 - q.2)| ^ 2 * |Y q| * |gExt β (q.2 - p.2)|
          ≤ (1 / 2) * (1 / 4) * |Y q| * (1 / 2) := by gcongr
        _ = 1 / 16 * |Y q| := by ring
    rw [integral_const_mul] at h1
    rw [Real.norm_eq_abs] at h1
    simp only [hTY]
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 * β ^ 2)]
    calc 3 * β ^ 2 * |∫ q, gExt β (p.1 - q.1) * gExt β (q.1 - q.2) ^ 2 * Y q *
          gExt β (q.2 - p.2) ∂sq| ≤ 3 * β ^ 2 * (1 / 16 * IY) := by gcongr
      _ = K * IY := by rw [hK]; ring
  -- the trivial case `‖X‖∞ = ∞`
  by_cases hXtop : eLpNorm X ⊤ sq = ⊤
  · rw [hXtop, ENNReal.mul_top]
    · exact le_top
    · rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      positivity
  set M : ℝ := (eLpNorm X ⊤ sq).toReal with hM
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  have hXM_eq : eLpNorm X ⊤ sq = ENNReal.ofReal M := (ENNReal.ofReal_toReal hXtop).symm
  have hXM : ∀ᵐ p ∂sq, |X p| ≤ M := by
    filter_upwards [ae_le_eLpNormEssSup (f := X) (μ := sq)] with p hp
    rw [← eLpNorm_exponent_top, hXM_eq, Real.enorm_eq_ofReal_abs] at hp
    exact (ENNReal.ofReal_le_ofReal_iff hM0).1 hp
  -- `‖Y‖₁ ≤ c ‖X‖∞`
  have hIYle : IY ≤ c * M := by
    have h1 : eLpNorm Y 1 sq ≤ eLpNorm Y 2 sq :=
      eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) hY.1
    have h2 := hinv Y hY hYa
    rw [eLpNorm_congr_ae hLY] at h2
    have h3 : eLpNorm X 2 sq ≤ eLpNorm X ⊤ sq :=
      eLpNorm_le_eLpNorm_of_exponent_le le_top hX.1
    have h4 : eLpNorm Y 1 sq ≤ ENNReal.ofReal (c * M) := by
      calc eLpNorm Y 1 sq ≤ eLpNorm Y 2 sq := h1
        _ ≤ ENNReal.ofReal c * eLpNorm X 2 sq := h2
        _ ≤ ENNReal.ofReal c * eLpNorm X ⊤ sq := by gcongr
        _ = ENNReal.ofReal (c * M) := by rw [hXM_eq, ENNReal.ofReal_mul hc]
    have h5 : IY = (eLpNorm Y 1 sq).toReal := by
      rw [hIY, eLpNorm_one_eq_lintegral_enorm, ← integral_norm_eq_lintegral_enorm hY.1]
      rfl
    rw [h5]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h4
  -- `Y = X + TY` almost everywhere
  have hYeq : ∀ᵐ p ∂sq, Y p = X p + TY p := by
    filter_upwards [hLY] with p hp
    rw [hladder] at hp
    linarith
  have hIX : ∫ q, |X q| ∂sq ≤ M := by
    have := integral_mono_ae hXi.abs (integrable_const M) hXM
    simpa using this
  -- `‖Y‖₁ ≤ ‖X‖∞ + K c ‖X‖∞`
  have hIY2 : IY ≤ M + K * (c * M) := by
    have h1 : ∀ᵐ p ∂sq, |Y p| ≤ |X p| + K * (c * M) := by
      filter_upwards [hYeq] with p hp
      rw [hp]
      calc |X p + TY p| ≤ |X p| + |TY p| := abs_add_le _ _
        _ ≤ |X p| + K * IY := by gcongr; exact hTYle p
        _ ≤ |X p| + K * (c * M) := by gcongr
    have h2 : IY ≤ ∫ q, (|X q| + K * (c * M)) ∂sq :=
      integral_mono_ae hYi.abs (hXi.abs.add (integrable_const (K * (c * M)))) h1
    have h3 : ∫ q, (|X q| + K * (c * M)) ∂sq = ∫ q, |X q| ∂sq + K * (c * M) := by
      rw [integral_add hXi.abs (integrable_const _)]
      simp
    linarith
  -- final a.e. bound
  have hfin : ∀ᵐ p ∂sq, ‖Y p‖ ≤ (1 + K + K ^ 2 * c) * M := by
    filter_upwards [hYeq, hXM] with p hp hpX
    rw [Real.norm_eq_abs, hp]
    calc |X p + TY p| ≤ |X p| + |TY p| := abs_add_le _ _
      _ ≤ M + K * IY := by gcongr; exact hTYle p
      _ ≤ M + K * (M + K * (c * M)) := by gcongr
      _ = (1 + K + K ^ 2 * c) * M := by ring
  rw [eLpNorm_exponent_top]
  calc eLpNormEssSup Y sq ≤ ENNReal.ofReal ((1 + K + K ^ 2 * c) * M) :=
        eLpNormEssSup_le_of_ae_bound hfin
    _ = ENNReal.ofReal (1 + 3 * β ^ 2 / 16 + 9 * β ^ 4 / 256 * c) * eLpNorm X ⊤ sq := by
        rw [hXM_eq, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [hK]
        ring
