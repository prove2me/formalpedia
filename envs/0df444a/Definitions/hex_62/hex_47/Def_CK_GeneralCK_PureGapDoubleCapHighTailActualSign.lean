-- Prove2me | Definitions.hex_62.hex_47.Def_CK_GeneralCK_PureGapDoubleCapHighTailActualSign
-- name    : CK_GeneralCK_PureGapDoubleCapHighTailActualSign
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-01T07:54:37.516515+00:00
-- url     : https://prove2.me/theorems/6247c9d6-6bcf-4bd1-b815-0e54ae1b0b55
-- title:
--   Courtade–Kumar proof module `GeneralCK.PureGapDoubleCapHighTailActualSign` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `GeneralCK.PureGapDoubleCapHighTailActualSign` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `GeneralCK.PureGapDoubleCapHighTailActualSign` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module GeneralCK.PureGapDoubleCapHighTailActualSign (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/GeneralCK/PureGapDoubleCapHighTailActualSign.lean)

import Definitions.hex_f7.hex_74.Def_CK_GeneralCK_PureGapDoubleCapHighTailSign
import Definitions.hex_1c.hex_f0.Def_CK_GeneralCK_PureGapDoubleCapHighTailRational

-- ===== source module GeneralCK.PureGapDoubleCapHighTailActualSign =====
section

/-! The actual canonical high double-cap slope sign near `m=1/2`.
The contact bound is imported from a frozen, separately audited module. -/

namespace GeneralCK
open Certificates.Reflection

private theorem highTail_positive_rational_bound {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 1024) :
    (10240 / 3589 : ℝ) * u ≤
      2 * u / ((1 - u) * (7 / 10 + u)) := by
  have hgap : 0 < 1 - u := by linarith
  have hB : 0 < (7 / 10 : ℝ) + u := by linarith
  have hden : 0 < (1 - u) * (7 / 10 + u) := mul_pos hgap hB
  have hBhi : (7 / 10 : ℝ) + u ≤ 3589 / 5120 := by
    linarith [hu1]
  have hdenHi : (1 - u) * (7 / 10 + u) ≤ 3589 / 5120 := by
    have hm := mul_le_mul_of_nonneg_right
      (show 1 - u ≤ (1 : ℝ) by linarith) hB.le
    nlinarith [hm, hBhi]
  apply (le_div_iff₀ hden).2
  have hm := mul_le_mul_of_nonneg_left hdenHi hu0
  nlinarith [hm]

private theorem highTail_log_bias_bound {x c : ℝ}
    (hx : 0 < x) (hx32 : x ≤ 1 / 32)
    (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hcHi : c ≤ (51 / 50 : ℝ) * x) :
    biasB c ≤ (7 / 10 : ℝ) + x ^ 2 := by
  have hu : x ^ 2 ≤ 1 / 1024 := by
    have hsq := (sq_le_sq₀ hx.le
      (by norm_num : (0 : ℝ) ≤ 1 / 32)).2 hx32
    norm_num at hsq
    exact hsq
  have hcSq : c ^ 2 ≤ (2601 / 2500 : ℝ) * x ^ 2 := by
    nlinarith [hcHi, hx, hc0]
  have hcSqLim : c ^ 2 ≤ 1 / 500 := by nlinarith [hcSq, hu]
  have hgap : 0 < 1 - c ^ 2 := by nlinarith [hc0, hc1]
  have hfrac : c ^ 2 / (2 * (1 - c ^ 2)) ≤ x ^ 2 := by
    apply (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hgap)).2
    have hm := mul_le_mul_of_nonneg_left hcSqLim
      (show 0 ≤ 2 * x ^ 2 by positivity)
    nlinarith [hcSq, hm]
  have hlog : Real.log 2 ≤ (7 / 10 : ℝ) := by
    have hp := Certificates.PilotData.log_two.2
    norm_num at hp
    linarith
  exact (doubleCap_biasB_le_log_add_over_gap hc0 hc1).trans
    (by linarith [hfrac, hlog])

/-- Sign of the actual cancellation-free expression at the implicit contact
and inverse-entropy bias on the explicit high cap tail. -/
theorem doubleCapHighTail_bias_nonneg {x : ℝ}
    (hx : 0 < x) (hx32 : x ≤ 1 / 32) :
    0 ≤ doubleCapSlopeBiasExpression
      (doubleCapHighTailY x) (doubleCapHighTailC x) := by
  have hx1 : x < 1 / 2 := by linarith
  let y : ℝ := doubleCapHighTailY x
  let c : ℝ := doubleCapHighTailC x
  let u : ℝ := x ^ 2
  let t : ℝ := y ^ 2
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hu1 : u ≤ 1 / 1024 := by
    dsimp [u]
    have hsq := (sq_le_sq₀ hx.le
      (by norm_num : (0 : ℝ) ≤ 1 / 32)).2 hx32
    norm_num at hsq
    exact hsq
  have hY := doubleCapHighTailY_sq_le hx hx32
  have hy0 : 0 ≤ y := hY.1
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have htu : t ≤ (512 / 255 : ℝ) * u := hY.2.1
  have hh : 0 < doubleCapHighTailFloor x :=
    doubleCapHighTailFloor_pos hx hx1
  have hh1 : doubleCapHighTailFloor x < 1 := by
    have hfloor : (1 + H (2 * ((1 - x) / 2) - 1 / 2)) / 2 <
        H ((1 - x) / 2) :=
      doubleCapHighFloor_lt_entropyCap (by linarith) (by linarith)
    have hH1 := H_le_one ((1 - x) / 2)
    change doubleCapHighTailFloor x < 1
    unfold doubleCapHighTailFloor
    have heq : 2 * ((1 - x) / 2) - 1 / 2 = (1 - 2 * x) / 2 := by ring
    rw [heq] at hfloor
    linarith
  have hyPos : 0 < y := by
    dsimp [y, doubleCapHighTailY]
    linarith [entropyInverse_lt_half hh.le hh1]
  have hy1 : y < 1 := by
    dsimp [y, doubleCapHighTailY]
    linarith [entropyInverse_pos hh hh1.le]
  have hA : y * (1 + t / 3) ≤ SmallMean.A y := by
    have ha := SmallMean.A_ge_linear_cubic hy0 hy1
    dsimp [t]
    nlinarith [ha]
  have haLo : 0 < y * (1 + t / 3) := by
    exact mul_pos hyPos (by linarith [ht0])
  have hcBound := doubleCapHighTailC_bounds hx hx32
  have hc0 : 0 ≤ c := hx.le.trans hcBound.1
  have hc1 : c < 1 := by
    have hmem := Reflection.regularContact_mem
      (x / (Real.log 2 * doubleCapHighTailFloor x))
    exact hmem.2
  have hb : 0 < biasB c := Reflection.biasB_pos_wide
    (by
      have hmem := Reflection.regularContact_mem
        (x / (Real.log 2 * doubleCapHighTailFloor x))
      exact hmem.1)
    hc1
  have hbHi : biasB c ≤ (7 / 10 : ℝ) + u := by
    simpa only [u] using highTail_log_bias_bound hx hx32 hc0 hc1 hcBound.2
  have hneg := doubleCapHighTail_negative_rational_bound hu0 hu1 ht0 htu
  have hpos := highTail_positive_rational_bound hu0 hu1
  have hcheck : 0 ≤
      2 - 2 * y / ((1 - y ^ 2) * (y * (1 + t / 3))) +
      2 * x ^ 2 / ((1 - x ^ 2) * ((7 / 10 : ℝ) + u)) := by
    have hgapY : 0 < 1 - t := by
      have htlim := hY.2.2
      linarith
    have hplus : 0 < 1 + t / 3 := by linarith [ht0]
    have hdenY : 0 < (1 - t) * (1 + t / 3) := mul_pos hgapY hplus
    have hcancel :
        2 - 2 * y / ((1 - y ^ 2) * (y * (1 + t / 3))) =
        2 - 2 / ((1 - t) * (1 + t / 3)) := by
      dsimp [t]
      field_simp [hyPos.ne', hgapY.ne', hplus.ne', hdenY.ne']
    have hmargin := doubleCapHighTail_rational_margin_pos
    rw [hcancel]
    dsimp only [u] at hpos ⊢
    linarith [hneg, hpos, mul_nonneg hmargin.le (sq_nonneg x)]
  have hresult := doubleCapSlopeBiasExpression_nonneg_of_bounds
    hy0 (le_refl y) hy1 haLo hA hx.le hcBound.1 hc1 hb hbHi hcheck
  simpa only [y, c] using hresult

#print axioms doubleCapHighTail_bias_nonneg

/-- The checked true slope residual is nonnegative for the explicit final
high-cap interval `31/64 ≤ m < 1/2`. -/
theorem doubleCapHighSlopeResidual_nonneg_on_explicit_high_tail {m : ℝ}
    (hm31 : 31 / 64 ≤ m) (hmh : m < 1 / 2) :
    0 ≤ doubleCapHighSlopeResidual m := by
  have hm : 0 < m := by linarith
  let x : ℝ := 1 - 2 * m
  let h : ℝ := (1 + H (2 * m - 1 / 2)) / 2
  have hx : 0 < x := by dsimp [x]; linarith
  have hx32 : x ≤ 1 / 32 := by dsimp [x]; linarith
  have hx1 : x < 1 / 2 := by dsimp [x]; linarith
  have hfloorEq : h = doubleCapHighTailFloor x := by
    dsimp [h, x, doubleCapHighTailFloor]
    congr 1
    ring
  have hh : 0 < h := by
    rw [hfloorEq]
    exact doubleCapHighTailFloor_pos hx hx1
  have hhCap : h < H m := by
    dsimp [h]
    exact doubleCapHighFloor_lt_entropyCap (by linarith) hmh
  have hh1 : h < 1 := hhCap.trans_le (H_le_one m)
  have hYeq : 1 - 2 * entropyInverse h = doubleCapHighTailY x := by
    rw [hfloorEq]
    rfl
  have hCeq : Reflection.regularContact
      (((1 - 2 * m) / h) / Real.log 2) = doubleCapHighTailC x := by
    rw [hfloorEq]
    unfold doubleCapHighTailC
    congr 1
    dsimp [x]
    field_simp [log_two_pos.ne', (doubleCapHighTailFloor_pos hx hx1).ne']
  have hBias := doubleCapHighTail_bias_nonneg hx hx32
  have hSlopeBias := four_add_deriv_phi_eq_slopeBias hm hmh hh hh1
  dsimp only at hSlopeBias
  rw [hYeq, hCeq] at hSlopeBias
  have hSlopeFormula := four_add_deriv_phi_eq_slopeFormula hm hmh hh hh1
  have hResidualEq : 4 + deriv (phi m) h = doubleCapHighSlopeResidual m := by
    simpa only [doubleCapHighSlopeResidual, h] using hSlopeFormula
  linarith

#print axioms doubleCapHighSlopeResidual_nonneg_on_explicit_high_tail

end GeneralCK

end


