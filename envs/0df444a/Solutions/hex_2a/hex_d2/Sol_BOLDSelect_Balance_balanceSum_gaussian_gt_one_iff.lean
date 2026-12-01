-- Prove2me | solution 1 for BOLDSelect.Balance.balanceSum_gaussian_gt_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T02:08:03.077026+00:00
-- url     : https://prove2.me/submissions/9da823b5-cff0-41d6-a753-8fc3af0825cc

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

import Theorems.hex_86.hex_e6.Thm_BOLDSelect_Balance_rateI_gaussian

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

lemma gau_spos {M : ℕ} (s : Fin M → ℝ≥0) (hs : ∀ x, s x ≠ 0) (x : Fin M) : 0 < (s x : ℝ) :=
  lt_of_le_of_ne (s x).2 (fun h => hs x (by exact_mod_cast h.symm))

lemma gau_toReal {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0)
    (hs : ∀ x, s x ≠ 0) (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x)) (x : Fin M) (u θ : ℝ) :
    (rateI Fam x u θ).toReal = (u - θ) ^ 2 / (2 * (s x : ℝ)) := by
  rw [rateI_gaussian Fam s hs hFam, EReal.toReal_coe]

lemma gau_rateE {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0)
    (hs : ∀ x, s x ≠ 0) (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x)) (x : Fin M) (u θ : ℝ) :
    rateE Fam x u θ = ENNReal.ofReal ((u - θ) ^ 2 / (2 * (s x : ℝ))) := by
  unfold rateE
  rw [rateI_gaussian Fam s hs hFam, EReal.toENNReal_of_ne_top (EReal.coe_ne_top _),
    EReal.toReal_coe]

lemma gau_rateD {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0)
    (hs : ∀ x, s x ≠ 0) (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x)) (x : Fin M) (u θ : ℝ) :
    rateD Fam x u θ = (u - θ) / (s x : ℝ) := by
  have hv := gau_spos s hs x
  unfold rateD
  have hf : (fun v => (rateI Fam x v θ).toReal) = fun v => (v - θ) ^ 2 / (2 * (s x : ℝ)) := by
    funext v; exact gau_toReal Fam s hs hFam x v θ
  rw [hf]
  have hd : HasDerivAt (fun v => (v - θ) ^ 2 / (2 * (s x : ℝ)))
      ((2 : ℕ) * (u - θ) ^ (2 - 1) * 1 / (2 * (s x : ℝ))) u :=
    (((hasDerivAt_id u).sub_const θ).pow 2).div_const _
  rw [hd.deriv]
  field_simp
  push_cast
  ring

lemma gau_root {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0)
    (hs : ∀ x, s x ≠ 0) (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x))
    (N : Fin M → ℕ) (θ : Fin M → ℝ) (x y : Fin M) (hx : 0 < N x) (hy : 0 < N y) :
    root Fam N θ x y = ((N x : ℝ) / s x * θ x + (N y : ℝ) / s y * θ y) /
      ((N x : ℝ) / s x + (N y : ℝ) / s y) := by
  have hvx := gau_spos s hs x
  have hvy := gau_spos s hs y
  have hNx : (0 : ℝ) < N x := by exact_mod_cast hx
  have hNy : (0 : ℝ) < N y := by exact_mod_cast hy
  set A : ℝ := (N x : ℝ) / s x with hA
  set B : ℝ := (N y : ℝ) / s y with hB
  have hApos : 0 < A := div_pos hNx hvx
  have hBpos : 0 < B := div_pos hNy hvy
  have key : ∀ c : ℝ, (N x : ℝ) * rateD Fam x c (θ x) + (N y : ℝ) * rateD Fam y c (θ y) = 0 ↔
      c = (A * θ x + B * θ y) / (A + B) := by
    intro c
    rw [gau_rateD Fam s hs hFam, gau_rateD Fam s hs hFam]
    have e : (N x : ℝ) * ((c - θ x) / s x) + (N y : ℝ) * ((c - θ y) / s y)
        = A * (c - θ x) + B * (c - θ y) := by rw [hA, hB]; ring
    rw [e, eq_div_iff (by positivity)]
    constructor <;> intro h <;> linarith
  have hmem : (A * θ x + B * θ y) / (A + B) ∈ Set.uIcc (θ x) (θ y) := by
    rcases le_total (θ x) (θ y) with h | h
    · rw [Set.uIcc_of_le h]
      constructor
      · rw [le_div_iff₀ (by positivity)]; nlinarith
      · rw [div_le_iff₀ (by positivity)]; nlinarith
    · rw [Set.uIcc_of_ge h]
      constructor
      · rw [le_div_iff₀ (by positivity)]; nlinarith
      · rw [div_le_iff₀ (by positivity)]; nlinarith
  have hex : ∃ u ∈ Set.uIcc (θ x) (θ y),
      (N x : ℝ) * rateD Fam x u (θ x) + (N y : ℝ) * rateD Fam y u (θ y) = 0 :=
    ⟨_, hmem, (key _).2 rfl⟩
  unfold root
  rw [dif_pos hex]
  exact (key _).1 hex.choose_spec.2

lemma gau_term {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0)
    (hs : ∀ x, s x ≠ 0) (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x))
    (N : Fin M → ℕ) (θ : Fin M → ℝ) (b x : Fin M) (hb : 0 < N b) (hx : 0 < N x)
    (hθ : θ x ≠ θ b) :
    rateE Fam b (root Fam N θ b x) (θ b) / rateE Fam x (root Fam N θ b x) (θ x)
      = ENNReal.ofReal ((N x : ℝ) ^ 2 * s b / ((s x : ℝ) * (N b : ℝ) ^ 2)) := by
  have hvx := gau_spos s hs x
  have hvb := gau_spos s hs b
  have hNx : (0 : ℝ) < N x := by exact_mod_cast hx
  have hNb : (0 : ℝ) < N b := by exact_mod_cast hb
  have hd : θ x - θ b ≠ 0 := sub_ne_zero.mpr hθ
  rw [gau_root Fam s hs hFam N θ b x hb hx, gau_rateE Fam s hs hFam, gau_rateE Fam s hs hFam]
  have hApos : 0 < (N b : ℝ) / s b := div_pos hNb hvb
  have hBpos : 0 < (N x : ℝ) / s x := div_pos hNx hvx
  have e1 : ((N b : ℝ) / s b * θ b + (N x : ℝ) / s x * θ x) / ((N b : ℝ) / s b + (N x : ℝ) / s x)
      - θ x = (N b : ℝ) / s b * (θ b - θ x) / ((N b : ℝ) / s b + (N x : ℝ) / s x) := by
    field_simp; ring
  have hq : 0 < (((N b : ℝ) / s b * θ b + (N x : ℝ) / s x * θ x) /
      ((N b : ℝ) / s b + (N x : ℝ) / s x) - θ x) ^ 2 / (2 * (s x : ℝ)) := by
    rw [e1]
    have : (θ b - θ x) ≠ 0 := fun h => hd (by linarith)
    positivity
  rw [← ENNReal.ofReal_div_of_pos hq]
  congr 1
  rw [e1]
  have e2 : ((N b : ℝ) / s b * θ b + (N x : ℝ) / s x * θ x) / ((N b : ℝ) / s b + (N x : ℝ) / s x)
      - θ b = (N x : ℝ) / s x * (θ x - θ b) / ((N b : ℝ) / s b + (N x : ℝ) / s x) := by
    field_simp; ring
  rw [e2]
  have : (θ b - θ x) ≠ 0 := fun h => hd (by linarith)
  field_simp
  ring

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0)
    (hs : ∀ x, s x ≠ 0) (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x))
    (N : Fin M → ℕ) (θ : Fin M → ℝ) (b : Fin M) (hN : ∀ x, 0 < N x)
    (hθ : ∀ x, x ≠ b → θ x ≠ θ b) :
    1 < balanceSum Fam N θ b ↔
      (N b : ℝ) ^ 2 / s b < ∑ x ∈ Finset.univ.erase b, (N x : ℝ) ^ 2 / s x := by
  have hvb := gau_spos s hs b
  have hNb : (0 : ℝ) < N b := by exact_mod_cast hN b
  unfold balanceSum
  rw [Finset.sum_congr rfl (fun x hx => gau_term Fam s hs hFam N θ b x (hN b) (hN x)
    (hθ x (Finset.ne_of_mem_erase hx)))]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => by
    have := gau_spos s hs x; positivity)]
  rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one]
  have hsum : ∑ x ∈ Finset.univ.erase b, (N x : ℝ) ^ 2 * s b / ((s x : ℝ) * (N b : ℝ) ^ 2)
      = (s b : ℝ) / (N b : ℝ) ^ 2 * ∑ x ∈ Finset.univ.erase b, (N x : ℝ) ^ 2 / s x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have := gau_spos s hs x
    field_simp
  rw [hsum]
  have hc : 0 < (s b : ℝ) / (N b : ℝ) ^ 2 := by positivity
  constructor
  · intro h
    have := (div_lt_iff₀' hc).mpr h
    calc (N b : ℝ) ^ 2 / s b = 1 / ((s b : ℝ) / (N b : ℝ) ^ 2) := by field_simp
      _ < _ := this
  · intro h
    have h' : 1 / ((s b : ℝ) / (N b : ℝ) ^ 2) < ∑ x ∈ Finset.univ.erase b, (N x : ℝ) ^ 2 / s x := by
      calc 1 / ((s b : ℝ) / (N b : ℝ) ^ 2) = (N b : ℝ) ^ 2 / s b := by field_simp
        _ < _ := h
    exact (div_lt_iff₀' hc).mp h'

