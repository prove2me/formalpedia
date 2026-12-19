-- Prove2me | solution 1 for FiniteEnergyPlane.exists_weighted_second_deriv_le_of_third_deriv_le
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-19T08:22:48.672015+00:00
-- url     : https://prove2.me/submissions/4fd6fcb3-dbcc-432d-a6dc-d18d3b45633b

import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart
import Mathlib.Analysis.Calculus.MeanValue



namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

namespace CI

lemma weight_lip (Γ₀ : Finset ℂ) : ∃ L : ℝ, 1 ≤ L ∧ ∀ y ∈ ball (0 : ℂ) 1,
    cylWeight Γ₀ y ≤ L ∧ ∀ z ∈ ball (0 : ℂ) 1, |cylWeight Γ₀ y - cylWeight Γ₀ z| ≤ L * ‖y - z‖ := by
  classical
  induction Γ₀ using Finset.induction_on with
  | empty => exact ⟨1, le_rfl, fun y _ => ⟨by simp [cylWeight], fun z _ => by simp [cylWeight]⟩⟩
  | insert a s ha ih =>
    obtain ⟨L, hL, h⟩ := ih
    have hn : ∀ y ∈ ball (0 : ℂ) 1, ‖y - a‖ ≤ 1 + ‖a‖ := fun y hy => by
      have : ‖y‖ < 1 := by simpa using hy
      linarith [norm_sub_le y a]
    have h0 : ∀ y, 0 ≤ cylWeight s y := fun y => Finset.prod_nonneg fun _ _ => norm_nonneg _
    have hi : ∀ y, cylWeight (insert a s) y = ‖y - a‖ * cylWeight s y := fun y =>
      Finset.prod_insert ha
    refine ⟨L * (2 + ‖a‖), by nlinarith [norm_nonneg a], fun y hy => ⟨?_, fun z hz => ?_⟩⟩
    · rw [hi]
      nlinarith [hn y hy, (h y hy).1, h0 y, norm_nonneg (y - a), norm_nonneg a]
    · rw [hi, hi]
      have e1 : |‖y - a‖ - ‖z - a‖| ≤ ‖y - z‖ := by
        have := abs_norm_sub_norm_le (y - a) (z - a); simpa using this
      have e2 := (h y hy).2 z hz
      calc |‖y - a‖ * cylWeight s y - ‖z - a‖ * cylWeight s z|
          = |‖y - a‖ * (cylWeight s y - cylWeight s z) + (‖y - a‖ - ‖z - a‖) * cylWeight s z| := by
            congr 1; ring
        _ ≤ ‖y - a‖ * |cylWeight s y - cylWeight s z| + |‖y - a‖ - ‖z - a‖| * cylWeight s z := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (norm_nonneg (y - a)), abs_of_nonneg (h0 z)]
        _ ≤ (1 + ‖a‖) * (L * ‖y - z‖) + ‖y - z‖ * L := by
            gcongr
            · exact hn y hy
            · exact h0 z
            · exact (h z hz).1
        _ = L * (2 + ‖a‖) * ‖y - z‖ := by ring

/-- At every point of the disk some ball of directions of radius `1/4` points into the disk. -/
lemma exists_dir (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : ∃ b₀ : ℂ, ‖b₀‖ ≤ 1 / 2 ∧
    ∀ h : ℝ, 0 < h → h ≤ 1 / 2 → ∀ ξ : ℂ, ‖ξ‖ < 1 / 4 → z + h • (b₀ + ξ) ∈ ball (0 : ℂ) 1 := by
  have hz1 : ‖z‖ < 1 := by simpa using hz
  by_cases h2 : 1 / 2 ≤ ‖z‖
  · have hz0 : 0 < ‖z‖ := by linarith
    refine ⟨-((2 * ‖z‖)⁻¹ • z), ?_, fun h hh hh2 ξ hξ => ?_⟩
    · rw [norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
      apply le_of_eq; field_simp
    · rw [mem_ball_zero_iff]
      have e : z + h • (-((2 * ‖z‖)⁻¹ • z) + ξ) = (1 - h * (2 * ‖z‖)⁻¹) • z + h • ξ := by
        rw [smul_add, smul_neg, smul_smul, sub_smul, one_smul]; abel
      have h3 : h * (2 * ‖z‖)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (by positivity)]; linarith
      rw [e]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hh.le]
      have e2 : (1 - h * (2 * ‖z‖)⁻¹) * ‖z‖ = ‖z‖ - h / 2 := by field_simp
      rw [e2]
      nlinarith
  · push_neg at h2
    refine ⟨0, by norm_num, fun h hh hh2 ξ hξ => ?_⟩
    rw [mem_ball_zero_iff, zero_add]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, Real.norm_of_nonneg hh.le]
    nlinarith [norm_nonneg ξ]

/-- A linear map bounded on a ball of directions is bounded. -/
lemma opNorm_le_of_dirs {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (A : ℂ →L[ℝ] X)
    (b₀ : ℂ) (R : ℝ) (hA : ∀ ξ : ℂ, ‖ξ‖ < 1 / 4 → ‖A (b₀ + ξ)‖ ≤ R) : ‖A‖ ≤ 16 * R := by
  have hR : 0 ≤ R := (norm_nonneg _).trans (hA 0 (by norm_num))
  refine A.opNorm_le_bound (by positivity) fun x => ?_
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  set ξ : ℂ := (8 * ‖x‖)⁻¹ • x with hξ
  have hξn : ‖ξ‖ < 1 / 4 := by
    rw [hξ, norm_smul, Real.norm_of_nonneg (by positivity)]
    have : (8 * ‖x‖)⁻¹ * ‖x‖ = 1 / 8 := by field_simp
    rw [this]; norm_num
  have h1 : A ξ = A (b₀ + ξ) - A (b₀ + 0) := by rw [← map_sub]; congr 1; abel
  have h2 : ‖A ξ‖ ≤ 2 * R := by
    rw [h1]; linarith [norm_sub_le (A (b₀ + ξ)) (A (b₀ + 0)), hA ξ hξn, hA 0 (by norm_num)]
  have h3 : x = (8 * ‖x‖) • ξ := by rw [hξ, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  calc ‖A x‖ = 8 * ‖x‖ * ‖A ξ‖ := by
        conv_lhs => rw [h3]
        rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
    _ ≤ 8 * ‖x‖ * (2 * R) := by gcongr
    _ = 16 * R * ‖x‖ := by ring

/-- First-order Taylor estimate on a convex set. -/
lemma taylor {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (g : ℂ → X) (Q : Set ℂ)
    (hQc : Convex ℝ Q) (z : ℂ) (hzQ : z ∈ Q) (hg : ∀ y ∈ Q, ContDiffAt ℝ 2 g y) (B h : ℝ)
    (hB0 : 0 ≤ B) (hB : ∀ y ∈ Q, ‖iteratedFDeriv ℝ 2 g y‖ ≤ B) (hh : ∀ y ∈ Q, ‖y - z‖ ≤ h) :
    ∀ y ∈ Q, ‖g y - g z - fderiv ℝ g z (y - z)‖ ≤ B * h * ‖y - z‖ := by
  have hB' : ∀ y ∈ Q, ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ B := fun y hy => by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]; exact hB y hy
  have hDA : ∀ y ∈ Q, ‖fderiv ℝ g y - fderiv ℝ g z‖ ≤ B * h := fun y hy =>
    (hQc.norm_image_sub_le_of_norm_fderiv_le (fun x hx =>
      ((hg x hx).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero) hB' hzQ hy).trans
        (mul_le_mul_of_nonneg_left (hh y hy) hB0)
  exact fun y hy => hQc.norm_image_sub_le_of_norm_fderiv_le' (φ := fderiv ℝ g z)
    (fun x hx => (hg x hx).differentiableAt two_ne_zero) hDA hzQ hy

lemma arith1 (w K θ s κ T q : ℝ) (hw : 0 < w) (hθ : 0 < θ) (hs : 0 < s) :
    w ^ 2 * (16 * (8 * K / w ^ 3 * (θ * w * s) + κ * T * (q ^ 2 / w) / (θ * w * s))) =
      128 * K * θ * s + 16 * κ * T * q ^ 2 / (θ * s) := by
  field_simp
  ring

lemma arith2 (κ' θ s T P : ℝ) (hθ : 0 < θ) (hs : 0 < s) (hT : 0 < T) (hP : 0 < P) :
    16 * (κ' * θ * s / (32 * T * P)) * T * P / (θ * s) = κ' / 2 := by
  field_simp
  ring

lemma arith3 (q K θ s P κ T : ℝ) (hq : 0 < q) (hθ : 0 < θ) (hs : 0 < s) (hP : 0 < P) :
    128 * K * θ * (s * q / P) + 16 * κ * T * q ^ 2 / (θ * (s * q / P)) =
      q * (128 * K * θ * s / P + 16 * κ * T * P / (θ * s)) := by
  field_simp

end CI

set_option maxHeartbeats 1000000 in
open CI in
theorem exists_weighted_second_deriv_le_of_third_deriv_le_aux (Γ₀ : Finset ℂ) (β K : ℝ) (hβ : 0 < β)
    (κ' : ℝ) (hκ' : 0 < κ') :
    ∃ κ : ℝ, 0 < κ ∧ ∀ v : ℂ → ℂ, ContDiffOn ℝ 3 v (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) →
      (∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
        cylWeight Γ₀ z * ‖iteratedFDeriv ℝ 1 v z‖ ≤ κ * cylWeight Γ₀ z ^ β) →
      (∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), cylWeight Γ₀ z ^ 3 * ‖iteratedFDeriv ℝ 3 v z‖ ≤ K) →
      ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
        cylWeight Γ₀ z ^ 2 * ‖iteratedFDeriv ℝ 2 v z‖ ≤ κ' * cylWeight Γ₀ z ^ (β / 2) := by
  obtain ⟨L, hL, hw⟩ := weight_lip Γ₀
  set P := L ^ (β / 2) with hP
  have hP1 : 1 ≤ P := Real.one_le_rpow hL (by positivity)
  set θ := (2 * L)⁻¹ with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hθL : θ * L = 1 / 2 := by rw [hθ]; field_simp
  set s₀ := min 1 (κ' / (256 * (|K| + 1))) with hs₀
  have hs0 : 0 < s₀ := lt_min one_pos (by positivity)
  have hs1 : s₀ ≤ 1 := min_le_left _ _
  have hsK : 128 * |K| * s₀ ≤ κ' / 2 := by
    have h : s₀ ≤ κ' / (256 * (|K| + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith [abs_nonneg K]
  set T : ℝ := 2 ^ β * 4 with hT
  have hT0 : 0 < T := by positivity
  refine ⟨κ' * θ * s₀ / (32 * T * P), by positivity, fun v hv h1 h3 z hz => ?_⟩
  set κ := κ' * θ * s₀ / (32 * T * P) with hκ
  have hκ0 : 0 < κ := by positivity
  have hΓo : IsOpen (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) := isOpen_ball.sdiff Γ₀.finite_toSet.isClosed
  set w := cylWeight Γ₀ z with hwd
  have hw0 : 0 < w := Finset.prod_pos fun ζ hζ =>
    norm_pos_iff.2 (sub_ne_zero.2 fun h => hz.2 (h ▸ hζ))
  have hwL : w ≤ L := (hw z hz.1).1
  set q := w ^ (β / 2) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos hw0 _
  have hqP : q ≤ P := Real.rpow_le_rpow hw0.le hwL (by positivity)
  have hq2 : w ^ β = q ^ 2 := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hw0.le]; congr 1; push_cast; ring
  set s := s₀ * q / P with hs
  have hspos : 0 < s := by positivity
  have hsle : s ≤ 1 := by
    rw [hs, div_le_one (by positivity)]; nlinarith
  set h := θ * w * s with hh
  have hh0 : 0 < h := by positivity
  have hhw : L * h ≤ w / 2 := by
    calc L * h = (θ * L) * w * s := by rw [hh]; ring
      _ ≤ 1 / 2 * w * 1 := by rw [hθL]; gcongr
      _ = w / 2 := by ring
  have hh2 : h ≤ 1 / 2 := by
    have : L * h ≤ L * (1 / 2) := hhw.trans (by linarith)
    exact le_of_mul_le_mul_left this (by linarith)
  have hKn : 0 ≤ K := le_trans (by positivity) (h3 z hz)
  -- the convex neighbourhood
  set Q : Set ℂ := ball 0 1 ∩ closedBall z h with hQ
  have hQc : Convex ℝ Q := (convex_ball _ _).inter (convex_closedBall _ _)
  have hzQ : z ∈ Q := ⟨hz.1, mem_closedBall_self hh0.le⟩
  have hQw : ∀ y ∈ Q, w / 2 ≤ cylWeight Γ₀ y ∧ cylWeight Γ₀ y ≤ 2 * w := by
    intro y hy
    have e := (hw y hy.1).2 z hz.1
    have e2 : ‖y - z‖ ≤ h := by simpa [dist_eq_norm] using hy.2
    have e3 : L * ‖y - z‖ ≤ w / 2 := (by gcongr : L * ‖y - z‖ ≤ L * h).trans hhw
    have := abs_le.1 (e.trans e3)
    constructor <;> linarith [this.1, this.2]
  have hQs : Q ⊆ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ) := fun y hy => ⟨hy.1, fun hyΓ => by
    have : cylWeight Γ₀ y = 0 := Finset.prod_eq_zero hyΓ (by simp)
    linarith [(hQw y hy).1]⟩
  have hg : ∀ y ∈ Q, ContDiffAt ℝ 2 (fderiv ℝ v) y := fun y hy =>
    (hv.contDiffAt (hΓo.mem_nhds (hQs hy))).fderiv_right (by norm_num)
  set A := fderiv ℝ (fderiv ℝ v) z with hA
  set B := 8 * K / w ^ 3 with hB
  have hB0 : 0 ≤ B := by positivity
  have hD3 : ∀ y ∈ Q, ‖iteratedFDeriv ℝ 2 (fderiv ℝ v) y‖ ≤ B := by
    intro y hy
    have e : ‖iteratedFDeriv ℝ 2 (fderiv ℝ v) y‖ = ‖iteratedFDeriv ℝ 3 v y‖ :=
      norm_iteratedFDeriv_fderiv
    have hy3 := h3 y (hQs hy)
    have hwy := (hQw y hy).1
    rw [e, hB, le_div_iff₀ (by positivity)]
    have : w ^ 3 ≤ 8 * cylWeight Γ₀ y ^ 3 := by
      calc w ^ 3 = 8 * (w / 2) ^ 3 := by ring
        _ ≤ 8 * cylWeight Γ₀ y ^ 3 := by gcongr
    calc ‖iteratedFDeriv ℝ 3 v y‖ * w ^ 3 ≤ ‖iteratedFDeriv ℝ 3 v y‖ * (8 * cylWeight Γ₀ y ^ 3) := by
          gcongr
      _ = 8 * (cylWeight Γ₀ y ^ 3 * ‖iteratedFDeriv ℝ 3 v y‖) := by ring
      _ ≤ 8 * K := by gcongr
  have hTay := taylor (fderiv ℝ v) Q hQc z hzQ hg B h hB0 hD3
    (fun y hy => by simpa [dist_eq_norm] using hy.2)
  have hgb : ∀ y ∈ Q, ‖fderiv ℝ v y‖ ≤ κ * T / 2 * (w ^ β / w) := by
    intro y hy
    obtain ⟨e1, e2⟩ := hQw y hy
    have hy0 : 0 < cylWeight Γ₀ y := by linarith
    have e3 := h1 y (hQs hy)
    rw [norm_iteratedFDeriv_one] at e3
    have e4 : cylWeight Γ₀ y ^ β ≤ 2 ^ β * w ^ β := by
      rw [← Real.mul_rpow (by norm_num) hw0.le]
      exact Real.rpow_le_rpow hy0.le e2 hβ.le
    rw [← mul_div_assoc, le_div_iff₀ hw0]
    calc ‖fderiv ℝ v y‖ * w ≤ ‖fderiv ℝ v y‖ * (2 * cylWeight Γ₀ y) := by gcongr; linarith
      _ = 2 * (cylWeight Γ₀ y * ‖fderiv ℝ v y‖) := by ring
      _ ≤ 2 * (κ * (2 ^ β * w ^ β)) := mul_le_mul_of_nonneg_left
          (e3.trans (mul_le_mul_of_nonneg_left e4 hκ0.le)) (by norm_num)
      _ = κ * T / 2 * w ^ β := by rw [hT]; ring
  obtain ⟨b₀, hb₀, hdir⟩ := exists_dir z hz.1
  have hmain : ∀ ξ : ℂ, ‖ξ‖ < 1 / 4 → ‖A (b₀ + ξ)‖ ≤ B * h + κ * T * (w ^ β / w) / h := by
    intro ξ hξ
    have hbn : ‖b₀ + ξ‖ ≤ 1 := by linarith [norm_add_le b₀ ξ]
    set y := z + h • (b₀ + ξ) with hy
    have hyz : y - z = h • (b₀ + ξ) := by rw [hy]; abel
    have hyn : ‖y - z‖ ≤ h := by
      rw [hyz, norm_smul, Real.norm_of_nonneg hh0.le]; nlinarith
    have hyQ : y ∈ Q := ⟨hdir h hh0 hh2 ξ hξ, by simpa [dist_eq_norm] using hyn⟩
    have e1 : ‖fderiv ℝ v y - fderiv ℝ v z - A (y - z)‖ ≤ B * h * ‖y - z‖ := hTay y hyQ
    have e2 : h * ‖A (b₀ + ξ)‖ = ‖A (y - z)‖ := by
      rw [hyz, map_smul, norm_smul, Real.norm_of_nonneg hh0.le]
    have e3 : ‖A (y - z)‖ ≤ ‖fderiv ℝ v y - fderiv ℝ v z - A (y - z)‖ +
        (‖fderiv ℝ v y‖ + ‖fderiv ℝ v z‖) := by
      have : A (y - z) = (fderiv ℝ v y - fderiv ℝ v z) -
        (fderiv ℝ v y - fderiv ℝ v z - A (y - z)) := by abel
      calc ‖A (y - z)‖ = _ := congrArg norm this
        _ ≤ ‖fderiv ℝ v y - fderiv ℝ v z‖ + ‖fderiv ℝ v y - fderiv ℝ v z - A (y - z)‖ :=
          norm_sub_le _ _
        _ ≤ _ := by linarith [norm_sub_le (fderiv ℝ v y) (fderiv ℝ v z)]
    have e4 : B * h * ‖y - z‖ ≤ B * h * h := by gcongr
    have e5 := hgb y hyQ
    have e6 := hgb z hzQ
    rw [← sub_le_iff_le_add', le_div_iff₀ hh0]
    nlinarith
  have hAn := opNorm_le_of_dirs A b₀ _ hmain
  have e0 : ‖iteratedFDeriv ℝ 2 v z‖ = ‖A‖ := by
    rw [hA, ← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
  rw [e0]
  calc w ^ 2 * ‖A‖ ≤ w ^ 2 * (16 * (B * h + κ * T * (w ^ β / w) / h)) := by gcongr
    _ = 128 * K * θ * s + 16 * κ * T * q ^ 2 / (θ * s) := by
      rw [hB, hh, hq2]; exact arith1 w K θ s κ T q hw0 hθ0 hspos
    _ = q * (128 * K * θ * s₀ / P + 16 * κ * T * P / (θ * s₀)) := by
      rw [hs]; exact arith3 q K θ s₀ P κ T hq0 hθ0 hs0 (by linarith)
    _ ≤ q * (κ' / 2 + κ' / 2) := by
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hq0.le
      · rw [div_le_iff₀ (by positivity)]
        have a1 : 128 * K * θ * s₀ ≤ 128 * |K| * s₀ := by
          have : 128 * K * s₀ * θ ≤ 128 * K * s₀ * 1 := by gcongr
          have : 128 * K * s₀ ≤ 128 * |K| * s₀ := by gcongr; exact le_abs_self K
          linarith
        nlinarith
      · exact (arith2 κ' θ s₀ T P hθ0 hs0 hT0 (by linarith)).le
    _ = κ' * q := by ring

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff

theorem solution (Γ₀ : Finset ℂ) (β K : ℝ) (hβ : 0 < β)
    (κ' : ℝ) (hκ' : 0 < κ') :
    ∃ κ : ℝ, 0 < κ ∧ ∀ v : ℂ → ℂ, ContDiffOn ℝ 3 v (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) →
      (∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
        cylWeight Γ₀ z * ‖iteratedFDeriv ℝ 1 v z‖ ≤ κ * cylWeight Γ₀ z ^ β) →
      (∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), cylWeight Γ₀ z ^ 3 * ‖iteratedFDeriv ℝ 3 v z‖ ≤ K) →
      ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
        cylWeight Γ₀ z ^ 2 * ‖iteratedFDeriv ℝ 2 v z‖ ≤ κ' * cylWeight Γ₀ z ^ (β / 2) :=
  exists_weighted_second_deriv_le_of_third_deriv_le_aux Γ₀ β K hβ κ' hκ'
