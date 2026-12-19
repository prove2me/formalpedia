-- Prove2me | solution 1 for CommittedLiquidity.BreakEven.market_prices_unique
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-18T16:45:39.598626+00:00
-- url     : https://prove2.me/submissions/1074f08d-fb8a-4556-a2da-68b9c84e9ea6

import Mathlib
import Definitions.hex_24.hex_57.Def_CommittedLiquidity_BreakEven_Model

namespace P1CL
open CommittedLiquidity.BreakEven

lemma wB_add_wG (p : Params) (M : ℕ) (t : ℝ) (h : 0 < (t - p.θB) ^ M + p.κ * (t - p.θG) ^ M) :
    p.ωB M t + p.ωG M t = 1 := by
  unfold Params.ωB Params.ωG
  rw [← add_div, div_self h.ne']

lemma wB_anti (p : Params) (M : ℕ) (hκ : 0 ≤ p.κ) (hBG : p.θB < p.θG) {t1 t2 : ℝ}
    (h1 : p.θG < t1) (h12 : t1 ≤ t2) : p.ωB M t2 ≤ p.ωB M t1 := by
  unfold Params.ωB
  have a1 : 0 < (t1 - p.θB) ^ M := pow_pos (by linarith) M
  have a2 : 0 < (t2 - p.θB) ^ M := pow_pos (by linarith) M
  have b1 : 0 ≤ (t1 - p.θG) ^ M := pow_nonneg (by linarith) M
  have b2 : 0 ≤ (t2 - p.θG) ^ M := pow_nonneg (by linarith) M
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have key : (t2 - p.θB) ^ M * (t1 - p.θG) ^ M ≤ (t1 - p.θB) ^ M * (t2 - p.θG) ^ M := by
    rw [← mul_pow, ← mul_pow]
    apply pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith))
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left key hκ]

end P1CL

open CommittedLiquidity.BreakEven P1CL in
theorem solution (p : Params) (hp : p.Standing) :
    ∀ M ∈ ({1, 2} : Finset ℕ),
      StrictAntiOn (p.Pi M) (Set.Icc p.Plow (p.q * p.D2)) ∧
      ∃! P, p.IsBreakEven M P := by
  obtain ⟨hEF, hrD, hq1, hB0, hBG, hα0, hα1, hlow, hD1F, hqbig, hbar⟩ := hp
  intro M _
  have hGD : p.θG < p.D2 := hlow .G
  have hBD : p.θB < p.D2 := hlow .B
  set X := (1 - p.E - p.F) * p.rD with hX
  have hX0 : 0 < X := mul_pos hEF (by linarith)
  have hD1 : p.D1 = p.q * X := by simp only [Params.D1, hX]; ring
  have hD2 : p.D2 = X + p.F := by simp only [Params.D2, hX]
  have hD2pos : 0 < p.D2 := by linarith
  have hq : 1 / 2 < p.q := by
    have : 0 < p.θG / (2 * p.D2) := div_pos (by linarith) (by linarith)
    linarith
  have hD1pos : 0 < p.D1 := by rw [hD1]; nlinarith
  have hqD1 : p.q * p.D1 < p.D2 / 2 := by
    rw [hD1, hD2]; nlinarith
  have hPlow : p.Plow = (p.θB + p.D2) / 2 := rfl
  have hc : p.q * p.D1 < p.Plow := by rw [hPlow]; linarith
  have hlohi : p.Plow < p.q * p.D2 := by
    rw [hPlow]
    have : p.θG / (2 * p.D2) * p.D2 = p.θG / 2 := by field_simp
    nlinarith
  have hκ : 0 ≤ p.κ := by
    unfold Params.κ
    exact mul_nonneg (div_nonneg hα0.le (by linarith)) (sq_nonneg _)
  have hqD1pos : 0 < p.q * p.D1 := mul_pos (by linarith) hD1pos
  -- θstar facts
  have hθ : ∀ P, p.q * p.D1 < P → p.θstar P = (p.D2 - p.D1) * P / (P - p.q * p.D1) := by
    intro P hP
    have hP0 : 0 < P := by linarith
    unfold Params.θstar
    rw [one_sub_div hP0.ne']
    field_simp
  have hDD : 0 < p.D2 - p.D1 := by rw [hD1, hD2]; nlinarith
  have hθge : ∀ P, p.q * p.D1 < P → P ≤ p.q * p.D2 → p.D2 ≤ p.θstar P := by
    intro P hP hP2
    rw [hθ P hP, le_div_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hP2 hD1pos.le]
  have hθanti : ∀ P1 P2, p.q * p.D1 < P1 → P1 ≤ P2 → p.θstar P2 ≤ p.θstar P1 := by
    intro P1 P2 h1 h12
    rw [hθ P1 h1, hθ P2 (by linarith), div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left h12 (mul_nonneg hDD.le (by nlinarith : (0:ℝ) ≤ p.q * p.D1))]
  have hden : ∀ t, p.θG < t → 0 < (t - p.θB) ^ M + p.κ * (t - p.θG) ^ M := by
    intro t ht
    have : 0 < (t - p.θB) ^ M := pow_pos (by linarith) M
    have : 0 ≤ p.κ * (t - p.θG) ^ M := mul_nonneg hκ (pow_nonneg (by linarith) M)
    linarith
  -- rewrite Pi
  have hPi : ∀ P, p.q * p.D1 < P → P ≤ p.q * p.D2 →
      p.Pi M P = (p.θstar P + p.θG) / 2 - p.ωB M (p.θstar P) * (p.θG - p.θB) / 2 - P := by
    intro P hP hP2
    have ht := hθge P hP hP2
    have hs := wB_add_wG p M (p.θstar P) (hden _ (by linarith))
    unfold Params.Pi Params.πs Params.lower
    have : p.ωG M (p.θstar P) = 1 - p.ωB M (p.θstar P) := by linarith
    rw [this]; ring
  have hanti : StrictAntiOn (p.Pi M) (Set.Icc p.Plow (p.q * p.D2)) := by
    intro P1 h1 P2 h2 h12
    have h1' : p.q * p.D1 < P1 := by linarith [h1.1]
    have h2' : p.q * p.D1 < P2 := by linarith [h2.1]
    rw [hPi P1 h1' h1.2, hPi P2 h2' h2.2]
    have e1 := hθanti P1 P2 h1' h12.le
    have e2 := wB_anti p M hκ hBG (by linarith [hθge P2 h2' h2.2]) e1
    nlinarith
  refine ⟨hanti, ?_⟩
  -- existence by IVT
  have hcont : ContinuousOn (p.Pi M) (Set.Icc p.Plow (p.q * p.D2)) := by
    have hθc : ContinuousOn (fun P => p.θstar P) (Set.Icc p.Plow (p.q * p.D2)) := by
      have : Set.EqOn (fun P => p.θstar P) (fun P => (p.D2 - p.D1) * P / (P - p.q * p.D1))
          (Set.Icc p.Plow (p.q * p.D2)) := fun P hP => hθ P (by linarith [hP.1])
      refine ContinuousOn.congr ?_ this
      apply ContinuousOn.div (by fun_prop) (by fun_prop)
      intro P hP; linarith [hP.1]
    have hpos : ∀ P ∈ Set.Icc p.Plow (p.q * p.D2), p.θG < p.θstar P := fun P hP =>
      lt_of_lt_of_le hGD (hθge P (by linarith [hP.1]) hP.2)
    have hdc : ∀ P ∈ Set.Icc p.Plow (p.q * p.D2),
        (p.θstar P - p.θB) ^ M + p.κ * (p.θstar P - p.θG) ^ M ≠ 0 :=
      fun P hP => (hden _ (hpos P hP)).ne'
    unfold Params.Pi Params.ωB Params.ωG Params.πs Params.lower
    apply ContinuousOn.add
    · apply ContinuousOn.mul
      · exact ContinuousOn.div (by fun_prop) (by fun_prop) hdc
      · fun_prop
    · apply ContinuousOn.mul
      · exact ContinuousOn.div (by fun_prop) (by fun_prop) hdc
      · fun_prop
  have hlo : 0 ≤ p.Pi M p.Plow := by
    rw [hPi _ hc hlohi.le]
    have ht := hθge _ hc hlohi.le
    have hw1 : p.ωB M (p.θstar p.Plow) ≤ 1 := by
      unfold Params.ωB
      rw [div_le_one (hden _ (by linarith))]
      have : 0 ≤ p.κ * (p.θstar p.Plow - p.θG) ^ M := mul_nonneg hκ (pow_nonneg (by linarith) M)
      linarith
    have := mul_le_mul_of_nonneg_right hw1 (by linarith : (0:ℝ) ≤ p.θG - p.θB)
    linarith [hPlow]
  have hhi : p.Pi M (p.q * p.D2) < 0 := by
    have h1 : p.q * p.D1 < p.q * p.D2 := by linarith
    rw [hPi _ h1 le_rfl]
    have hθq : p.θstar (p.q * p.D2) = p.D2 := by
      rw [hθ _ h1]
      have : p.q * p.D2 - p.q * p.D1 = p.q * (p.D2 - p.D1) := by ring
      rw [this]
      have : 0 < p.q := by linarith
      field_simp
    rw [hθq]
    have hw0 : 0 ≤ p.ωB M p.D2 := by
      unfold Params.ωB
      exact div_nonneg (pow_nonneg (by linarith) M) (hden _ hGD).le
    have e1 : p.θG / (2 * p.D2) * p.D2 = p.θG / 2 := by field_simp
    have e2 := mul_lt_mul_of_pos_right hqbig hD2pos
    have e3 := mul_nonneg hw0 (by linarith : (0:ℝ) ≤ p.θG - p.θB)
    rw [add_mul, e1] at e2
    linarith
  obtain ⟨P, hPI, hP0⟩ := intermediate_value_Icc' hlohi.le hcont ⟨hhi.le, hlo⟩
  refine ⟨P, ⟨hPI.1, lt_of_le_of_ne hPI.2 ?_, hP0⟩, ?_⟩
  · rintro rfl; linarith
  · rintro P' ⟨h1, h2, h3⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := hanti ⟨h1, h2.le⟩ hPI h; linarith
    · have := hanti hPI ⟨h1, h2.le⟩ h; linarith
