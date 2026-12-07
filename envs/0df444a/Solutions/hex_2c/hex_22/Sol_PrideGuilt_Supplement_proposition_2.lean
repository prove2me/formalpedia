-- Prove2me | solution 1 for PrideGuilt.Supplement.proposition_2
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:11:06.228208+00:00
-- url     : https://prove2.me/submissions/630aafe9-f783-4203-9105-f221aafcef70

import Mathlib
import Definitions.hex_b5.hex_fd.Def_PrideGuilt_Standing
import Definitions.hex_d0.hex_8f.Def_PrideGuilt_optProfit
import Definitions.hex_e8.hex_46.Def_PrideGuilt_benchPrice
import Definitions.hex_9d.hex_93.Def_PrideGuilt_benchOpt
import Definitions.hex_96.hex_92.Def_PrideGuilt_Supplement_InOmega1
import Definitions.hex_9c.hex_39.Def_PrideGuilt_Supplement_fBar

open PrideGuilt
open PrideGuilt.Supplement

open PrideGuilt

/-- **Proposition 2 (no remanufacturing in `Ω₁`), with the base mission's demand constraint
`D ≥ 0`.**
Huang–Nguyen–Tseng–Chen–Kirshner, *Pride or Guilt?*, M&SOM 26(6) (2024), doi:10.1287/msom.2023.0721, Proposition 2, p.13 (PDF 14).

Under the standing assumptions, with `γ_P, γ_G > 0`, `γ_P ≠ γ_G` and `(γ_P, γ_G) ∈ Ω₁`:
1. for every reward `f` that induces no recycling (`τ*(f) = 0`), the pair `(p₀, f)` has
   nonnegative demand and its profit is the greatest profit over all `(p, f') ∈ ℝ²` with
   `D(p, f') ≥ 0`;
2. the optimal profit equals the benchmark profit, `Π* = Π₀` (remanufacturing is not profitable);
3. if `b₁ < b₀`, the highest affordable reward `f̄` induces no recycling, `τ*(f̄) = 0`.

**Formalization Note.** "Optimally sets `p* = p₀` without any recycling program" is stated as
`IsGreatest` of the feasible profit set at `(p₀, f)` for every `f` with `τ*(f) = 0` (such `f`
exist: `f ≤ c_r − max(γ_P, γ_G)`). No uniqueness is claimed, as on the page. `Π*` is the base
mission's `optProfit` (supremum over `D ≥ 0`). Clause 3 assumes `b₁ < b₀` because `f̄` divides
by `1 − b₁/b₀`. -/
theorem solution (P : Params) (hP : Standing P) (γP γG : ℝ) (hγP : 0 < γP) (hγG : 0 < γG)
    (hne : γP ≠ γG) (hΩ : InOmega1 P γP γG) :
    (∀ f : ℝ, tauStar P γP γG f = 0 →
        0 ≤ demand P γP γG (benchPrice P) f ∧
        IsGreatest {π : ℝ | ∃ p f' : ℝ, 0 ≤ demand P γP γG p f' ∧ π = profit P γP γG p f'}
          (profit P γP γG (benchPrice P) f)) ∧
    optProfit P γP γG = benchOpt P ∧
    (P.b1 < P.b0 → tauStar P γP γG (fBar P γG) = 0) := by
      obtain ⟨hb0, hb1, hb10, hcu, hIP, hIG, ht0, ht1, hmk⟩ := hP
      have hΩ' : P.b0 * max γP γG - P.b1 * γG ≤ P.b0 * (cr P - dc P) := by
        unfold InOmega1 at hΩ
        have h := mul_le_mul_of_nonneg_left hΩ hb0.le
        have : P.b0 * (max γP γG - P.b1 * γG / P.b0) = P.b0 * max γP γG - P.b1 * γG := by
          field_simp
        linarith
      have hM1 : γP ≤ max γP γG := le_max_left _ _
      have hM2 : γG ≤ max γP γG := le_max_right _ _
      have hkey : ∀ f, P.b1 * (Ubar P γP γG f + P.IG) + P.b0 * tauStar P γP γG f * (dc P - f) ≤ 0 := by
        intro f
        unfold Ubar tauStar
        split_ifs with h1 h2 h3 h4
        · simp [UN]
        · simp only [UR, cr] at *
          nlinarith [mul_nonneg (sub_nonneg.mpr hb10) (le_of_lt (show (max γP γG) - (P.ce - P.IP - P.IG - f) > 0 by linarith))]
        · have hmax : max γP γG = γP := max_eq_left h3.le
          rw [hmax] at h1 hΩ'
          have hd : γP - γG ≠ 0 := by linarith
          have hpos : 0 < γP - γG := by linarith
          have ht : tauM P γP γG f * (γP - γG) = f - cr P + γP := by
            unfold tauM; field_simp
          have htp : 0 < tauM P γP γG f := by
            unfold tauM; apply div_pos <;> linarith
          simp only [UR]
          have hU : f - P.ce + P.IP + (1 - tauM P γP γG f) * γP + P.IG = - tauM P γP γG f * γG := by
            simp only [cr] at ht; linarith
          rw [hU]
          have : P.b0 * (dc P - f) ≤ P.b1 * γG := by
            nlinarith
          nlinarith
        · simp only [UR, cr] at *
          nlinarith [mul_nonneg (sub_nonneg.mpr hb10) (le_of_lt (show (max γP γG) - (P.ce - P.IP - P.IG - f) > 0 by linarith))]
        · simp [UN]
      have hzero : ∀ f, tauStar P γP γG f = 0 → Ubar P γP γG f = - P.IG := by
        intro f hf
        unfold tauStar at hf
        unfold Ubar
        split_ifs at hf ⊢ with h1 h2 h3 h4
        · simp [UN]
        · norm_num at hf
        · exfalso
          have hmax : max γP γG = γP := max_eq_left h3.le
          rw [hmax] at h1
          have htp : 0 < tauM P γP γG f := by
            unfold tauM; apply div_pos <;> linarith
          linarith
        · norm_num at hf
        · simp [UN]
      set A := 1 - P.b1 * P.IG - P.b0 * P.cn with hA
      have hbench : benchProfit P (benchPrice P) * (4 * P.b0) = A ^ 2 := by
        unfold benchProfit benchDemand benchPrice
        rw [hA]; field_simp; try ring
      have hbound : ∀ p f, 0 ≤ demand P γP γG p f → profit P γP γG p f * (4 * P.b0) ≤ A ^ 2 := by
        intro p f hD
        have hk := hkey f
        unfold profit unitProfit
        unfold demand at hD ⊢
        unfold dc at hk
        set U := Ubar P γP γG f
        set τ := tauStar P γP γG f
        set u := p - (τ * (P.cu + f) + (1 - τ) * P.cn) with hu
        have hDle : 1 - P.b0 * p + P.b1 * U ≤ A - P.b0 * u := by
          rw [hA, hu]; nlinarith
        rcases le_or_gt u 0 with hu0 | hu0
        · nlinarith [mul_nonpos_of_nonneg_of_nonpos hD hu0, sq_nonneg A]
        · nlinarith [mul_le_mul_of_nonneg_right hDle hu0.le, sq_nonneg (A - 2 * P.b0 * u)]
      have hval : ∀ f, tauStar P γP γG f = 0 → profit P γP γG (benchPrice P) f = benchProfit P (benchPrice P) := by
        intro f hf
        unfold profit unitProfit demand benchProfit benchDemand
        rw [hzero f hf, hf]; ring
      have hdem : ∀ f, tauStar P γP γG f = 0 → 0 ≤ demand P γP γG (benchPrice P) f := by
        intro f hf
        unfold demand benchPrice
        rw [hzero f hf]
        have : P.b0 * ((1 - P.b1 * P.IG) / (2 * P.b0) + P.cn / 2) = ((1 - P.b1 * P.IG) + P.b0 * P.cn) / 2 := by
          field_simp; try ring
        rw [this]; linarith
      have part1 : ∀ f : ℝ, tauStar P γP γG f = 0 →
            0 ≤ demand P γP γG (benchPrice P) f ∧
            IsGreatest {π : ℝ | ∃ p f' : ℝ, 0 ≤ demand P γP γG p f' ∧ π = profit P γP γG p f'}
              (profit P γP γG (benchPrice P) f) := by
        intro f hf
        refine ⟨hdem f hf, ⟨⟨benchPrice P, f, hdem f hf, rfl⟩, ?_⟩⟩
        rintro π ⟨p, f', hD, rfl⟩
        rw [hval f hf]
        have h1 := hbound p f' hD
        have h4 : 0 < 4 * P.b0 := by linarith
        nlinarith
      have hf0 : tauStar P γP γG (cr P - max γP γG) = 0 := by
        unfold tauStar; simp
      refine ⟨part1, ?_, ?_⟩
      · have hg := (part1 _ hf0).2
        unfold optProfit
        rw [hg.csSup_eq, hval _ hf0]
        unfold benchOpt
        symm
        apply IsGreatest.csSup_eq
        refine ⟨⟨benchPrice P, ?_, rfl⟩, ?_⟩
        · unfold benchDemand benchPrice
          have : P.b0 * ((1 - P.b1 * P.IG) / (2 * P.b0) + P.cn / 2) = ((1 - P.b1 * P.IG) + P.b0 * P.cn) / 2 := by
            field_simp; try ring
          rw [this]; linarith
        · rintro π ⟨p, hD, rfl⟩
          have h4 : 0 < 4 * P.b0 := by linarith
          have : benchProfit P p * (4 * P.b0) ≤ A ^ 2 := by
            unfold benchProfit
            unfold benchDemand at hD ⊢
            nlinarith [sq_nonneg (A - 2 * P.b0 * (p - P.cn))]
          nlinarith
      · intro hlt
        have hfb : fBar P γG ≤ cr P - max γP γG := by
          unfold fBar
          apply max_le
          · unfold fP
            have hpos : 0 < 1 - P.b1 / P.b0 := by
              rw [sub_pos, div_lt_one hb0]; exact hlt
            rw [div_le_iff₀ hpos]
            have e1 : P.b1 * cr P / P.b0 = P.b1 / P.b0 * cr P := by ring
            have hq : 0 ≤ P.b1 / P.b0 := div_nonneg hb1 hb0.le
            have hdc : dc P ≤ cr P - max γP γG + P.b1 / P.b0 * max γP γG := by
              have : P.b1 / P.b0 * γG ≤ P.b1 / P.b0 * max γP γG := mul_le_mul_of_nonneg_left hM2 hq
              have h2 : P.b1 / P.b0 * γG = P.b1 * γG / P.b0 := by ring
              unfold InOmega1 at hΩ
              linarith
            nlinarith
          · unfold fM
            unfold InOmega1 at hΩ
            have : γG * P.b1 / P.b0 = P.b1 * γG / P.b0 := by ring
            linarith
        unfold tauStar
        simp [hfb]
