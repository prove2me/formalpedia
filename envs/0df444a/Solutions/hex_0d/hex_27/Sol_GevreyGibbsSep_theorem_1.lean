-- Prove2me | solution 1 for GevreyGibbsSep.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:23:17.708406+00:00
-- url     : https://prove2.me/submissions/f919b663-1661-40cd-86d7-fe6b3bd827e5

import Mathlib
import Theorems.hex_f9.hex_48.Thm_GevreyGibbsSep_theorem_4
import Theorems.hex_19.hex_f9.Thm_GevreyGibbsSep_quantum_upper_bound
import Definitions.hex_65.hex_ab.Def_GevreyGibbsSep_G14

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace GevreyGibbsSep.Main


open Real

theorem log_le_of_le (x y : ℝ) (hx : 0 < x) (h : x ≤ y) : Real.log x ≤ Real.log y :=
  Real.log_le_log hx h

set_option maxHeartbeats 1000000 in
/-- `G14 · F8` is at most `K₁ α L^{2s}`. -/
theorem key_bound (s : ℝ) (hs : 1 < s) (C₀ : ℝ) (hC₀ : 0 < C₀) (d : ℕ) (hd : 3 ≤ d)
    (α : ℝ) (hα : 9 ≤ α) (ρ : ℝ) (hρ : 0 < ρ)
    (hhi : 1 / ρ ≤ C₀ * ((d : ℝ) ^ (1 + s) * α ^ ((1 : ℝ) / d) * Real.log α ^ s))
    (ε : ℝ) (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    G14 d s α ε * F8 d s α (1 / 2) ρ ε ≤
      (1 + 2 * C₀) * ((s + 1 + (Real.log (1 + C₀) + 2 + 2 * s)) / Real.log 2) ^ s * α *
        Real.log (α * d / ε) ^ (2 * s) := by
  -- basic quantities
  set D : ℝ := (d : ℝ) with hDdef
  have hD3 : (3 : ℝ) ≤ D := by rw [hDdef]; exact_mod_cast hd
  have hD0 : 0 < D := by linarith
  have hD1 : 1 ≤ D := by linarith
  have hα0 : 0 < α := by linarith
  have hα1 : 1 ≤ α := by linarith
  set La := Real.log α with hLa
  have hLa1 : 1 ≤ La := by
    rw [hLa, ← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos 1)
    have := Real.exp_one_lt_d9; linarith
  have hLa0 : 0 < La := by linarith
  set ℓ := Real.log (1 / ε) with hℓ
  have hl2 : Real.log 2 ≤ ℓ := by
    rw [hℓ]; apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ hε]; linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hℓ0 : 0 < ℓ := lt_of_lt_of_le hlog2 hl2
  set L := Real.log (α * D / ε) with hL
  have hLge : ∀ y : ℝ, 0 < y → y ≤ α * D / ε → Real.log y ≤ L := fun y hy h =>
    Real.log_le_log hy h
  have hαDε : 54 ≤ α * D / ε := by
    rw [le_div_iff₀ hε]; nlinarith
  have hL1 : 1 ≤ L := by
    rw [hL, ← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos 1)
    have := Real.exp_one_lt_d9; linarith
  have hL0 : 0 < L := by linarith
  have hLaL : La ≤ L := hLge α hα0 (by
    rw [le_div_iff₀ hε]; nlinarith)
  have hαD1 : 1 ≤ α * D := by nlinarith
  have hℓL : ℓ ≤ L := hLge (1 / ε) (by positivity) (by
    rw [div_le_div_iff₀ hε hε]; nlinarith [mul_le_mul_of_nonneg_right hαD1 hε.le])
  have hlogDL : Real.log D ≤ L := hLge D hD0 (by
    rw [le_div_iff₀ hε]; nlinarith)
  -- X
  set X := D ^ (1 + s) * α ^ ((1 : ℝ) / D) * La ^ s with hX
  have hDs1 : 1 ≤ D ^ (1 + s) := Real.one_le_rpow hD1 (by linarith)
  have hαD1 : 1 ≤ α ^ ((1 : ℝ) / D) := Real.one_le_rpow hα1 (by positivity)
  have hLas1 : 1 ≤ La ^ s := Real.one_le_rpow hLa1 (by linarith)
  have hX1 : 1 ≤ X := by
    rw [hX]; nlinarith [mul_le_mul hDs1 hαD1 zero_le_one (by linarith)]
  -- bound on log(1 + 1/(2ρ))
  set c' := Real.log (1 + C₀) + 2 + 2 * s with hc'
  have hlogC : 0 ≤ Real.log (1 + C₀) := Real.log_nonneg (by linarith)
  have hρX : 1 + (1 / 2) / ρ ≤ (1 + C₀) * X := by
    have : (1 / 2) / ρ ≤ C₀ * X := by
      have h1 : (1/2) / ρ = (1/2) * (1 / ρ) := by ring
      rw [h1]; nlinarith
    nlinarith
  have hlogX : Real.log ((1 + C₀) * X) ≤ c' * L := by
    have hX0 : 0 < X := by linarith
    rw [Real.log_mul (by linarith) hX0.ne', hX,
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_rpow hD0, Real.log_rpow hα0, Real.log_rpow hLa0]
    have hlogLa : Real.log La ≤ L := le_trans (Real.log_le_sub_one_of_pos hLa0) (by linarith)
    have hlogα : Real.log α ≤ L := hLaL
    have h1D : (1 : ℝ) / D ≤ 1 := by rw [div_le_one hD0]; exact hD1
    have hlogD0 : 0 ≤ Real.log D := Real.log_nonneg hD1
    have hlogα0 : 0 ≤ Real.log α := le_of_lt hLa0
    have t1 : s * Real.log D ≤ s * L := by
      apply mul_le_mul_of_nonneg_left hlogDL; linarith
    have t2 : (1 : ℝ) / D * Real.log α ≤ L := by
      calc (1 : ℝ) / D * Real.log α ≤ 1 * Real.log α := by
            apply mul_le_mul_of_nonneg_right h1D hlogα0
        _ ≤ L := by linarith
    have t3 : s * Real.log La ≤ s * L := by
      apply mul_le_mul_of_nonneg_left hlogLa; linarith
    have t4 : Real.log (1 + C₀) ≤ Real.log (1 + C₀) * L := by nlinarith
    have e : c' * L = Real.log (1 + C₀) * L + 2 * L + 2 * (s * L) := by rw [hc']; ring
    rw [e]
    have e2 : Real.log (1 + C₀) + ((1 + s) * Real.log D + 1 / D * Real.log α + s * Real.log La)
        = Real.log (1 + C₀) + Real.log D + s * Real.log D + 1 / D * Real.log α
          + s * Real.log La := by ring
    rw [e2]
    linarith
  set B := D * s + Real.log (α * (1 + (1 / 2) / ρ) / ε) with hB
  have hB_le : B ≤ D * ((s + 1 + c') * L) := by
    have hpos : 0 < 1 + (1 / 2) / ρ := by positivity
    have e1 : Real.log (α * (1 + (1 / 2) / ρ) / ε)
        = Real.log (α / ε) + Real.log (1 + (1 / 2) / ρ) := by
      rw [show α * (1 + (1 / 2) / ρ) / ε = (α / ε) * (1 + (1 / 2) / ρ) by ring,
        Real.log_mul (by positivity) hpos.ne']
    have e2 : Real.log (α / ε) ≤ L := hLge _ (by positivity) (by
      rw [div_le_div_iff₀ hε hε]
      nlinarith [mul_le_mul_of_nonneg_left hD1 (mul_nonneg hα0.le hε.le)])
    have e3 : Real.log (1 + (1 / 2) / ρ) ≤ c' * L :=
      le_trans (Real.log_le_log hpos hρX) hlogX
    have hc'0 : 0 ≤ c' := by rw [hc']; linarith
    rw [hB, e1]
    have : D * s ≤ D * s * L := by nlinarith [mul_pos hD0 (by linarith : (0:ℝ) < s)]
    have : L ≤ D * L := by nlinarith
    have : c' * L ≤ D * (c' * L) := by nlinarith [mul_nonneg hc'0 hL0.le]
    nlinarith
  have hB0 : 0 ≤ B := by
    rw [hB]
    have : 0 ≤ Real.log (α * (1 + (1 / 2) / ρ) / ε) := Real.log_nonneg (by
      rw [le_div_iff₀ hε]
      have : 1 ≤ 1 + (1/2)/ρ := by have : 0 < (1/2)/ρ := by positivity
                                   linarith
      nlinarith)
    have : 0 ≤ D * s := by positivity
    linarith
  have hB1 : 1 ≤ B := by
    rw [hB]
    have : 0 ≤ Real.log (α * (1 + (1 / 2) / ρ) / ε) := Real.log_nonneg (by
      rw [le_div_iff₀ hε]
      have : 1 ≤ 1 + (1/2)/ρ := by have : 0 < (1/2)/ρ := by positivity
                                   linarith
      nlinarith)
    nlinarith
  have hBs : B ^ s ≤ D ^ s * ((s + 1 + c') ^ s * L ^ s) := by
    have hc'0 : 0 ≤ c' := by rw [hc']; linarith
    calc B ^ s ≤ (D * ((s + 1 + c') * L)) ^ s :=
          Real.rpow_le_rpow hB0 hB_le (by linarith)
      _ = D ^ s * ((s + 1 + c') ^ s * L ^ s) := by
          rw [Real.mul_rpow hD0.le (by positivity), Real.mul_rpow (by linarith) hL0.le]
  -- bound on P
  have hP : 1 + ((D + 1 / 2) / ρ) * B ^ s ≤
      (1 + 2 * C₀) * (D ^ (2 + s) * α ^ ((1 : ℝ) / D) * La ^ s) * B ^ s := by
    have hBs1 : 1 ≤ B ^ s := Real.one_le_rpow hB1 (by linarith)
    have hD2s : D ^ (2 + s) = D * D ^ (1 + s) := by
      rw [show (2 : ℝ) + s = 1 + (1 + s) by ring, Real.rpow_add hD0, Real.rpow_one]
    have hY1 : 1 ≤ D ^ (2 + s) * α ^ ((1 : ℝ) / D) * La ^ s := by
      rw [hD2s]
      have : 1 ≤ D * D ^ (1 + s) := by nlinarith
      nlinarith [mul_le_mul this hαD1 zero_le_one (by linarith)]
    have h1 : (D + 1 / 2) / ρ ≤ 2 * C₀ * (D ^ (2 + s) * α ^ ((1 : ℝ) / D) * La ^ s) := by
      have : (D + 1 / 2) / ρ = (D + 1/2) * (1 / ρ) := by ring
      rw [this, hD2s]
      calc (D + 1 / 2) * (1 / ρ) ≤ (2 * D) * (C₀ * X) := by
            apply mul_le_mul (by linarith) hhi (by positivity) (by positivity)
        _ = 2 * C₀ * (D * D ^ (1 + s) * α ^ ((1 : ℝ) / D) * La ^ s) := by rw [hX]; ring
    have hBs0 : 0 ≤ B ^ s := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h1 hBs0, mul_le_mul hY1 hBs1 zero_le_one (by linarith)]
  -- assemble
  have hG : G14 d s α ε = α ^ ((1 : ℝ) / 2 - 1 / D) / (D ^ ((5 : ℝ) / 2 + 2 * s) * ℓ ^ (s + 2)) := rfl
  have hF : F8 d s α (1 / 2) ρ ε = Real.sqrt (α * D) * (1 + ((D + 1 / 2) / ρ) * B ^ s) * ℓ ^ 2 := rfl
  rw [hG, hF]
  have hsq : Real.sqrt (α * D) = α ^ ((1 : ℝ) / 2) * D ^ ((1 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, Real.mul_rpow hα0.le hD0.le]
  rw [hsq]
  have hGpos : 0 ≤ α ^ ((1 : ℝ) / 2 - 1 / D) / (D ^ ((5 : ℝ) / 2 + 2 * s) * ℓ ^ (s + 2)) := by
    positivity
  calc α ^ ((1 : ℝ) / 2 - 1 / D) / (D ^ ((5 : ℝ) / 2 + 2 * s) * ℓ ^ (s + 2)) *
        (α ^ ((1 : ℝ) / 2) * D ^ ((1 : ℝ) / 2) * (1 + (D + 1 / 2) / ρ * B ^ s) * ℓ ^ 2)
      ≤ α ^ ((1 : ℝ) / 2 - 1 / D) / (D ^ ((5 : ℝ) / 2 + 2 * s) * ℓ ^ (s + 2)) *
        (α ^ ((1 : ℝ) / 2) * D ^ ((1 : ℝ) / 2) *
          ((1 + 2 * C₀) * (D ^ (2 + s) * α ^ ((1 : ℝ) / D) * La ^ s) *
            (D ^ s * ((s + 1 + c') ^ s * L ^ s))) * ℓ ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ hGpos
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine le_trans hP ?_
        apply mul_le_mul_of_nonneg_left hBs (by positivity)
    _ = (1 + 2 * C₀) * (s + 1 + c') ^ s * α * La ^ s * L ^ s / ℓ ^ s := by
        have eα : α ^ ((1 : ℝ) / 2 - 1 / D) * α ^ ((1 : ℝ) / 2) * α ^ ((1 : ℝ) / D) = α := by
          rw [← Real.rpow_add hα0, ← Real.rpow_add hα0]
          rw [show (1 : ℝ) / 2 - 1 / D + 1 / 2 + 1 / D = 1 by ring, Real.rpow_one]
        have eD : D ^ ((1 : ℝ) / 2) * D ^ (2 + s) * D ^ s = D ^ ((5 : ℝ) / 2 + 2 * s) := by
          rw [← Real.rpow_add hD0, ← Real.rpow_add hD0]; congr 1; ring
        have eℓ : ℓ ^ (s + 2) = ℓ ^ s * ℓ ^ 2 := by
          rw [Real.rpow_add hℓ0]; norm_cast
        rw [eℓ, ← eD]
        conv_rhs => rw [← eα]
        have : 0 < ℓ ^ s := by positivity
        have : 0 < D ^ ((1 : ℝ) / 2) := by positivity
        have : 0 < D ^ (2 + s) := by positivity
        have : 0 < D ^ s := by positivity
        field_simp
    _ ≤ (1 + 2 * C₀) * ((s + 1 + c') / Real.log 2) ^ s * α * L ^ (2 * s) := by
        rw [Real.div_rpow (by linarith) hlog2.le]
        have hLas : La ^ s ≤ L ^ s := Real.rpow_le_rpow hLa0.le hLaL (by linarith)
        have hl : Real.log 2 ^ s ≤ ℓ ^ s := Real.rpow_le_rpow hlog2.le hl2 (by linarith)
        have hL2s : L ^ (2 * s) = L ^ s * L ^ s := by
          rw [show 2 * s = s + s by ring, Real.rpow_add hL0]
        rw [hL2s]
        have hl2s : 0 < Real.log 2 ^ s := by positivity
        have hc0 : 0 ≤ (1 + 2 * C₀) * (s + 1 + c') ^ s * α := by
          have : 0 ≤ s + 1 + c' := by rw [hc']; linarith
          positivity
        rw [div_le_iff₀ (by positivity)]
        have : (1 + 2 * C₀) * ((s + 1 + c') ^ s / Real.log 2 ^ s) * α * (L ^ s * L ^ s) * ℓ ^ s
            = ((1 + 2 * C₀) * (s + 1 + c') ^ s * α) * (L ^ s * L ^ s) * (ℓ ^ s / Real.log 2 ^ s) := by
          field_simp
        rw [this]
        have h1 : 1 ≤ ℓ ^ s / Real.log 2 ^ s := by rw [le_div_iff₀ hl2s]; linarith
        have hLs0 : 0 ≤ L ^ s := by positivity
        calc (1 + 2 * C₀) * (s + 1 + c') ^ s * α * La ^ s * L ^ s
            ≤ (1 + 2 * C₀) * (s + 1 + c') ^ s * α * L ^ s * L ^ s := by gcongr
          _ = ((1 + 2 * C₀) * (s + 1 + c') ^ s * α) * (L ^ s * L ^ s) * 1 := by ring
          _ ≤ _ := by gcongr


/-- The arithmetic of conjunct (14). -/
theorem ratio_bound (s : ℝ) (hs : 1 < s) (C₀ : ℝ) (hC₀ : 0 < C₀) (Cq : ℝ) (hCq : 0 < Cq) (mq : ℕ)
    (ε₀ : ℝ) (hε₀ : ε₀ < 1 / 2) (d : ℕ) (hd : 2 * s < (d : ℝ)) (α : ℝ)
    (hα : 1 + 4 / (1 / 2 - ε₀) ≤ α) (ρ : ℝ) (hρ : 0 < ρ)
    (hhi : 1 / ρ ≤ C₀ * ((d : ℝ) ^ (1 + s) * α ^ ((1 : ℝ) / d) * Real.log α ^ s))
    (ε : ℝ) (hε : 0 < ε) (hεε₀ : ε ≤ ε₀) (T : ℝ) (hT0 : 0 ≤ T)
    (hT : T ≤ Cq * F8 d s α (1 / 2) ρ ε * Real.log (α * d / ε) ^ mq) :
    (1 - 2 * ε₀) / 18 / (Cq * ((1 + 2 * C₀) *
        ((s + 1 + (Real.log (1 + C₀) + 2 + 2 * s)) / Real.log 2) ^ s))
      * G14 d s α ε / Real.log (α * d / ε) ^ (mq + 2 * ⌈s⌉₊) * T
      ≤ (1 - 2 * ε₀) / 16 * (α - 1) := by
  set K₁ := (1 + 2 * C₀) * ((s + 1 + (Real.log (1 + C₀) + 2 + 2 * s)) / Real.log 2) ^ s with hK₁
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc'0 : 0 < s + 1 + (Real.log (1 + C₀) + 2 + 2 * s) := by
    have := Real.log_nonneg (show (1:ℝ) ≤ 1 + C₀ by linarith); linarith
  have hK₁0 : 0 < K₁ := by rw [hK₁]; positivity
  have hγ : 0 < 1 / 2 - ε₀ := by linarith
  have hε₀0 : 0 < ε₀ := lt_of_lt_of_le hε hεε₀
  have hα9 : 9 ≤ α := by
    have : 8 ≤ 4 / (1 / 2 - ε₀) := by
      rw [le_div_iff₀ hγ]; linarith
    linarith
  have hd3 : 3 ≤ d := by
    have : (2 : ℝ) < d := by linarith
    have : 2 < d := by exact_mod_cast this
    omega
  have hε2 : ε < 1 / 2 := by linarith
  have hkey := key_bound s hs C₀ hC₀ d hd3 α hα9 ρ hρ hhi ε hε hε2
  rw [← hK₁] at hkey
  set L := Real.log (α * d / ε) with hL
  have hD3 : (3 : ℝ) ≤ d := by exact_mod_cast hd3
  have hL1 : 1 ≤ L := by
    rw [hL, ← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos 1)
    have h54 : 54 ≤ α * d / ε := by
      rw [le_div_iff₀ hε]; nlinarith
    have := Real.exp_one_lt_d9; linarith
  have hL0 : 0 < L := by linarith
  have hG0 : 0 ≤ G14 d s α ε := by
    unfold G14
    have : 0 < Real.log (1 / ε) := Real.log_pos (by rw [lt_div_iff₀ hε]; linarith)
    positivity
  have hF0 : 0 ≤ F8 d s α (1 / 2) ρ ε := by
    unfold F8
    have : 0 ≤ (d : ℝ) * s + Real.log (α * (1 + 1 / 2 / ρ) / ε) := by
      have : 0 ≤ Real.log (α * (1 + 1 / 2 / ρ) / ε) := Real.log_nonneg (by
        rw [le_div_iff₀ hε]
        have : 1 ≤ 1 + 1/2/ρ := by have : 0 < 1/2/ρ := by positivity
                                   linarith
        nlinarith)
      have : 0 ≤ (d : ℝ) * s := by positivity
      linarith
    positivity
  have hL2s : L ^ (2 * s) ≤ L ^ (2 * ⌈s⌉₊) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hL1
    push_cast
    have := Nat.le_ceil s; linarith
  have hLpow : L ^ (mq + 2 * ⌈s⌉₊) = L ^ mq * L ^ (2 * ⌈s⌉₊) := by rw [pow_add]
  have hLmq : 0 < L ^ mq := by positivity
  have hL2c : 0 < L ^ (2 * ⌈s⌉₊) := by positivity
  -- main chain
  have step1 : G14 d s α ε * T ≤ Cq * K₁ * α * L ^ mq * L ^ (2 * ⌈s⌉₊) := by
    calc G14 d s α ε * T ≤ G14 d s α ε * (Cq * F8 d s α (1 / 2) ρ ε * L ^ mq) :=
          mul_le_mul_of_nonneg_left hT hG0
      _ = Cq * L ^ mq * (G14 d s α ε * F8 d s α (1 / 2) ρ ε) := by ring
      _ ≤ Cq * L ^ mq * (K₁ * α * L ^ (2 * s)) := by
          apply mul_le_mul_of_nonneg_left hkey (by positivity)
      _ ≤ Cq * L ^ mq * (K₁ * α * L ^ (2 * ⌈s⌉₊)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_left hL2s (by positivity)
      _ = Cq * K₁ * α * L ^ mq * L ^ (2 * ⌈s⌉₊) := by ring
  rw [hLpow]
  have hden : 0 < L ^ mq * L ^ (2 * ⌈s⌉₊) := by positivity
  have hcr : 0 ≤ (1 - 2 * ε₀) / 18 / (Cq * K₁) := by
    apply div_nonneg (by linarith) (by positivity)
  calc (1 - 2 * ε₀) / 18 / (Cq * K₁) * G14 d s α ε / (L ^ mq * L ^ (2 * ⌈s⌉₊)) * T
      = (1 - 2 * ε₀) / 18 / (Cq * K₁) * (G14 d s α ε * T) / (L ^ mq * L ^ (2 * ⌈s⌉₊)) := by ring
    _ ≤ (1 - 2 * ε₀) / 18 / (Cq * K₁) * (Cq * K₁ * α * L ^ mq * L ^ (2 * ⌈s⌉₊))
          / (L ^ mq * L ^ (2 * ⌈s⌉₊)) := by
        apply div_le_div_of_nonneg_right _ hden.le
        exact mul_le_mul_of_nonneg_left step1 hcr
    _ = (1 - 2 * ε₀) / 18 * α := by
        field_simp
    _ ≤ (1 - 2 * ε₀) / 16 * (α - 1) := by nlinarith

end GevreyGibbsSep.Main

open GevreyGibbsSep in
theorem solution :
    ∀ s : ℝ, 1 < s →
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ c₀ ≤ C₀ ∧
    ∃ Cq : ℝ, ∃ mq : ℕ, 0 < Cq ∧
    ∀ ε₀ : ℝ, ε₀ < 1 / 2 →
    ∃ cr : ℝ, ∃ mr : ℕ, 0 < cr ∧
    ∀ d : ℕ, 2 * s < (d : ℝ) →
    ∀ α : ℝ, 1 + 4 / (1 / 2 - ε₀) ≤ α →
    ∀ ρ : ℝ, 0 < ρ →
      c₀ * ((d : ℝ) ^ (1 + s) * α ^ ((1 : ℝ) / d) * Real.log α ^ s) ≤ 1 / ρ →
      1 / ρ ≤ C₀ * ((d : ℝ) ^ (1 + s) * α ^ ((1 : ℝ) / d) * Real.log α ^ s) →
    ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      (∀ k : ℕ∞, ENNReal.ofReal ((1 - 2 * ε₀) / 16 * (α - 1))
          ≤ (Ncl d k (GibbsClass d s α (1 / 2) ρ) ε : ℝ≥0∞)) ∧
      ∃ (W : Type) (T : ℕ) (A : ℝ → FirstOrderQAlg d W T),
        (∀ β : ℝ, 0 < β → ∀ E : (Fin d → ℝ) → ℝ,
            (fun x => β * E x) ∈ GibbsClass d s α (1 / 2) ρ →
            tv (qOutputLaw (A β) E) (gibbs (fun x => β * E x)) ≤ ε) ∧
        (T : ℝ) ≤ Cq * F8 d s α (1 / 2) ρ ε * Real.log (α * d / ε) ^ mq ∧
        ∀ k : ℕ∞, ENNReal.ofReal (cr * G14 d s α ε / Real.log (α * d / ε) ^ mr * T)
            ≤ (Ncl d k (GibbsClass d s α (1 / 2) ρ) ε : ℝ≥0∞) := by
  intro s hs
  obtain ⟨c₀, C₀, hc₀, hcC, h4⟩ := theorem_4 s hs
  have hC₀ : 0 < C₀ := lt_of_lt_of_le hc₀ hcC
  obtain ⟨Cq, mq, hCq, hq⟩ := quantum_upper_bound s hs (1 / c₀) (by positivity)
  refine ⟨c₀, C₀, hc₀, hcC, Cq, mq, hCq, ?_⟩
  intro ε₀ hε₀
  set K₁ := (1 + 2 * C₀) * ((s + 1 + (Real.log (1 + C₀) + 2 + 2 * s)) / Real.log 2) ^ s with hK₁
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc'0 : 0 < s + 1 + (Real.log (1 + C₀) + 2 + 2 * s) := by
    have := Real.log_nonneg (show (1:ℝ) ≤ 1 + C₀ by linarith); linarith
  have hK₁0 : 0 < K₁ := by rw [hK₁]; positivity
  refine ⟨(1 - 2 * ε₀) / 18 / (Cq * K₁), mq + 2 * ⌈s⌉₊, by
    apply div_pos (by linarith) (by positivity), ?_⟩
  intro d hd α hα ρ hρ hlo hhi ε hε hεε₀
  have H1 := fun k => h4 d hd ε₀ hε₀ α hα ρ hρ hlo hhi ε hε hεε₀ k
  have hγ : 0 < 1 / 2 - ε₀ := by linarith
  have hε₀0 : 0 < ε₀ := lt_of_lt_of_le hε hεε₀
  have hα9 : 9 ≤ α := by
    have : 8 ≤ 4 / (1 / 2 - ε₀) := by
      rw [le_div_iff₀ hγ]; linarith
    linarith
  have hd0 : 0 < d := by
    have : (0 : ℝ) < d := by linarith
    exact_mod_cast this
  have hD1 : (1 : ℝ) ≤ d := by exact_mod_cast hd0
  -- ρ d ≤ 1/c₀
  have hρd : ρ * d ≤ 1 / c₀ := by
    have hX : (d : ℝ) ≤ (d : ℝ) ^ (1 + s) * α ^ ((1 : ℝ) / d) * Real.log α ^ s := by
      have h1 : (d : ℝ) ≤ (d : ℝ) ^ (1 + s) := by
        calc (d : ℝ) = (d : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (d : ℝ) ^ (1 + s) := Real.rpow_le_rpow_of_exponent_le hD1 (by linarith)
      have h2 : 1 ≤ α ^ ((1 : ℝ) / d) := Real.one_le_rpow (by linarith) (by positivity)
      have hLa : 1 ≤ Real.log α := by
        rw [← Real.log_exp 1]
        apply Real.log_le_log (Real.exp_pos 1)
        have := Real.exp_one_lt_d9; linarith
      have h3 : 1 ≤ Real.log α ^ s := Real.one_le_rpow hLa (by linarith)
      have h0 : 0 ≤ (d : ℝ) := by positivity
      calc (d : ℝ) ≤ (d : ℝ) ^ (1 + s) := h1
        _ ≤ (d : ℝ) ^ (1 + s) * α ^ ((1 : ℝ) / d) := le_mul_of_one_le_right (by positivity) h2
        _ ≤ _ := le_mul_of_one_le_right (by positivity) h3
    have : c₀ * d ≤ 1 / ρ := le_trans (mul_le_mul_of_nonneg_left hX hc₀.le) hlo
    rw [le_div_iff₀ hc₀]
    rw [le_div_iff₀ hρ] at this
    nlinarith
  obtain ⟨W, T, A, hacc, hT⟩ := hq d hd0 α (by linarith) ρ hρ hρd ε hε (by linarith)
  refine ⟨H1, W, T, A, hacc, hT, fun k => le_trans ?_ (H1 k)⟩
  apply ENNReal.ofReal_le_ofReal
  have := Main.ratio_bound s hs C₀ hC₀ Cq hCq mq ε₀ hε₀ d hd α hα ρ hρ hhi ε hε hεε₀ (T : ℝ)
    (Nat.cast_nonneg _) hT
  rw [← hK₁] at this
  exact this
