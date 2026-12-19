-- Prove2me | solution 1 for PrimeGaps.chen_fixed
-- status  : ACCEPTED   (prove)
-- author  : @adnan.ahmad
-- created : 2026-12-19T00:50:18.16351+00:00
-- url     : https://prove2.me/submissions/ea20df1b-3344-43ee-91d2-ef61a7eff3bf

import Definitions.hex_22.hex_4a.Def_AhmadPrecedingGapBasics

set_option autoImplicit false
section
/-! Quantitative Chen isolation. The two analytic inputs are named propositions.
All counting is at natural cutoffs. The prime factors list counts multiplicity. -/
namespace PrimeGaps
open Finset Filter Real
noncomputable section





private theorem composite_of_factor {d n : ℕ} (h : 1 < d) (hlt : d < n) (hd : d ∣ n) :
    Composite n := by
  refine ⟨by omega,fun hp => ?_⟩
  rcases (Nat.dvd_prime hp).mp hd with hh|hh <;> omega

private theorem chen_congruence {p M : ℕ} (hp : 2*M+1 < p)
    (hq : primorial (M+1) ∣ p+1) : Isolated p M := by
  intro j hj hjM
  let d := (j+1).minFac
  have hd : d.Prime := Nat.minFac_prime (by omega)
  have hdiv : d ∣ j+1 := Nat.minFac_dvd _
  have hle : d ≤ j+1 := Nat.minFac_le (by omega)
  have hm : d ∣ primorial (M+1) := by
    unfold primorial
    exact dvd_prod_of_mem (fun z : ℕ => z) (mem_filter.mpr ⟨mem_range.mpr (by omega),hd⟩)
  have h := hm.trans hq
  constructor
  · apply composite_of_factor hd.one_lt (by omega)
    rw [show p-j = p+1-(j+1) by omega]
    exact Nat.dvd_sub h hdiv
  · apply composite_of_factor hd.one_lt (by omega)
    rw [show p+2+j = p+1+(j+1) by omega]
    exact Nat.dvd_add h hdiv




private theorem chen_count (x M : ℕ) :
    (chenAP x (primorial (M+1))).card ≤ (isolatedChen x M).card + (2*M+2) := by
  classical
  have hs : chenAP x (primorial (M+1)) ⊆ isolatedChen x M ∪ range (2*M+2) := by
    intro p hp
    obtain ⟨hx,hc,hq⟩ := mem_filter.mp hp
    apply mem_union.mpr
    by_cases large : 2*M+1 < p
    · exact Or.inl (mem_filter.mpr ⟨hx,hc,chen_congruence large hq⟩)
    · exact Or.inr (mem_range.mpr (by omega))
  have hi := (card_le_card hs).trans (card_union_le _ _)
  rwa [card_range] at hi







private theorem log_nat_top : Tendsto (fun n : ℕ => log n) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- Discarding all p ≤ 2M+1 costs o(n / log^B n) if M = O(log n). -/
private theorem absorb {M : ℕ → ℕ} {B K D : ℝ} (hk : 0 < K) (hd : 0 < D)
    (hm : ∀ᶠ n : ℕ in atTop, ((2*M n+2:ℕ):ℝ) ≤ D * log n)
    (h : ∀ᶠ n : ℕ in atTop, K*n ≤
      ((chenAP n (primorial (M n+1))).card:ℝ) * (log n)^B) :
    ChenLower M B := by
  refine ⟨K/2, by positivity, ?_⟩
  have small := (isLittleO_log_rpow_rpow_atTop (B+1) (show (0:ℝ) < 1 by norm_num)).def
    (show 0 < K/2/D by positivity)
  filter_upwards [h,hm,log_nat_top.eventually (eventually_gt_atTop 0),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually small] with n hh hM hl he
  change 0 < log n at hl
  change ‖log (n:ℝ) ^ (B+1)‖ ≤ K/2/D * ‖(n:ℝ)^(1:ℝ)‖ at he
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hl.le _),Real.rpow_one,
    Real.norm_of_nonneg (Nat.cast_nonneg _),Real.rpow_add hl,Real.rpow_one] at he
  have hpow := Real.rpow_pos_of_pos hl B
  have ha : ((chenAP n (primorial (M n+1))).card:ℝ) ≤
      ((isolatedChen n (M n)).card:ℝ) + ((2*M n+2:ℕ):ℝ) := by
    exact_mod_cast chen_count n (M n)
  have hb := mul_le_mul_of_nonneg_right (ha.trans (add_le_add_right hM _)) hpow.le
  have hc := mul_le_mul_of_nonneg_left he hd.le
  rw [← mul_assoc D (K/2/D), mul_div_cancel₀ _ hd.ne'] at hc
  apply (div_le_iff₀ hpow).mpr
  linarith

theorem chen_fixed (law : LewulisAP) (M : ℕ) :
    ChenLower (fun _ => M) 2 := by
  obtain ⟨K,hk,h⟩ := law 1 (by norm_num)
  let Q := primorial (M+1)
  have hq : (0:ℝ) < Q := by exact_mod_cast primorial_pos (M+1)
  refine absorb (K:=K/Q) (D:=((2*M+2:ℕ):ℝ)) (by positivity) (by positivity) ?_ ?_
  · filter_upwards [log_nat_top.eventually (eventually_ge_atTop 1)] with n hn
    exact le_mul_of_one_le_right (by positivity) hn
  · filter_upwards [h,log_nat_top.eventually (eventually_ge_atTop (Q:ℝ))] with n hn hl
    have hh := hn Q (primorial_pos _) (by rwa [Real.rpow_one])
    rw [Real.rpow_two,div_mul_eq_mul_div]
    apply (div_le_iff₀ hq).mpr
    change K * (n:ℝ) ≤ ((chenAP n Q).card:ℝ) * (log n)^2 * Q
    linarith






end
end PrimeGaps
end

theorem solution : PrimeGaps.LewulisAP → ∀ (M : ℕ), PrimeGaps.ChenLower (fun x => M) 2 := @PrimeGaps.chen_fixed
