-- Prove2me | solution 1 for syracuse_primitive_word_rotation_denominator
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-12T00:48:07.504561+00:00
-- url     : https://prove2.me/submissions/55eae8fe-f5a1-4dbf-826a-4ae77fbfda87

import Mathlib
import Definitions.hex_86.hex_45.Def_syracuseOffsetMod
import Theorems.hex_4e.hex_77.Thm_CollatzPade_log_two_log_three_separation

/-!
# One-sided bounds for the period of a Syracuse word

The logarithms are enclosed by Taylor sums with a proved remainder. For two
neighboring rationals the determinant identity controls every integer pair
between the prescribed period bounds, including nonprimitive multiples.
-/

set_option autoImplicit false

namespace SyracuseCapacity

/-- A rational enclosure of the natural logarithm of two. -/
lemma log_two_bounds :
    (0.69314718055994530941 : ℝ) < Real.log 2 ∧
    Real.log 2 < 0.69314718055994530942 := by
  have h := Real.sum_range_sub_log_div_le
    (x := (1 / 3 : ℝ)) (by norm_num) 24
  have ha : (1 + (1 / 3 : ℝ)) / (1 - 1 / 3) = 2 := by norm_num
  rw [ha, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)] at h
  have hlo := (abs_le.mp h).1
  have hhi := (abs_le.mp h).2
  norm_num [Finset.sum_range_succ] at hlo hhi
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

/-- The corresponding enclosure of the natural logarithm of three. -/
lemma log_three_bounds :
    (1.09861228866810969139 : ℝ) < Real.log 3 ∧
    Real.log 3 < 1.09861228866810969140 := by
  have h := Real.sum_range_sub_log_div_le
    (x := (1 / 2 : ℝ)) (by norm_num) 36
  have ha : (1 + (1 / 2 : ℝ)) / (1 - 1 / 2) = 3 := by norm_num
  rw [ha, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h
  have hlo := (abs_le.mp h).1
  have hhi := (abs_le.mp h).2
  norm_num [Finset.sum_range_succ] at hlo hhi
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

/-- Logarithmic excess of the dyadic denominator over the ternary numerator. -/
noncomputable def excess (H p : ℕ) : ℝ :=
  (H : ℝ) * Real.log 2 - (p : ℝ) * Real.log 3

/-- Two adjacent fractions of determinant one bound all positive excesses below
the sum of their denominators. -/
lemma excess_lower_of_neighbors (a b c d H p : ℕ)
    (hb : 0 < b) (hc : c * b = a * d + 1)
    (ha : excess a b < 0) (hd : 0 < excess c d)
    (hp : p < b + d) (hpos : 0 < excess H p) :
    excess c d ≤ excess H p := by
  let A : ℤ := (H : ℤ) * b - (a : ℤ) * p
  let B : ℤ := (c : ℤ) * p - (d : ℤ) * H
  have hdetZ : (c : ℤ) * b = (a : ℤ) * d + 1 := by exact_mod_cast hc
  have hu : (c : ℤ) * b - (a : ℤ) * d = 1 := by linarith only [hdetZ]
  have hj : (p : ℤ) = B * b + A * d := by
    calc
      (p : ℤ) = (p : ℤ) * ((c : ℤ) * b - (a : ℤ) * d) := by rw [hu, mul_one]
      _ = _ := by dsimp [A, B]; ring
  have hi : (H : ℤ) = B * a + A * c := by
    calc
      (H : ℤ) = (H : ℤ) * ((c : ℤ) * b - (a : ℤ) * d) := by rw [hu, mul_one]
      _ = _ := by dsimp [A, B]; ring
  have hAR : (A : ℝ) = (H : ℝ) * b - (a : ℝ) * p := by
    dsimp [A]
    push_cast
    rfl
  have hArewrite : (A : ℝ) * Real.log 2 =
      (b : ℝ) * excess H p + (p : ℝ) * (-excess a b) := by
    rw [hAR]
    unfold excess
    ring
  have habR : (0 : ℝ) < b := by exact_mod_cast hb
  have hppR : (0 : ℝ) ≤ p := by positivity
  have hlg : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hAr_pos : (0 : ℝ) < A := by
    by_contra hn
    have hz := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) hlg.le
    rw [hArewrite] at hz
    exact (not_lt_of_ge hz)
      (add_pos_of_pos_of_nonneg (mul_pos habR hpos) (mul_nonneg hppR (neg_pos.mpr ha).le))
  have hApos : (0 : ℤ) < A := by exact_mod_cast hAr_pos
  have hAone : (1 : ℤ) ≤ A := by omega
  have hAd : (d : ℤ) ≤ A * d := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hAone (show (0 : ℤ) ≤ d by positivity)
  have hBnonpos : B ≤ 0 := by
    by_contra hn
    have hBpos : 0 < B := lt_of_not_ge hn
    have hBone : (1 : ℤ) ≤ B := by omega
    have hBb : (b : ℤ) ≤ B * b := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hBone (show (0 : ℤ) ≤ b by positivity)
    have hq := add_le_add hBb hAd
    rw [← hj] at hq
    have hpr : (p : ℤ) < (b : ℤ) + d := by exact_mod_cast hp
    exact (not_lt_of_ge hq) hpr
  have hjR : (p : ℝ) = (B : ℝ) * b + (A : ℝ) * d := by exact_mod_cast hj
  have hiR : (H : ℝ) = (B : ℝ) * a + (A : ℝ) * c := by exact_mod_cast hi
  have hform : excess H p =
      (A : ℝ) * excess c d + (B : ℝ) * excess a b := by
    unfold excess
    rw [hjR, hiR]
    ring
  have hAoneR : (1 : ℝ) ≤ A := by exact_mod_cast hAone
  have hBnonposR : (B : ℝ) ≤ 0 := by exact_mod_cast hBnonpos
  have hfirst : excess c d ≤ (A : ℝ) * excess c d := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hAoneR hd.le
  have hBterm := mul_nonneg_of_nonpos_of_nonpos hBnonposR ha.le
  rw [hform]
  exact hfirst.trans (le_add_of_nonneg_right hBterm)

/-- A period below the stated threshold has an explicit lower bound on its excess.
The two integer vectors need only straddle the logarithmic slope. -/
lemma excess_above {H p : ℕ} (hpos : 0 < excess H p)
    (a b c d : ℕ) (hb : 0 < b) (hc : c * b = a * d + 1)
    (hp : p < b + d) (t : ℝ) (ht : 0 < t)
    (ha : (a : ℝ) * 0.69314718055994530942 < (b : ℝ) * 1.09861228866810969139)
    (hd : t < (c : ℝ) * 0.69314718055994530941 - (d : ℝ) * 1.09861228866810969140) :
    t < excess H p := by
  obtain ⟨l, u⟩ := log_two_bounds
  obtain ⟨m, v⟩ := log_three_bounds
  have ha' : excess a b < 0 := by
    unfold excess
    exact sub_neg.mpr ((mul_le_mul_of_nonneg_left u.le (Nat.cast_nonneg _)).trans_lt
      (ha.trans_le (mul_le_mul_of_nonneg_left m.le (Nat.cast_nonneg _))))
  have hd' : t < excess c d :=
    hd.trans_le (sub_le_sub (mul_le_mul_of_nonneg_left l.le (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left v.le (Nat.cast_nonneg _)))
  exact hd'.trans_le (excess_lower_of_neighbors a b c d H p hb hc ha' (ht.trans hd') hp hpos)

/-- After the first refinement, even the smallest possible excess forces a low entry. -/
lemma excess_second {H p : ℕ} (hpos : 0 < excess H p) (hp : p < 10590737) :
    1 / 16000000 < excess H p := by
  exact excess_above hpos 16785921 10590737 301994 190537 (by decide) (by decide)
    (by omega) _ (by norm_num) (by norm_num) (by norm_num)

/-- Below period 190537 the accumulated reciprocals must support several low entries. -/
lemma excess_short {H p : ℕ} (hpos : 0 < excess H p) (hp : p < 190537) :
    1 / 280000 < excess H p := by
  exact excess_above hpos 176251 111202 125743 79335 (by decide) (by decide)
    (by omega) _ (by norm_num) (by norm_num) (by norm_num)

/-- Even 25 entries at the baseline cannot supply this much excess. -/
lemma excess_small {H p : ℕ} (hpos : 0 < excess H p) (hp : p < 79335) :
    25 / 2310000 < excess H p := by
  exact excess_above hpos 50508 31867 75235 47468 (by decide) (by decide)
    (by omega) _ (by norm_num) (by norm_num) (by norm_num)

/-- Below the previous convergent even thirty baseline reciprocals are insufficient. -/
lemma excess_tiny {H p : ℕ} (hpos : 0 < excess H p) (hp : p < 47468) :
    30 / 2310000 < excess H p := by
  exact excess_above hpos 50508 31867 24727 15601 (by decide) (by decide)
    (by omega) _ (by norm_num) (by norm_num) (by norm_num)

end SyracuseCapacity

/-!
# Logarithmic excess at larger period scales

Two ratios close to one give short Taylor enclosures with narrow error bounds.
The enclosing pairs of rational slopes then bound positive excess at each scale.
-/

set_option autoImplicit false

namespace SyracuseCapacity

/-- A rational enclosure of the logarithm of `256/243`. -/
private theorem log_ratio_two_three :
    (0.052116001139014018361630787052784021366548285768294774291968407759677509664512890478827841902689 : ℝ) <
      Real.log (256 / 243) ∧
    Real.log (256 / 243) < 0.052116001139014018361630787052784021366548285768294774291968407759677509664512890478827841902690 := by
  have h := Real.sum_range_sub_log_div_le (x := (13 / 499 : ℝ)) (by norm_num) 31
  have harg : (1 + (13 / 499 : ℝ)) / (1 - 13 / 499) = 256 / 243 := by norm_num
  rw [harg, abs_of_pos (by norm_num : (0 : ℝ) < 13 / 499)] at h
  norm_num [Finset.sum_range_succ] at h
  obtain ⟨hlo, hhi⟩ := abs_le.mp h
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

/-- A rational enclosure of the logarithm of `531441/524288`. -/
private theorem log_ratio_three_two :
    (0.013551033378355417815532535364953662335384141028143592523411823275452701199108005971985844832830 : ℝ) <
      Real.log (531441 / 524288) ∧
    Real.log (531441 / 524288) < 0.013551033378355417815532535364953662335384141028143592523411823275452701199108005971985844832831 := by
  have h := Real.sum_range_sub_log_div_le (x := (7153 / 1055729 : ℝ)) (by norm_num) 23
  have harg : (1 + (7153 / 1055729 : ℝ)) / (1 - 7153 / 1055729) = 531441 / 524288 := by norm_num
  rw [harg, abs_of_pos (by norm_num : (0 : ℝ) < 7153 / 1055729)] at h
  norm_num [Finset.sum_range_succ] at h
  obtain ⟨hlo, hhi⟩ := abs_le.mp h
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

/-- Combine two logarithms of ratios to enclose the logarithms of two and three. -/
private theorem log_bounds_refined :
    ((0.693147180559945309417232121458176568075500134360255254120680009493393621969694715605863326996 : ℝ) < Real.log 2 ∧
      Real.log 2 < 0.693147180559945309417232121458176568075500134360255254120680009493393621969694715605863326997) ∧
    ((1.098612288668109691395245236922525704647490557822749451734694333637494293218608966873615754813 : ℝ) < Real.log 3 ∧
      Real.log 3 < 1.098612288668109691395245236922525704647490557822749451734694333637494293218608966873615754814) := by
  have hB : Real.log (256 / 243) = 8 * Real.log 2 - 5 * Real.log 3 := by
    rw [show (256 : ℝ) / 243 = (2 : ℝ)^8 / 3^5 by norm_num,
      Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    norm_num
  have hC : Real.log (531441 / 524288) = 12 * Real.log 3 - 19 * Real.log 2 := by
    rw [show (531441 : ℝ) / 524288 = (3 : ℝ)^12 / 2^19 by norm_num,
      Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    norm_num
  obtain ⟨hBlo, hBhi⟩ := log_ratio_two_three
  obtain ⟨hClo, hChi⟩ := log_ratio_three_two
  constructor
  · exact ⟨by linarith only [hB, hC, hBlo, hClo], by linarith only [hB, hC, hBhi, hChi]⟩
  · exact ⟨by linarith only [hB, hC, hBlo, hClo], by linarith only [hB, hC, hBhi, hChi]⟩

/-- An adjacent pair of slopes gives a uniform lower bound using the refined logarithm intervals. -/
private theorem excess_above_refined {H p : ℕ} (hpos : 0 < excess H p)
    (a b c d : ℕ) (hb : 0 < b) (hdet : c * b = a * d + 1)
    (hp : p < b + d) (bound : ℝ) (hbound : 0 < bound)
    (ha : (a : ℝ) * 0.693147180559945309417232121458176568075500134360255254120680009493393621969694715605863326997 <
      (b : ℝ) * 1.098612288668109691395245236922525704647490557822749451734694333637494293218608966873615754813)
    (hd : bound < (c : ℝ) * 0.693147180559945309417232121458176568075500134360255254120680009493393621969694715605863326996 -
      (d : ℝ) * 1.098612288668109691395245236922525704647490557822749451734694333637494293218608966873615754814) :
    bound < excess H p := by
  obtain ⟨⟨l₂, u₂⟩, ⟨l₃, u₃⟩⟩ := log_bounds_refined
  have hneg : excess a b < 0 := by
    unfold excess
    exact sub_neg.mpr ((mul_le_mul_of_nonneg_left u₂.le (Nat.cast_nonneg _)).trans_lt
      (ha.trans_le (mul_le_mul_of_nonneg_left l₃.le (Nat.cast_nonneg _))))
  have hlarge : bound < excess c d :=
    hd.trans_le (sub_le_sub (mul_le_mul_of_nonneg_left l₂.le (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left u₃.le (Nat.cast_nonneg _)))
  exact hlarge.trans_le (excess_lower_of_neighbors a b c d H p hb hdet hneg
    (hbound.trans hlarge) hp hpos)

/-- Positive excess for periods below `2^147` is greater than `2⁻¹⁵⁰`. -/
theorem excess_wide {H p : ℕ} (hpos : 0 < excess H p) (hp : p < 2 ^ 147) :
    (1 : ℝ) / 2 ^ 150 < excess H p := by
  exact excess_above_refined hpos 400150092122719341414742538102872703744992097
    252466599014583305866715048411999465710443694 49640751450516424688384944890954638315952916
    31319827079776296150692564373472726097745399 (by decide) (by decide)
    (hp.trans_le (by decide)) _ (by positivity) (by norm_num) (by norm_num)

/-- Positive excess for periods below `2^69` is greater than `2⁻⁷⁵`. -/
theorem excess_medium {H p : ℕ} (hpos : 0 < excess H p) (hp : p < 2 ^ 69) :
    (1 : ℝ) / 2 ^ 75 < excess H p := by
  exact excess_above_refined hpos 12261796429850908150604 7736332199829210068325
    325919355854421968365 205632218873398596256 (by decide) (by decide)
    (hp.trans_le (by decide)) _ (by positivity) (by norm_num) (by norm_num)

/-- Positive excess for periods below `2^39` is greater than `2⁻⁴¹`. -/
theorem excess_close {H p : ℕ} (hpos : 0 < excess H p) (hp : p < 2 ^ 39) :
    (1 : ℝ) / 2 ^ 41 < excess H p := by
  exact excess_above_refined hpos 1193652440098 753110839881 217976794617 137528045312
    (by decide) (by decide) (hp.trans_le (by decide)) _ (by positivity) (by norm_num) (by norm_num)

end SyracuseCapacity

/-!
# Bounds on the dyadic gap

A lower bound on the logarithmic excess bounds the ratio of the dyadic
denominator to the gap between the dyadic and ternary powers.
-/

namespace SyracuseFactors

/-- An excess above `1 / M` bounds the dyadic power by `M + 1` times the gap. -/
private theorem power_le_of_excess (H p M : ℕ) (hg : 3 ^ p < 2 ^ H) (hM : 0 < M)
    (hsep : (1 : ℝ) / (M : ℝ) < SyracuseCapacity.excess H p) :
    2 ^ H ≤ (M + 1) * (2 ^ H - 3 ^ p) := by
  have htwo : (0 : ℝ) < 2 ^ H := by positivity
  have hthree : (0 : ℝ) < 3 ^ p := by positivity
  have hMReal : (0 : ℝ) < M := by exact_mod_cast hM
  have hlog : Real.log ((2 : ℝ) ^ H / 3 ^ p) = SyracuseCapacity.excess H p := by
    rw [SyracuseCapacity.excess, Real.log_div htwo.ne' hthree.ne', Real.log_pow, Real.log_pow]
  have hle := Real.log_le_sub_one_of_pos (div_pos htwo hthree)
  rw [hlog] at hle
  have hratio : (1 : ℝ) / M < ((2 : ℝ) ^ H - 3 ^ p) / 3 ^ p := by
    rw [sub_div, div_self hthree.ne']
    exact hsep.trans_le hle
  have hreal : (3 : ℝ) ^ p < ((2 : ℝ) ^ H - 3 ^ p) * (M : ℝ) := by
    simpa only [one_mul] using (div_lt_div_iff₀ hMReal hthree).mp hratio
  have hcast : ((3 ^ p : ℕ) : ℝ) ≤ ((M * (2 ^ H - 3 ^ p) : ℕ) : ℝ) := by
    simpa only [Nat.cast_mul, Nat.cast_sub hg.le, Nat.cast_pow, Nat.cast_ofNat, mul_comm] using
      hreal.le
  have hnat : 3 ^ p ≤ M * (2 ^ H - 3 ^ p) := by exact_mod_cast hcast
  calc
    2 ^ H = (2 ^ H - 3 ^ p) + 3 ^ p := (Nat.sub_add_cancel hg.le).symm
    _ ≤ (2 ^ H - 3 ^ p) + M * (2 ^ H - 3 ^ p) := Nat.add_le_add_left hnat _
    _ = (M + 1) * (2 ^ H - 3 ^ p) := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- Bound the dyadic power in terms of the gap, using sharper bounds at small periods. -/
theorem dyadic_gap (H p : ℕ) (hp : 0 < p) (hg : 3 ^ p < 2 ^ H)
    (hsep : 1 / ((2 : ℝ) ^ 100 * (p : ℝ) ^ 75) < SyracuseCapacity.excess H p) :
    (p < 2 ^ 23 → 2 ^ H ≤ 2 ^ 24 * (2 ^ H - 3 ^ p)) ∧
    (p < 2 ^ 39 → 2 ^ H ≤ 2 ^ 42 * (2 ^ H - 3 ^ p)) ∧
    2 ^ H ≤ (2 ^ 101 * p ^ 75) * (2 ^ H - 3 ^ p) := by
  have hpReal : (0 : ℝ) < p := by exact_mod_cast hp
  have hpos : 0 < SyracuseCapacity.excess H p :=
    (by positivity : 0 < 1 / ((2 : ℝ) ^ 100 * (p : ℝ) ^ 75)).trans hsep
  refine ⟨?_, ?_, ?_⟩
  · intro hsmall
    have hsep' := SyracuseCapacity.excess_second hpos (hsmall.trans_le (by decide))
    have h := power_le_of_excess H p 16000000 hg (by decide)
      (by simpa only [Nat.cast_ofNat] using hsep')
    exact h.trans (Nat.mul_le_mul_right _ (by decide : 16000000 + 1 ≤ 2 ^ 24))
  · intro hsmall
    have hsep' := SyracuseCapacity.excess_close hpos hsmall
    have h := power_le_of_excess H p (2 ^ 41) hg (by positivity)
      (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hsep')
    exact h.trans (Nat.mul_le_mul_right _ (by decide : 2 ^ 41 + 1 ≤ 2 ^ 42))
  · have hM : 0 < (2 : ℕ) ^ 100 * p ^ 75 := by positivity
    have h := power_le_of_excess H p (2 ^ 100 * p ^ 75) hg hM
      (by simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hsep)
    have hfactor : 2 ^ 100 * p ^ 75 + 1 ≤ 2 ^ 101 * p ^ 75 := by
      calc
        _ ≤ (2 : ℕ) ^ 100 * p ^ 75 + 2 ^ 100 * p ^ 75 := Nat.add_le_add_left hM _
        _ = _ := by rw [show (2 : ℕ) ^ 101 = 2 ^ 100 + 2 ^ 100 by rw [pow_succ, mul_two],
          Nat.add_mul]
    exact h.trans (Nat.mul_le_mul_right _ hfactor)

end SyracuseFactors

/-!
# A height bound from the discrepancy of a cyclic word

Scale each term in the affine constant by three. The upper prefix
discrepancy then controls every scaled term by the same power of two.
All exponent comparisons use only natural numbers.
-/

set_option autoImplicit false

namespace SyracuseFactors

/-- Raising to the period converts a bound on prefix sums into a bound on powers. -/
lemma prefix_powers {p H k s L : ℕ} (hp : 0 < p) (hg : 3^p < 2^H)
    (hk : k ≤ p) (hs : p*s ≤ k*H + p*L) :
    2^s * 3^(p-k) ≤ 2^(H+L) := by
  have hcancel : H * (p-k) + k * H = H*p := by
    rw [mul_comm k H, ← mul_add, Nat.sub_add_cancel hk]
  have he : s*p + H*(p-k) ≤ (H+L)*p := by
    rw [mul_comm s p, add_mul, mul_comm L p]
    omega
  have hpow : (2^s * 3^(p-k))^p ≤ (2^(H+L))^p := by
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm (p-k) p, pow_mul 3]
    calc
      _ ≤ 2^(s*p) * (2^H)^(p-k) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hg.le _)
      _ = 2^(s*p + H*(p-k)) := by rw [pow_add, pow_mul 2 H]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) he
  by_contra! h
  exact (Nat.pow_lt_pow_left h hp.ne').not_ge hpow

/-- Multiply by an arbitrary initial dyadic scale to run the induction on suffixes. -/
private lemma scaled_constant (u : List ℕ) (z B : ℕ)
    (h : ∀ k < u.length, z * 2^(u.take k).sum * 3^(u.length-k) ≤ B) :
    3*z*syracuseAffineConstant u ≤ u.length * B := by
  induction u generalizing z with
  | nil => simp [syracuseAffineConstant]
  | cons a u ih =>
    have hh := h 0 (by simp)
    simp only [List.take_zero, List.sum_nil, pow_zero, mul_one, Nat.sub_zero,
      List.length_cons, pow_succ] at hh
    have htail := ih (z * 2^a) (by
      intro k hk
      have hk' := h (k+1) (by simpa only [List.length_cons, Nat.add_lt_add_iff_right] using hk)
      simpa only [List.take_succ_cons, List.sum_cons, List.length_cons,
        Nat.add_sub_add_right, pow_add, mul_assoc] using hk')
    rw [syracuseAffineConstant, List.length_cons]
    calc
      _ = z*(3^u.length*3) + 3*(z*2^a)*syracuseAffineConstant u := by ring
      _ ≤ B + u.length*B := Nat.add_le_add hh htail
      _ = _ := by ring

/-- Every prefix controlled by the same discrepancy gives a uniform affine bound. -/
theorem affine_cap (u : List ℕ) (L : ℕ)
    (hg : 3^u.length < 2^u.sum)
    (h : ∀ k < u.length, u.length * (u.take k).sum ≤ k * u.sum + u.length * L) :
    3 * syracuseAffineConstant u ≤ u.length * 2^(u.sum + L) := by
  have hp : 0 < u.length := List.length_pos_iff.mpr (by
    intro he
    simp [he] at hg)
  have hb := scaled_constant u 1 (2^(u.sum+L)) (by
    intro k hk
    rw [one_mul]
    exact prefix_powers hp hg hk.le (h k hk))
  rwa [mul_one] at hb

end SyracuseFactors

/-!
# Scores for factors of a mechanical word

Prefix sums in a factor differ from the zero-phase prefix sums by binary
carries. Each carry is monotone in the phase, so their sum distinguishes
the carry vectors and hence the factors.
-/

set_option autoImplicit false

namespace SyracuseFactors

/-- The lower mechanical word of slope `H / p`, indexed from zero. -/
def mechanicalLetter (p H i : ℕ) : ℕ := (i + 1) * H / p - i * H / p

/-- The extra unit in the prefix quotient at the given phase. -/
private def prefixCarry (p H phase s : ℕ) : ℕ := (phase + (s * H) % p) / p

/-- The number of prefixes of length at most `t` that carry at the start `i`. -/
def mechanicalScore (p H t i : ℕ) : ℕ :=
  ∑ k ∈ Finset.range t, prefixCarry p H ((i * H) % p) (k + 1)

/-- At a phase strictly below the denominator a prefix can carry at most once. -/
private theorem prefixCarry_le_one {p H phase s : ℕ} (hp : 0 < p) (hr : phase < p) :
    prefixCarry p H phase s ≤ 1 := by
  unfold prefixCarry
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul hp).mpr
  have hs := Nat.mod_lt (s * H) hp
  omega

/-- There are at most `t + 1` possible scores for length-`t` factors. -/
theorem mechanicalScore_le (p H t i : ℕ) (hp : 0 < p) : mechanicalScore p H t i ≤ t := by
  calc
    _ ≤ ∑ _k ∈ Finset.range t, (1 : ℕ) :=
      Finset.sum_le_sum (fun _ _ => prefixCarry_le_one hp (Nat.mod_lt _ hp))
    _ = _ := by simp

/-- The floor of a sum splits into the two floors and their carry. -/
private theorem prefix_quotient {p : ℕ} (hp : 0 < p) (H i s : ℕ) :
    (i + s) * H / p = i * H / p + s * H / p + prefixCarry p H ((i * H) % p) s := by
  have hsplit : (i + s) * H =
      (i * H % p + s * H % p) + p * (i * H / p + s * H / p) := by
    calc
      (i + s) * H = i * H + s * H := by ring
      _ = (i * H % p + p * (i * H / p)) + (s * H % p + p * (s * H / p)) :=
        congrArg₂ (· + ·) (Nat.mod_add_div (i * H) p).symm (Nat.mod_add_div (s * H) p).symm
      _ = _ := by ring
  rw [hsplit, Nat.add_mul_div_left _ _ hp]
  unfold prefixCarry
  ac_rfl

/-- Equal sums of pointwise ordered carries imply equality at every coordinate. -/
private theorem prefixCarry_eq_of_order {p H t r u : ℕ} (hphase : r ≤ u)
    (hscore : (∑ k ∈ Finset.range t, prefixCarry p H r (k + 1)) =
      ∑ k ∈ Finset.range t, prefixCarry p H u (k + 1)) {k : ℕ} (hk : k < t) :
    prefixCarry p H r (k + 1) = prefixCarry p H u (k + 1) := by
  have hle (a : ℕ) : prefixCarry p H r (a + 1) ≤ prefixCarry p H u (a + 1) :=
    Nat.div_le_div_right (Nat.add_le_add_right hphase _)
  by_contra hne
  have hlt := Finset.sum_lt_sum (fun a _ => hle a)
    ⟨k, Finset.mem_range.mpr hk, lt_of_le_of_ne (hle k) hne⟩
  exact (ne_of_lt hlt) hscore

/-- Equal scores identify every mechanical letter in the two factors. -/
theorem mechanicalLetter_eq_of_score {p H t i j : ℕ} (hp : 0 < p)
    (hscore : mechanicalScore p H t i = mechanicalScore p H t j) {k : ℕ} (hk : k < t) :
    mechanicalLetter p H (i + k) = mechanicalLetter p H (j + k) := by
  let r := (i * H) % p
  let u := (j * H) % p
  have heq (s : ℕ) (hs : s ≤ t) : prefixCarry p H r s = prefixCarry p H u s := by
    cases s with
    | zero =>
      have hr : r < p := Nat.mod_lt _ hp
      have hu : u < p := Nat.mod_lt _ hp
      simp only [prefixCarry, zero_mul, Nat.zero_mod, Nat.add_zero,
        Nat.div_eq_of_lt hr, Nat.div_eq_of_lt hu]
    | succ s =>
      rcases le_total r u with hru | hur
      · exact prefixCarry_eq_of_order hru hscore (by omega)
      · exact (prefixCarry_eq_of_order hur hscore.symm (by omega)).symm
  have hkcarry := heq k hk.le
  have hscarry := heq (k + 1) (Nat.succ_le_of_lt hk)
  unfold mechanicalLetter
  rw [Nat.add_assoc, Nat.add_assoc, prefix_quotient hp H i (k + 1), prefix_quotient hp H i k,
    prefix_quotient hp H j (k + 1), prefix_quotient hp H j k]
  change i * H / p + (k + 1) * H / p + prefixCarry p H r (k + 1) -
      (i * H / p + k * H / p + prefixCarry p H r k) =
    j * H / p + (k + 1) * H / p + prefixCarry p H u (k + 1) -
      (j * H / p + k * H / p + prefixCarry p H u k)
  rw [hkcarry, hscarry]
  omega

end SyracuseFactors

/-!
# Prefix discrepancy of an edited mechanical word

The shortfall on the complementary arc is bounded by the number of edited
letters because the reference letters are at most two and the actual letters
are positive. Subtracting the complementary bound controls the prefix.
-/

set_option autoImplicit false

namespace SyracuseFactors

/-- The number of positions different from the mechanical word of the same mean. -/
def edits (w : List ℕ) : ℕ :=
  ((Finset.range w.length).filter (fun i =>
    w.getD i 0 ≠ (i + 1) * w.sum / w.length - i * w.sum / w.length)).card

/-- A letter of the word, extended periodically over the natural cut indices. -/
private def cyclicLetter (w : List ℕ) (i : ℕ) : ℕ := w.getD (i % w.length) 0

/-- The sum of `k` consecutive actual letters starting at cut `i`. -/
private def arcSum (w : List ℕ) (i k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, cyclicLetter w (i + j)

/-- Indexing every position gives the sum of a list. -/
private theorem list_sum_eq_index_sum (w : List ℕ) :
    w.sum = ∑ j ∈ Finset.range w.length, w.getD j 0 := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.sum_cons, List.getD_cons_zero, List.getD_cons_succ, ih, add_comm]

/-- The periodic sum agrees with the corresponding prefix of the rotated word. -/
private theorem arcSum_eq_take {w : List ℕ} (hp : 0 < w.length) (i : ℕ) {k : ℕ}
    (hk : k ≤ w.length) : arcSum w i k = ((w.rotate i).take k).sum := by
  have hlen : ((w.rotate i).take k).length = k := by
    rw [List.length_take, List.length_rotate, min_eq_left hk]
  rw [list_sum_eq_index_sum, hlen]
  unfold arcSum
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j < ((w.rotate i).take k).length := by rw [hlen]; exact Finset.mem_range.mp hj
  rw [List.getD_eq_getElem _ 0 hj', List.getElem_take]
  simp only [cyclicLetter, List.getElem_rotate, Nat.add_comm j i,
    List.getD_eq_getElem w 0 (Nat.mod_lt _ hp)]

/-- Reducing a mechanical index modulo its denominator leaves the letter unchanged. -/
private theorem mechanicalLetter_mod {p : ℕ} (hp : 0 < p) (H i : ℕ) :
    mechanicalLetter p H i = mechanicalLetter p H (i % p) := by
  let r := i % p
  let q := i / p
  have hsplit : i = r + p * q := (Nat.mod_add_div i p).symm
  have hquot (s : ℕ) : (s + p * q) * H / p = s * H / p + q * H := by
    rw [show (s + p * q) * H = s * H + p * (q * H) by ring, Nat.add_mul_div_left _ _ hp]
  unfold mechanicalLetter
  conv_lhs => rw [hsplit]
  rw [show r + p * q + 1 = (r + 1) + p * q by omega, hquot, hquot]
  change (r + 1) * H / p + q * H - (r * H / p + q * H) = (r + 1) * H / p - r * H / p
  omega

/-- A mechanical letter is at most two when the mean is less than two. -/
private theorem mechanicalLetter_le_two {p H : ℕ} (hp : 0 < p) (hmean : H < 2 * p) (i : ℕ) :
    mechanicalLetter p H i ≤ 2 := by
  have hi := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (i * H / p))
  have hbound : (i + 1) * H < (i * H / p + 3) * p := by
    calc
      _ = i * H + H := by ring
      _ < (i * H / p + 1) * p + 2 * p := Nat.add_lt_add hi hmean
      _ = _ := by ring
  have hdiv := (Nat.div_lt_iff_lt_mul hp).mpr hbound
  unfold mechanicalLetter
  omega

/-- Mechanical letters telescope to the increment of the cumulative quotient. -/
private theorem sum_mechanicalLetter (p H i k : ℕ) :
    (∑ j ∈ Finset.range k, mechanicalLetter p H (i + j)) = (i + k) * H / p - i * H / p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    unfold mechanicalLetter
    rw [Nat.add_assoc]
    have h₁ : i * H / p ≤ (i + k) * H / p := by
      apply Nat.div_le_div_right
      exact Nat.mul_le_mul_right H (by omega)
    have h₂ : (i + k) * H / p ≤ (i + (k + 1)) * H / p := by
      apply Nat.div_le_div_right
      exact Nat.mul_le_mul_right H (by omega)
    omega

/-- A mechanical arc, increased by one, dominates its length times the mean. -/
private theorem mul_length_le_mechanical {p : ℕ} (hp : 0 < p) (H i k : ℕ) :
    k * H ≤ p * ((∑ j ∈ Finset.range k, mechanicalLetter p H (i + j)) + 1) := by
  rw [sum_mechanicalLetter]
  have h₁ : i * H / p + k * H / p ≤ (i + k) * H / p := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    rw [add_mul, add_mul i k H]
    exact add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
  have h₂ : k * H < (k * H / p + 1) * p :=
    (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (k * H / p))
  calc
    _ ≤ (k * H / p + 1) * p := h₂.le
    _ ≤ ((i + k) * H / p - i * H / p + 1) * p := Nat.mul_le_mul_right _ (by omega)
    _ = _ := mul_comm _ _

/-- The indicator that an original index is an edited position. -/
private def editIndicator (w : List ℕ) (r : ℕ) : ℕ :=
  if w.getD r 0 ≠ mechanicalLetter w.length w.sum r then 1 else 0

/-- A cyclic arc of length at most one lap encounters at most `edits w` edits. -/
private theorem sum_editIndicator_le {w : List ℕ} (hp : 0 < w.length) (i : ℕ) {k : ℕ}
    (hk : k ≤ w.length) :
    (∑ j ∈ Finset.range k, editIndicator w ((i + j) % w.length)) ≤ edits w := by
  unfold editIndicator edits
  rw [← Finset.card_filter]
  apply Finset.card_le_card_of_injOn (fun j : ℕ => (i + j) % w.length)
  · intro j hj
    have hbad := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hp), hbad⟩
  · intro a ha b hb he
    have ha' := (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1).trans_le hk
    have hb' := (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1).trans_le hk
    have hmod : Nat.ModEq w.length (a + i) (b + i) := by
      change (a + i) % w.length = (b + i) % w.length
      rwa [add_comm a i, add_comm b i]
    have hc := Nat.ModEq.add_right_cancel' i hmod
    change a % w.length = b % w.length at hc
    rwa [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at hc

/-- An actual positive letter falls short of its reference by at most one edit. -/
private theorem mechanicalLetter_le_with_edit {w : List ℕ} (hp : 0 < w.length)
    (hpositive : ∀ a ∈ w, 0 < a) (hmean : w.sum < 2 * w.length) (i : ℕ) :
    mechanicalLetter w.length w.sum i ≤ cyclicLetter w i + editIndicator w (i % w.length) := by
  let r := i % w.length
  rw [mechanicalLetter_mod hp w.sum i]
  change mechanicalLetter w.length w.sum r ≤ w.getD r 0 + editIndicator w r
  have hr : r < w.length := Nat.mod_lt _ hp
  have ha : 0 < w.getD r 0 := hpositive _ (by
    rw [List.getD_eq_getElem w 0 hr]
    exact List.getElem_mem hr)
  unfold editIndicator
  by_cases he : w.getD r 0 = mechanicalLetter w.length w.sum r
  · rw [if_neg (not_not_intro he), add_zero, he]
  · rw [if_pos he]
    exact (mechanicalLetter_le_two hp hmean r).trans (by omega)

/-- The complementary arc controls the excess of an edited prefix over the mean. -/
theorem edit_prefix_bound (w : List ℕ) (hpositive : ∀ a ∈ w, 0 < a)
    (hmean : w.sum < 2 * w.length) (i k : ℕ) (hk : k ≤ w.length) :
    w.length * ((w.rotate i).take k).sum ≤ k * w.sum + w.length * (edits w + 1) := by
  have hp : 0 < w.length := by omega
  let m := w.length - k
  have hm : m ≤ w.length := Nat.sub_le _ _
  have hlen : k + m = w.length := Nat.add_sub_of_le hk
  have hwhole : arcSum w i w.length = w.sum := by
    rw [arcSum_eq_take hp i le_rfl, ← List.length_rotate w i, List.take_length]
    exact (List.rotate_perm w i).sum_eq
  have harcs : arcSum w i k + arcSum w (i + k) m = w.sum := by
    rw [← hwhole, ← hlen]
    unfold arcSum
    rw [Finset.sum_range_add]
    simp only [Nat.add_assoc]
  have hmech : (∑ j ∈ Finset.range m, mechanicalLetter w.length w.sum (i + k + j)) ≤
      arcSum w (i + k) m + edits w := by
    calc
      _ ≤ ∑ j ∈ Finset.range m, (cyclicLetter w (i + k + j) +
          editIndicator w ((i + k + j) % w.length)) :=
        Finset.sum_le_sum (fun j _ => mechanicalLetter_le_with_edit hp hpositive hmean (i + k + j))
      _ ≤ _ := by
        rw [Finset.sum_add_distrib]
        exact Nat.add_le_add_left (sum_editIndicator_le hp (i + k) hm) _
  have hlower : m * w.sum ≤ w.length * (arcSum w (i + k) m + edits w + 1) :=
    (mul_length_le_mechanical hp w.sum (i + k) m).trans
      (Nat.mul_le_mul_left _ (Nat.succ_le_succ hmech))
  have hbound : w.length * arcSum w i k + w.length * arcSum w (i + k) m ≤
      (k * w.sum + w.length * (edits w + 1)) + w.length * arcSum w (i + k) m := by
    calc
      _ = w.length * w.sum := by rw [← mul_add, harcs]
      _ = k * w.sum + m * w.sum := by rw [← add_mul, hlen]
      _ ≤ k * w.sum + w.length * (arcSum w (i + k) m + edits w + 1) := Nat.add_le_add_left hlower _
      _ = _ := by ring
  rw [← arcSum_eq_take hp i hk]
  exact Nat.add_le_add_iff_right.mp hbound

end SyracuseFactors

/-!
# Balance and the mechanical rotation

A maximum of the centered prefix walk gives a rotation whose prefixes lie
below the mean. If equal-length factors differ by at most one, conservation
of their sums identifies these prefixes with the lower mechanical word.
-/

set_option autoImplicit false

namespace SyracuseFactors

/-- The sum of a window read in the periodic extension of the word. -/
private def windowSum (w : List ℕ) (i k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, w.getD ((i + j) % w.length) 0

/-- The sum of a list agrees with the sum over its valid positions. -/
private theorem sum_indexed_letters (v : List ℕ) :
    v.sum = ∑ j ∈ Finset.range v.length, v.getD j 0 := by
  induction v with
  | nil => simp
  | cons a v ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.sum_cons, List.getD_cons_zero, List.getD_cons_succ, ih, add_comm]

/-- A window no longer than a period is the corresponding rotated prefix. -/
private theorem windowSum_eq_take {w : List ℕ} (hp : 0 < w.length) (i : ℕ) {k : ℕ}
    (hk : k ≤ w.length) : windowSum w i k = ((w.rotate i).take k).sum := by
  have hlen : ((w.rotate i).take k).length = k := by
    rw [List.length_take, List.length_rotate, min_eq_left hk]
  rw [sum_indexed_letters, hlen]
  unfold windowSum
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j < ((w.rotate i).take k).length := by rw [hlen]; exact Finset.mem_range.mp hj
  rw [List.getD_eq_getElem _ 0 hj', List.getElem_take]
  simp only [List.getElem_rotate, Nat.add_comm j i, List.getD_eq_getElem w 0 (Nat.mod_lt _ hp)]

/-- Every full-period window has the original letter sum. -/
private theorem windowSum_full {w : List ℕ} (hp : 0 < w.length) (i : ℕ) :
    windowSum w i w.length = w.sum := by
  rw [windowSum_eq_take hp i le_rfl, ← List.length_rotate w i, List.take_length]
  exact (List.rotate_perm w i).sum_eq

/-- Each letter contributes once at each offset when all starting cuts are summed. -/
private theorem sum_window_starts {w : List ℕ} (hp : 0 < w.length) (k : ℕ) :
    (∑ i ∈ Finset.range w.length, windowSum w i k) = k * w.sum := by
  unfold windowSum
  rw [Finset.sum_comm]
  calc
    _ = ∑ _j ∈ Finset.range k, w.sum := by
      apply Finset.sum_congr rfl
      intro j _
      simpa only [windowSum, Nat.add_comm j] using windowSum_full hp j
    _ = _ := by simp

/-- At a maximum of the centered prefix walk every following prefix lies below the mean. -/
private theorem exists_start_le_mean {w : List ℕ} (hp : 0 < w.length) :
    ∃ i < w.length, ∀ k ≤ w.length, windowSum w i k * w.length ≤ k * w.sum := by
  let center (i : ℕ) : ℤ := (w.length : ℤ) * (windowSum w 0 i : ℤ) - (i : ℤ) * w.sum
  have hsplit (i k : ℕ) : windowSum w 0 (i + k) = windowSum w 0 i + windowSum w i k := by
    simp only [windowSum, Nat.zero_add, Finset.sum_range_add]
  have hcenter (i k : ℕ) : center (i + k) =
      center i + (w.length : ℤ) * (windowSum w i k : ℤ) - (k : ℤ) * w.sum := by
    dsimp only [center]
    rw [hsplit]
    push_cast
    ring
  have hperiod (i : ℕ) : center (i + w.length) = center i := by
    rw [hcenter, windowSum_full hp]
    ring
  have hne : (Finset.range w.length).Nonempty := ⟨0, Finset.mem_range.mpr hp⟩
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (Finset.range w.length) center hne
  have hil := Finset.mem_range.mp hi
  refine ⟨i, hil, ?_⟩
  intro k hk
  have hend : center (i + k) ≤ center i := by
    by_cases hlt : i + k < w.length
    · exact hmax _ (Finset.mem_range.mpr hlt)
    · rw [show i + k = (i + k - w.length) + w.length by omega, hperiod]
      exact hmax _ (Finset.mem_range.mpr (by omega))
  have hbound : (windowSum w i k : ℤ) * (w.length : ℤ) ≤ (k : ℤ) * w.sum := by
    linarith only [hcenter i k, hend]
  exact_mod_cast hbound

/-- A word whose prefixes are the lower mechanical quotients has no edited letters. -/
private theorem edits_eq_zero_of_prefix (v : List ℕ)
    (hprefix : ∀ k ≤ v.length, (v.take k).sum = k * v.sum / v.length) : edits v = 0 := by
  unfold edits
  rw [Finset.card_filter]
  apply Finset.sum_eq_zero
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have hstep := List.sum_take_succ v j hj'
  rw [hprefix (j + 1) (Nat.succ_le_of_lt hj'), hprefix j hj'.le] at hstep
  apply if_neg
  apply not_not_intro
  rw [List.getD_eq_getElem v 0 hj']
  omega

/-- If every rotation has many mechanical edits, some two equal-length factors differ by at least two. -/
theorem unbalanced_of_edits (w : List ℕ) (hp : 0 < w.length)
    (hedits : ∀ d : ℕ, 36 * w.length < 25 * (edits (w.rotate d)) ^ 2) :
    ∃ i j n : ℕ, i < w.length ∧ j < w.length ∧ 0 < n ∧ n < w.length ∧
      ((w.rotate i).take n).sum + 2 ≤ ((w.rotate j).take n).sum := by
  by_contra hbalanced
  obtain ⟨i, hi, hlow⟩ := exists_start_le_mean hp
  have hprefix (k : ℕ) (hk : k ≤ w.length) : windowSum w i k = k * w.sum / w.length := by
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp [windowSum]
    rcases Nat.eq_or_lt_of_le hk with rfl | hklt
    · rw [windowSum_full hp, Nat.mul_div_cancel_left _ hp]
    have hle : windowSum w i k ≤ k * w.sum / w.length :=
      (Nat.le_div_iff_mul_le hp).mpr (hlow k hk)
    by_contra hne
    have hlt := lt_of_le_of_ne hle hne
    have hall (j : ℕ) (hj : j ∈ Finset.range w.length) : windowSum w j k ≤ k * w.sum / w.length := by
      by_contra! hbig
      have hgap : windowSum w i k + 2 ≤ windowSum w j k := by omega
      rw [windowSum_eq_take hp i hk, windowSum_eq_take hp j hk] at hgap
      exact hbalanced ⟨i, j, k, hi, Finset.mem_range.mp hj, hkpos, hklt, hgap⟩
    have hstrict := Finset.sum_lt_sum hall ⟨i, Finset.mem_range.mpr hi, hlt⟩
    rw [sum_window_starts hp, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hstrict
    change k * w.sum < w.length * (k * w.sum / w.length) at hstrict
    rw [mul_comm w.length] at hstrict
    exact (not_lt_of_ge (Nat.div_mul_le_self _ _)) hstrict
  have hz : edits (w.rotate i) = 0 := by
    apply edits_eq_zero_of_prefix
    intro k hk
    rw [List.length_rotate] at hk
    rw [List.length_rotate, (List.rotate_perm w i).sum_eq, ← windowSum_eq_take hp i hk]
    exact hprefix k hk
  have h := hedits i
  rw [hz] at h
  omega

/-- At a maximum of the centered walk, every prefix of the rotation is below its mean. -/
theorem centered_prefix {w : List ℕ} (hp : 0 < w.length) :
    ∃ a < w.length, ∀ k ≤ w.length,
      w.length * ((w.rotate a).take k).sum ≤ k * w.sum := by
  obtain ⟨a, ha, h⟩ := exists_start_le_mean hp
  refine ⟨a, ha, fun k hk => ?_⟩
  rw [Nat.mul_comm, ← windowSum_eq_take hp a hk]
  exact h k hk

end SyracuseFactors

/-!
# Cyclic differences of words

The number of disagreements and the sum of positive letter differences are
independent of the starting cut and symmetric under reversal of the lag.
The positive differences control the gain of every shifted prefix within a lap.
-/

set_option autoImplicit false

namespace SyracuseLag

/-- The letter at a periodically extended index, with default zero for the empty word. -/
def letter (w : List ℕ) (i : ℕ) : ℕ := w.getD (i % w.length) 0

/-- Whether the letters at an index and its translate by the lag differ. -/
def differs (w : List ℕ) (t i : ℕ) : Bool := decide (letter w i ≠ letter w (i+t))

/-- The number of disagreements between the word and its translate by the lag. -/
def distance (w : List ℕ) (t : ℕ) : ℕ :=
  ((Finset.range w.length).filter (fun i => differs w t i)).card

/-- The sum over one lap of the positive differences from shifting by the lag. -/
def mass (w : List ℕ) (t : ℕ) : ℕ :=
  ∑ i ∈ Finset.range w.length, (letter w (i+t) - letter w i)

private theorem letter_period (w : List ℕ) (i : ℕ) :
    letter w (i + w.length) = letter w i := by
  simp only [letter, Nat.add_mod_right]

private theorem sum_period (p a : ℕ) (f : ℕ → ℕ) (hf : ∀ i, f (i + p) = f i) :
    (∑ i ∈ Finset.range p, f (a + i)) = ∑ i ∈ Finset.range p, f i := by
  have ha : (∑ i ∈ Finset.range (a + p), f i) =
      (∑ i ∈ Finset.range a, f i) + ∑ i ∈ Finset.range p, f (a + i) := by
    rw [Finset.sum_range_add]
  have hp : (∑ i ∈ Finset.range (p + a), f i) =
      (∑ i ∈ Finset.range p, f i) + ∑ i ∈ Finset.range a, f i := by
    rw [Finset.sum_range_add]
    simp only [Nat.add_comm p, hf]
  rw [Nat.add_comm p a, ha] at hp
  omega

/-- The disagreement count over a lap is independent of its starting cut. -/
theorem distance_translate (w : List ℕ) (t a : ℕ) :
    ((Finset.range w.length).filter (fun i => differs w t (a+i))).card = distance w t := by
  unfold distance
  simp only [Finset.card_filter]
  refine sum_period w.length a (fun i => if differs w t i then 1 else 0) ?_
  intro i
  have h : differs w t (i + w.length) = differs w t i := by
    unfold differs
    rw [Nat.add_right_comm i w.length t, letter_period, letter_period]
  exact congrArg (fun b : Bool => if b then 1 else 0) h

/-- The positive difference sum over a lap is independent of its starting cut. -/
theorem mass_translate (w : List ℕ) (t a : ℕ) :
    (∑ i ∈ Finset.range w.length, (letter w (a+i+t) - letter w (a+i))) = mass w t := by
  unfold mass
  refine sum_period w.length a (fun i => letter w (i + t) - letter w i) ?_
  intro i
  simp only [Nat.add_right_comm i w.length t, letter_period]

/-- Complementary lags have the same disagreement count. -/
theorem distance_complement (w : List ℕ) (t : ℕ) (ht : t ≤ w.length) :
    distance w (w.length-t) = distance w t := by
  have hdiff (i : ℕ) : differs w (w.length - t) (t + i) = differs w t i := by
    have hend : t + i + (w.length - t) = i + w.length := by omega
    unfold differs
    rw [hend, letter_period, Nat.add_comm t i]
    by_cases h : letter w i = letter w (i + t)
    · rw [h]
    · simp only [decide_eq_true h, decide_eq_true (Ne.symm h)]
  calc
    _ = ((Finset.range w.length).filter (fun i => differs w (w.length - t) (t + i))).card :=
      (distance_translate w (w.length - t) t).symm
    _ = _ := by simp only [hdiff, distance]

private theorem reverse_mass_eq (w : List ℕ) (t : ℕ) :
    (∑ i ∈ Finset.range w.length, (letter w i - letter w (i + t))) = mass w t := by
  have hsum : (∑ i ∈ Finset.range w.length, letter w (i + t)) =
      ∑ i ∈ Finset.range w.length, letter w i := by
    simpa only [Nat.add_comm t] using sum_period w.length t (letter w) (letter_period w)
  have hbalance : (∑ i ∈ Finset.range w.length,
      (letter w (i + t) + (letter w i - letter w (i + t)))) =
      ∑ i ∈ Finset.range w.length, (letter w i + (letter w (i + t) - letter w i)) := by
    apply Finset.sum_congr rfl
    intro i _
    omega
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum] at hbalance
  exact Nat.add_left_cancel hbalance

/-- Complementary lags have the same positive difference sum. -/
theorem mass_complement (w : List ℕ) (t : ℕ) (ht : t ≤ w.length) :
    mass w (w.length-t) = mass w t := by
  calc
    _ = ∑ i ∈ Finset.range w.length, (letter w (t + i + (w.length - t)) - letter w (t + i)) :=
      (mass_translate w (w.length - t) t).symm
    _ = ∑ i ∈ Finset.range w.length, (letter w i - letter w (i + t)) := by
      apply Finset.sum_congr rfl
      intro i _
      have hend : t + i + (w.length - t) = i + w.length := by omega
      rw [hend, letter_period, Nat.add_comm t i]
    _ = _ := reverse_mass_eq w t

/-- Every disagreement contributes at least one to the sum of absolute differences. -/
theorem twice_mass (w : List ℕ) (t : ℕ) : distance w t ≤ 2 * mass w t := by
  calc
    distance w t ≤ ∑ i ∈ Finset.range w.length,
        ((letter w (i + t) - letter w i) + (letter w i - letter w (i + t))) := by
      unfold distance
      rw [Finset.card_filter]
      apply Finset.sum_le_sum
      intro i _
      by_cases h : letter w i = letter w (i + t)
      · simp [differs, h]
      · simp only [differs, decide_eq_true_eq, if_pos h]
        omega
    _ = 2 * mass w t := by
      rw [Finset.sum_add_distrib, reverse_mass_eq, ← mass, two_mul]

private theorem list_sum_eq_index_sum (v : List ℕ) :
    v.sum = ∑ j ∈ Finset.range v.length, v.getD j 0 := by
  induction v with
  | nil => simp
  | cons a v ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.sum_cons, List.getD_cons_zero, List.getD_cons_succ, ih, add_comm]

private theorem sum_rotate_take {w : List ℕ} (hp : 0 < w.length) (a : ℕ) {k : ℕ}
    (hk : k ≤ w.length) : ((w.rotate a).take k).sum = ∑ i ∈ Finset.range k, letter w (a + i) := by
  have hlen : ((w.rotate a).take k).length = k := by
    rw [List.length_take, List.length_rotate, min_eq_left hk]
  rw [list_sum_eq_index_sum, hlen]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i < ((w.rotate a).take k).length := by rw [hlen]; exact Finset.mem_range.mp hi
  rw [List.getD_eq_getElem _ 0 hi', List.getElem_take]
  simp only [letter, List.getElem_rotate, Nat.add_comm i a,
    List.getD_eq_getElem _ 0 (Nat.mod_lt _ hp)]

/-- Shifting a prefix of length at most one lap increases its sum by at most the positive mass. -/
theorem shifted_prefix (w : List ℕ) (a t k : ℕ) (hk : k ≤ w.length) :
    ((w.rotate (a+t)).take k).sum ≤ ((w.rotate a).take k).sum + mass w t := by
  by_cases hp : 0 < w.length
  · rw [sum_rotate_take hp (a + t) hk, sum_rotate_take hp a hk]
    calc
      _ ≤ ∑ i ∈ Finset.range k,
          (letter w (a + i) + (letter w (a + i + t) - letter w (a + i))) := by
        apply Finset.sum_le_sum
        intro i _
        rw [Nat.add_right_comm a t i]
        omega
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← mass_translate w t a]
        apply Nat.add_le_add_left
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
          (fun _ _ _ => Nat.zero_le _)
  · have hk0 : k = 0 := by omega
    subst k
    simp

end SyracuseLag

/-!
# Binary scale at a low cut of the affine word

The scale is logarithmic in the period. At small periods the two sharper
approximations avoid paying the general logarithm bound.
-/

set_option autoImplicit false

namespace SyracuseLag

/-- The number of bits charged for the period and the normalized power gap. -/
def origin_bits (p : ℕ) : ℕ :=
  let q := Nat.log 2 p
  if p < 2^23 then q + 25 else if p < 2^39 then q + 43 else 177 + 76*q

/-- A linear function of the binary logarithm stays below the stated fraction of the period. -/
private lemma wide_bits (q : ℕ) (hq : 39 ≤ q) :
    100 * (177 + 76*q) ≤ 2^q := by
  induction q, hq using Nat.le_induction with
  | base => decide
  | succ q hq ih =>
    rw [pow_succ]
    omega

/-- The base charge is small as soon as the period reaches the first candidate. -/
theorem origin_small (p : ℕ) (hp : 190537 ≤ p) : 100 * origin_bits p ≤ p := by
  have hp0 : p ≠ 0 := by omega
  unfold origin_bits
  dsimp only
  split
  · rename_i h
    have hq := Nat.log_lt_of_lt_pow hp0 h
    omega
  · split
    · rename_i h
      have hq := Nat.log_lt_of_lt_pow hp0 h
      omega
    · rename_i h
      have hq := Nat.le_log_of_pow_le (by decide : 1 < 2) (le_of_not_gt h)
      exact (wide_bits _ hq).trans (Nat.pow_log_le_self _ hp0)

/-- At all scales the base charge alone exceeds two. -/
theorem origin_three (p : ℕ) : 3 ≤ origin_bits p := by
  unfold origin_bits
  dsimp only
  split_ifs <;> omega

/-- The power ratio and the period together fit into the base charge. -/
theorem power_cap (H p : ℕ) (hp : 0 < p) (hg : 3^p < 2^H)
    (hsep : 1 / ((2 : ℝ) ^ 100 * (p : ℝ) ^ 75) < SyracuseCapacity.excess H p) :
    ∃ T : ℕ, 2 ^ H ≤ T * (2 ^ H - 3 ^ p) ∧ p * T < 2 ^ origin_bits p := by
  obtain ⟨h₁, h₂, h₃⟩ := SyracuseFactors.dyadic_gap H p hp hg hsep
  let q := Nat.log 2 p
  have hq : p < 2 ^ (q+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  unfold origin_bits
  dsimp only
  split
  · rename_i h
    refine ⟨2^24, h₁ h, ?_⟩
    have hh := Nat.mul_lt_mul_of_pos_right hq (by positivity : 0 < 2^24)
    rw [← pow_add] at hh
    exact hh
  · split
    · rename_i h
      refine ⟨2^42, h₂ h, ?_⟩
      have hh := Nat.mul_lt_mul_of_pos_right hq (by positivity : 0 < 2^42)
      rw [← pow_add] at hh
      exact hh
    · refine ⟨2^101 * p^75, h₃, ?_⟩
      calc
        p * (2^101 * p^75) = 2^101 * p^76 := by
          rw [show (76:ℕ) = 75+1 by rfl, pow_succ p 75]
          rw [← Nat.mul_assoc, Nat.mul_comm p, Nat.mul_assoc, Nat.mul_comm p]
        _ < 2^101 * (2^(q+1))^76 := Nat.mul_lt_mul_of_pos_left
          (Nat.pow_lt_pow_left hq (by decide : (76:ℕ) ≠ 0)) (by positivity)
        _ = 2^(177+76*q) := by
          rw [← pow_mul, ← pow_add, show 101+(q+1)*76 = 177+76*q by omega]

end SyracuseLag

/-!
# A common origin for all rotation comparisons

At a maximizing cut for the centered prefix sums the affine constant is
small. Each translated cut pays at most the positive mass of the shift.
The estimate works with the numerator and the reduced denominator added.
-/

set_option autoImplicit false

namespace SyracuseLag

open SyracuseCapacity (excess)

/-- Select the positive sign in the uniform two-logarithm separation bound. -/
private lemma signed_separation {p H : ℕ} (hp : 0 < p) (hg : 3^p < 2^H) :
    1 / ((2:ℝ)^100 * (p:ℝ)^75) < excess H p := by
  have hH : 0 < H := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, pow_zero] at hg
    exact (not_lt_of_ge (show 1 ≤ (3:ℕ)^p from Nat.succ_le_of_lt (by positivity))) hg
  have hpos : 0 < excess H p := by
    have hpow : (3:ℝ)^p < 2^H := by exact_mod_cast hg
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    exact sub_pos.mpr hlog
  have h := CollatzPade.log_two_log_three_separation H p hH hp
  change 1 / ((2:ℝ)^100 * (p:ℝ)^75) < |excess H p| at h
  rwa [abs_of_pos hpos] at h

/-- Absorb the additive denominator using the strict estimate on the multiplier. -/
private lemma lifted_bound {g K X p H T M E : ℕ} (hg : 0 < g)
    (hD : g * K = 2^H - 3^p) (hX : 3 * (g * X) ≤ p * 2^(H+E))
    (hT : 2^H ≤ T * (2^H - 3^p)) (hM : p * T < 2^M) :
    X + K ≤ 2 ^ (Nat.clog 2 K + M + E) := by
  have h : X ≤ K * (p*T) * 2^E := by
    apply Nat.le_of_mul_le_mul_left _ hg
    calc
      g * X ≤ p * 2^(H+E) :=
        (Nat.le_mul_of_pos_left _ (by decide : 0 < 3)).trans hX
      _ = p * (2^H * 2^E) := by rw [pow_add]
      _ ≤ p * (T * (2^H - 3^p) * 2^E) := Nat.mul_le_mul_left p (Nat.mul_le_mul_right _ hT)
      _ = g * (K * (p*T) * 2^E) := by rw [← hD]; ac_rfl
  have hk : K ≤ 2 ^ Nat.clog 2 K := Nat.le_pow_clog (by decide : 1 < 2) K
  calc
    X + K ≤ K * (p*T) * 2^E + K * 2^E :=
      Nat.add_le_add h (Nat.le_mul_of_pos_right _ (by positivity))
    _ = K * (p*T+1) * 2^E := by rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
    _ ≤ (2 ^ Nat.clog 2 K * 2^M) * 2^E := Nat.mul_le_mul_right _ (Nat.mul_le_mul hk hM)
    _ = 2^(Nat.clog 2 K + M + E) := by rw [pow_add, pow_add]

/-- At one cut all the shifted numerators obey their positive-mass bounds. -/
theorem exists_origin (w : List ℕ) (hp : 0 < w.length) (hg : 3^w.length < 2^w.sum)
    (g K : ℕ) (X : ℕ → ℕ) (hg₀ : 0 < g) (hD : g * K = 2^w.sum - 3^w.length)
    (hX : ∀ i, g * X i = syracuseAffineConstant (w.rotate i)) :
    ∃ a : ℕ, X a + K ≤ 2 ^ (Nat.clog 2 K + origin_bits w.length) ∧
      ∀ t : ℕ, X (a+t) + K ≤ 2 ^ (Nat.clog 2 K + origin_bits w.length + mass w t) := by
  obtain ⟨a, _, ha⟩ := SyracuseFactors.centered_prefix hp
  obtain ⟨T, hT, hM⟩ := power_cap w.sum w.length hp hg (signed_separation hp hg)
  have ht (t : ℕ) : X (a+t) + K ≤ 2 ^ (Nat.clog 2 K + origin_bits w.length + mass w t) := by
    apply lifted_bound hg₀ hD _ hT hM
    rw [hX]
    have hsum := (List.rotate_perm w (a+t)).sum_eq
    have hrot : 3^(w.rotate (a+t)).length < 2^(w.rotate (a+t)).sum := by
      rwa [List.length_rotate, hsum]
    have hcap := SyracuseFactors.affine_cap _ (mass w t) hrot (by
      intro k hk
      rw [List.length_rotate] at hk
      rw [List.length_rotate, hsum]
      have h := Nat.mul_le_mul_left w.length (shifted_prefix w a t k hk.le)
      rw [Nat.mul_add] at h
      exact h.trans (Nat.add_le_add_right (ha k hk.le) _))
    rwa [List.length_rotate, hsum] at hcap
  refine ⟨a, ?_, ht⟩
  simpa [mass] using ht 0

end SyracuseLag

/-!
# Growth of a consecutive block of Syracuse runs

The logarithmic height is measured at each run entry. An exit contributes
at least one additional division by two. Keeping this loss gives a bound
on the sum of lengths from any starting entry.
-/

set_option autoImplicit false

namespace SyracuseCapacity

/-- At each cut, `a` counts odd steps and `b` counts additional divisions by two. -/
def Linked (n a b q : ℕ → ℕ) : Prop :=
  ∀ i, 2310000 ≤ n i ∧ 0 < a i ∧ 0 < b i ∧ 0 < q i ∧
    n i + 1 = 2 ^ a i * q i ∧ 2 ^ b i * n (i+1) + 1 = 3 ^ a i * q i

/-- Logarithmic height with the additive shift from the run equation. -/
noncomputable def height (x : ℕ) : ℝ := Real.log ((x : ℝ) + 1) / Real.log 2

/-- Odd steps covered by a block starting at the specified run index. -/
noncomputable def rows (a : ℕ → ℕ) (i t : ℕ) : ℝ :=
  ∑ j ∈ Finset.range t, (a (i+j) : ℝ)

/-- Sum of the first `t` powers of the upper approximation 317/200 to log₂ 3. -/
noncomputable def geom : ℕ → ℝ
  | 0 => 0
  | t+1 => 1 + 317/200 * geom t

/-- Concatenation of blocks adds their odd lengths. -/
lemma rows_add (a : ℕ → ℕ) (i s t : ℕ) :
    rows a i (s+t) = rows a i s + rows a (i+s) t := by
  unfold rows
  rw [Finset.sum_range_add]
  simp only [Nat.add_assoc]

/-- Every prefix is bounded by the entire block. -/
lemma rows_mono (a : ℕ → ℕ) (i : ℕ) : Monotone (rows a i) := by
  intro u v huv
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono huv)
    (fun _ _ _ => Nat.cast_nonneg _)

/-- A cyclic sum hypothesis gives the real length of the block at every cut. -/
lemma rows_period {a : ℕ → ℕ} {p h : ℕ}
    (hsum : ∀ i, (∑ j ∈ Finset.range h, a (i+j)) = p) (i : ℕ) :
    rows a i h = p := by
  unfold rows
  exact_mod_cast hsum i

/-- The geometric sum is nonnegative. -/
lemma geom_nonneg (t : ℕ) : 0 ≤ geom t := by
  induction t with
  | zero => rw [geom]
  | succ t ih => rw [geom]; positivity

/-- Increasing the number of runs increases the geometric sum. -/
lemma geom_mono : Monotone geom := by
  apply monotone_nat_of_le_succ
  intro t
  rw [geom]
  linarith only [geom_nonneg t]

/-- Express the geometric bound in terms of a single rational power. -/
lemma geom_formula (h : ℕ) : 117/200 * geom h = (317/200 : ℝ)^h - 1 := by
  induction h with
  | zero => norm_num [geom]
  | succ h ih =>
    rw [geom, pow_succ]
    linarith only [ih]

/-- The log threshold includes equality at a power of two. -/
lemma height_le_iff (x k : ℕ) : height x ≤ k ↔ x+1 ≤ 2^k := by
  unfold height
  rw [div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2)), ← Real.log_pow,
    Real.log_le_log_iff (by positivity) (by positivity)]
  norm_cast

/-- A run's exponent cannot exceed the shifted logarithmic height at entry. -/
lemma length_le_height {a q x : ℕ} (hq : 0 < q) (h : x+1 = 2^a * q) :
    (a : ℝ) ≤ height x := by
  have hd : (2:ℕ)^a ≤ x+1 := by rw [h]; exact Nat.le_mul_of_pos_right _ hq
  have hreal : (2:ℝ)^a ≤ (x:ℝ)+1 := by exact_mod_cast hd
  have hlog := Real.log_le_log (by positivity) hreal
  rw [Real.log_pow] at hlog
  exact (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr hlog

/-- An exit above the baseline loses at least 19/20 of a bit. -/
lemma exit_loss {z b : ℕ} (hz : 2310000 ≤ z) (hb : 0 < b) :
    Real.log ((z:ℝ)+1) + 19/20 * Real.log 2 ≤ Real.log ((2:ℝ)^b * z + 1) := by
  have htwo : (2:ℝ) ≤ 2^b := by
    simpa only [pow_one] using
      pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ b by omega)
  have hz' : (2310000:ℝ) ≤ z := by exact_mod_cast hz
  have hratio : 2 * ((z:ℝ)+1) / (2^b * z + 1) ≤ 101/100 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hz', mul_le_mul_of_nonneg_right htwo (Nat.cast_nonneg (α := ℝ) z)]
  have hlog := Real.log_le_sub_one_of_pos
    (show 0 < 2 * ((z:ℝ)+1) / (2^b * z + 1) by positivity)
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_mul (by norm_num) (by positivity)] at hlog
  linarith only [log_two_bounds.1, hlog, hratio]

/-- Taking logs of the exact run equations bounds the height change in terms of odd steps. -/
lemma height_step {x y a b q : ℕ} (hy : 2310000 ≤ y) (hb : 0 < b) (hq : 0 < q)
    (hx : x+1 = 2^a * q) (he : 2^b * y + 1 = 3^a * q) :
    height y ≤ height x + 117/200 * a - 19/20 := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have h₁ : (x:ℝ)+1 = 2^a*(q:ℝ) := by exact_mod_cast hx
  have h₂ : (2:ℝ)^b*y+1 = 3^a*(q:ℝ) := by exact_mod_cast he
  have h := exit_loss hy hb
  rw [h₂, Real.log_mul (by positivity) hq'.ne', Real.log_pow] at h
  have hbase : Real.log 3 ≤ 317/200 * Real.log 2 := by
    linarith only [log_two_bounds.1, log_three_bounds.2]
  unfold height
  rw [h₁, Real.log_mul (by positivity) hq'.ne', Real.log_pow]
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  field_simp
  linarith only [h, mul_le_mul_of_nonneg_left hbase (Nat.cast_nonneg (α := ℝ) a)]

namespace Linked

variable {n a b q : ℕ → ℕ}

/-- Each run is short relative to the bits of its initial entry. -/
lemma length_le (r : Linked n a b q) (i : ℕ) : (a i : ℝ) ≤ height (n i) :=
  length_le_height (r i).2.2.2.1 (r i).2.2.2.2.1

/-- The gain depends on the number of odd steps, with a uniform loss at the exit. -/
lemma step (r : Linked n a b q) (i : ℕ) :
    height (n (i+1)) ≤ height (n i) + 117/200 * a i - 19/20 :=
  height_step (r (i+1)).1 (r i).2.2.1 (r i).2.2.2.1 (r i).2.2.2.2.1 (r i).2.2.2.2.2

/-- Geometric capacity for any consecutive block, including one that wraps around a word. -/
theorem block (r : Linked n a b q) (i t : ℕ) :
    rows a i t ≤ geom t * height (n i) := by
  induction t generalizing i with
  | zero => simp [rows, geom]
  | succ t ih =>
    rw [Nat.add_comm t 1, rows_add, show rows a i 1 = a i by simp [rows],
      Nat.add_comm 1 t, geom]
    have hstep : height (n (i+1)) ≤ 317/200 * height (n i) := by
      linarith only [r.step i, r.length_le i]
    linarith only [r.length_le i, ih (i+1), mul_le_mul_of_nonneg_left hstep (geom_nonneg t)]

end Linked

end SyracuseCapacity

/-!
# Prime valuations of a paired state difference

At every cut the distance between distinct odd states is a positive even
integer. A matched row divides its distance by a power of two and multiplies
it by three, giving exact changes in the two prime valuations.
-/

set_option autoImplicit false

namespace SyracuseLag

/-- The dyadic and ternary valuations of the paired distances bound a common
divisor of the distance and follow exact transport when the row offsets agree. -/
theorem valuation_tracks_add (K : ℕ) (p : ℕ) (x y : ℕ → ℕ) (bad : ℕ → Bool)
    (hx : ∀ i, x (i+p) = x i) (hy : ∀ i, y (i+p) = y i)
    (hodd : ∀ i, x i % 2 ≠ 0 ∧ y i % 2 ≠ 0)
    (hneq : ∀ i, x i ≠ y i)
    (hrow : ∀ i, bad i = false → ∃ e : ℕ, 0 < e ∧
      2^e * x (i+1) = 3*x i + K ∧ 2^e * y (i+1) = 3*y i + K) :
    ∃ u v : ℕ → ℕ, (∀ i, 1 ≤ u i) ∧ (∀ i, v (i+p) = v i) ∧
      (∀ i, 2 ^ u i * 3 ^ v i ≤ max (x i) (y i)) ∧
      (∀ i, bad i = false → u (i+1) + 1 ≤ u i ∧ v (i+1) = v i + 1) := by
  let z (i : ℕ) := Nat.dist (x i) (y i)
  let u (i : ℕ) := (z i).factorization 2
  let v (i : ℕ) := (z i).factorization 3
  have hz (i : ℕ) : 0 < z i := Nat.dist_pos_of_ne (hneq i)
  refine ⟨u, v, ?_, ?_, ?_, ?_⟩
  · intro i
    apply (Nat.prime_two.dvd_iff_one_le_factorization (hz i).ne').mp
    apply Nat.dvd_of_mod_eq_zero
    change Nat.dist (x i) (y i) % 2 = 0
    obtain ⟨hxo, hyo⟩ := hodd i
    rcases le_total (x i) (y i) with h | h
    · rw [Nat.dist_eq_sub_of_le h]
      omega
    · rw [Nat.dist_eq_sub_of_le_right h]
      omega
  · intro i
    dsimp only [v, z]
    rw [hx, hy]
  · intro i
    have hc : Nat.Coprime (2 ^ u i) (3 ^ v i) :=
      ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
    have hd : 2 ^ u i * 3 ^ v i ∣ z i :=
      hc.mul_dvd_of_dvd_of_dvd (Nat.ordProj_dvd (z i) 2) (Nat.ordProj_dvd (z i) 3)
    refine (Nat.le_of_dvd (hz i) hd).trans ?_
    change Nat.dist (x i) (y i) ≤ max (x i) (y i)
    rw [Nat.dist_eq_max_sub_min]
    exact Nat.sub_le _ _
  · intro i hi
    obtain ⟨e, he, hxe, hye⟩ := hrow i hi
    have htransport : 2 ^ e * z (i+1) = 3 * z i := by
      dsimp only [z]
      rw [← Nat.dist_mul_left, hxe, hye, Nat.dist_add_add_right, Nat.dist_mul_left]
    have hfac := congrArg Nat.factorization htransport
    have hpow : (2 : ℕ) ^ e ≠ 0 := by positivity
    rw [Nat.factorization_mul hpow (hz (i+1)).ne',
      Nat.factorization_mul (by decide : (3 : ℕ) ≠ 0) (hz i).ne',
      Nat.prime_two.factorization_pow, Nat.prime_three.factorization] at hfac
    have hu : e + u (i+1) = u i := by
      simpa only [u, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (2 : ℕ) ≠ 3), zero_add] using
        congrArg (fun f : ℕ →₀ ℕ => f 2) hfac
    have hv : v (i+1) = 1 + v i := by
      simpa only [v, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (3 : ℕ) ≠ 2), zero_add] using
        congrArg (fun f : ℕ →₀ ℕ => f 3) hfac
    exact ⟨by omega, hv.trans (Nat.add_comm 1 _)⟩

/-- The paired valuation bounds for matched Syracuse rows with unit offset. -/
theorem valuation_tracks (p : ℕ) (x y : ℕ → ℕ) (bad : ℕ → Bool)
    (hx : ∀ i, x (i+p) = x i) (hy : ∀ i, y (i+p) = y i)
    (hodd : ∀ i, x i % 2 ≠ 0 ∧ y i % 2 ≠ 0)
    (hneq : ∀ i, x i ≠ y i)
    (hrow : ∀ i, bad i = false → ∃ e : ℕ, 0 < e ∧
      2^e * x (i+1) = 3*x i + 1 ∧ 2^e * y (i+1) = 3*y i + 1) :
    ∃ u v : ℕ → ℕ, (∀ i, 1 ≤ u i) ∧ (∀ i, v (i+p) = v i) ∧
      (∀ i, 2 ^ u i * 3 ^ v i ≤ max (x i) (y i)) ∧
      (∀ i, bad i = false → u (i+1) + 1 ≤ u i ∧ v (i+1) = v i + 1) :=
  valuation_tracks_add 1 p x y bad hx hy hodd hneq hrow

end SyracuseLag

/-!
# Paired height estimates with a common offset

Raising to the 200th power keeps every exponent integral. A second bound
uses the size of the ternary part of the very same nonzero difference.
-/

set_option autoImplicit false

namespace SyracuseLag

/-- Compare exponents by strict monotonicity of the dyadic powers. -/
private lemma compare_exponents {m n : ℕ} (h : 2^m ≤ (2:ℕ)^n) : m ≤ n := by
  by_contra! hmn
  exact (not_lt_of_ge h) (pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) hmn)

/-- Each row increases the lifted height by at most 117/200 bits. -/
private lemma powered_step (x y : ℕ) (h : 2*y ≤ 3*x) :
    y^200 ≤ x^200 * 2^117 := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℕ)^200)
  calc
    2^200 * y^200 = (2*y)^200 := (mul_pow _ _ _).symm
    _ ≤ (3*x)^200 := Nat.pow_le_pow_left h _
    _ = 3^200 * x^200 := mul_pow _ _ _
    _ ≤ (2^200 * 2^117) * x^200 := Nat.mul_le_mul_right (x^200)
      (by decide : (3:ℕ)^200 ≤ 2^200 * 2^117)
    _ = 2^200 * (x^200 * 2^117) := by rw [Nat.mul_assoc, Nat.mul_comm (2^117)]

/-- The growth bound can start at any cut with an integral powered intercept. -/
private lemma powered_walk (X : ℕ → ℕ) (K : ℕ)
    (hstep : ∀ i, 2 * (X (i+1) + K) ≤ 3 * (X i + K))
    (a S : ℕ) (ha : (X a + K)^200 ≤ 2^S) (i : ℕ) :
    (X (a+i) + K)^200 ≤ 2^(S + 117*i) := by
  induction i with
  | zero => simpa using ha
  | succ i ih =>
    rw [← Nat.add_assoc]
    refine (powered_step _ _ (hstep (a+i))).trans ?_
    rw [Nat.mul_succ, ← Nat.add_assoc S, pow_add _ (S + 117*i)]
    exact Nat.mul_le_mul_right _ ih

/-- Powers of the larger state can be bounded from separate estimates on both states. -/
private lemma maximum_cap {x y K m n L : ℕ}
    (hx : (x+K)^200 ≤ 2^m) (hy : (y+K)^200 ≤ 2^n) (hm : m ≤ L) (hn : n ≤ L) :
    (max x y)^200 ≤ 2^L := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]
    exact (Nat.pow_le_pow_left (Nat.le_add_right y K) _).trans
      (hy.trans (Nat.pow_le_pow_right (by decide) hn))
  · rw [max_eq_left h]
    exact (Nat.pow_le_pow_left (Nat.le_add_right x K) _).trans
      (hx.trans (Nat.pow_le_pow_right (by decide) hm))

/-- Bound the sum of the valuations of a single difference. -/
private lemma both_primes {u v z S : ℕ} (h : 2^u * 3^v ≤ z) (hz : z^200 ≤ 2^S) :
    200 * (u+v) ≤ S := by
  have hd : (2:ℕ)^(u+v) ≤ z := by
    rw [pow_add]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _)).trans h
  apply compare_exponents
  rw [Nat.mul_comm, pow_mul]
  exact (Nat.pow_le_pow_left hd _).trans hz

/-- The ternary valuation is charged against the actual time on the larger track. -/
private lemma ternary_charge {u v z B j : ℕ} (hB : 3 ≤ B) (hu : 1 ≤ u)
    (h : 2^u * 3^v ≤ z) (hz : z^200 ≤ 2^(200*B+117*j)) :
    100 * (v+1) ≤ 100*B + 37*j := by
  have h₀ : 2 * 3^v ≤ z := by
    have ht : (2:ℕ)^1 ≤ 2^u := Nat.pow_le_pow_right (by decide) hu
    rw [pow_one] at ht
    exact (Nat.mul_le_mul_right _ ht).trans h
  have h₁ : (2:ℕ)^950 ≤ 3^(200*3) := by
    rw [show (950:ℕ) = 19*50 by rfl, show (200:ℕ)*3 = 12*50 by rfl, pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have h₂ (m n : ℕ) (hh : (2:ℕ)^n ≤ 3^(200*m)) :
      200*m + n*v ≤ (200*B+117*j)*m := by
    apply compare_exponents
    calc
      (2:ℕ)^(200*m + n*v) = 2^(200*m) * (2^n)^v := by rw [pow_add, pow_mul 2 n]
      _ ≤ 2^(200*m) * (3^(200*m))^v := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh v)
      _ = (2 * 3^v)^(200*m) := by
        rw [← pow_mul, Nat.mul_comm (200*m) v, pow_mul 3 v, mul_pow]
      _ ≤ z^(200*m) := Nat.pow_le_pow_left h₀ _
      _ = (z^200)^m := pow_mul _ _ _
      _ ≤ (2^(200*B+117*j))^m := Nat.pow_le_pow_left hz _
      _ = 2^((200*B+117*j)*m) := (pow_mul _ _ _).symm
  have hh := h₂ 3 950 h₁
  omega

/-- Use the smaller of the lag and mass charges for the sum of valuations.
For the ternary estimate use periodicity to reduce the second time modulo the period. -/
theorem paired_estimates (X u v : ℕ → ℕ) (p t K B E : ℕ)
    (hB : 3 ≤ B) (hper : ∀ i, X (i+p) = X i) (ht : t < p)
    (hstep : ∀ i, 2*(X (i+1) + K) ≤ 3*(X i + K))
    (hx : X 0 + K ≤ 2^B) (hy : X t + K ≤ 2^(B+E))
    (hu : ∀ i, 1 ≤ u i) (hd : ∀ i, 2^(u i) * 3^(v i) ≤ max (X i) (X (i+t))) :
    (∀ i, 200 * (u i + v i) ≤ 200*B + min (117*t) (200*E) + 117*i) ∧
    (∀ i, i < p → 100 * (v i+1) ≤ 100*B + 37*max i ((i+t)%p)) := by
  have h₀ : (X 0 + K)^200 ≤ 2^(200*B) := by
    rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left hx _
  have hbase (i : ℕ) : (X i + K)^200 ≤ 2^(200*B+117*i) := by
    simpa only [Nat.zero_add] using powered_walk X K hstep 0 _ h₀ i
  constructor
  · have hshift : (X t + K)^200 ≤ 2^(200*B + min (117*t) (200*E)) := by
      rcases le_total (117*t) (200*E) with h | h
      · rw [min_eq_left h]
        exact hbase t
      · rw [min_eq_right h, ← Nat.mul_add, Nat.mul_comm, pow_mul]
        exact Nat.pow_le_pow_left hy _
    intro i
    have hs := powered_walk X K hstep t _ hshift i
    rw [Nat.add_comm t i] at hs
    exact both_primes (hd i) (maximum_cap (hbase i) hs (by omega) le_rfl)
  · intro i hi
    have hwrap : X (i+t) = X ((i+t)%p) := by
      by_cases h : i+t < p
      · rw [Nat.mod_eq_of_lt h]
      rw [Nat.mod_eq_sub_mod (by omega : p ≤ i+t), Nat.mod_eq_of_lt (by omega : i+t-p < p)]
      exact (congrArg X (Nat.sub_add_cancel (by omega : p ≤ i+t)).symm).trans (hper _)
    have hy' := hbase ((i+t)%p)
    rw [← hwrap] at hy'
    exact ternary_charge hB (hu i) (hd i) (maximum_cap (hbase i) hy' (by omega) (by omega))

end SyracuseLag

/-!
# Two valuations across a circular comparison

The initial power of three measures a contribution from matches before
the chosen starting cut. Including it in both estimates lets periodicity
remove the contribution exactly on completing the lap.
-/

set_option autoImplicit false

namespace SyracuseLag

open SyracuseCapacity (geom)

/-- A charge for a prefix and a charge just before its last disagreement. -/
private theorem prefix_bounds (S : ℕ) (bad : ℕ → Bool) (u v : ℕ → ℕ)
    (hu : ∀ i, 1 ≤ u i)
    (hcap : ∀ i, 200 * (u i + v i) ≤ S + 117 * i)
    (hstep : ∀ i, bad i = false → u (i+1) + 1 ≤ u i ∧ v (i+1) = v i + 1)
    (i : ℕ) :
    let r := ((Finset.range i).filter (fun j => bad j)).card
    200 * ((i : ℝ) + u i + v 0) ≤ S * geom (r+1) ∧
    200 * ((i : ℝ) + v 0) ≤ S * geom r + 200 * (v i : ℝ) := by
  dsimp only
  induction i with
  | zero =>
    have h : 200 * ((u 0 : ℝ) + v 0) ≤ S := by
      exact_mod_cast (by simpa using hcap 0 : 200 * (u 0 + v 0) ≤ S)
    simpa [geom] using h
  | succ i ih =>
    let r := ((Finset.range i).filter (fun j => bad j)).card
    change 200 * ((i : ℝ) + u i + v 0) ≤ S * geom (r+1) ∧
      200 * ((i : ℝ) + v 0) ≤ S * geom r + 200 * (v i : ℝ) at ih
    rw [Finset.range_add_one, Finset.filter_insert]
    cases hb : bad i with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_succ]
      obtain ⟨he, hv⟩ := hstep i hb
      have he' : (u (i+1) : ℝ) + 1 ≤ u i := by exact_mod_cast he
      have hv' : (v (i+1) : ℝ) = v i + (1:ℝ) := by exact_mod_cast hv
      change 200 * ((i : ℝ) + 1 + u (i+1) + v 0) ≤ S * geom (r+1) ∧
        200 * ((i : ℝ) + 1 + v 0) ≤ S * geom r + 200 * (v (i+1) : ℝ)
      constructor
      · linarith only [ih.1, he']
      · linarith only [ih.2, hv']
    | true =>
      have hi : i ∉ (Finset.range i).filter (fun j => bad j) := by simp
      rw [if_pos rfl, Finset.card_insert_of_notMem hi, Nat.cast_succ]
      have hu' : (1:ℝ) ≤ u i := by exact_mod_cast hu i
      have h : 200 * (u (i+1) : ℝ) ≤ S + 117 * ((i:ℝ)+1) := by
        have h' : 200 * u (i+1) ≤ S + 117 * (i+1) :=
          (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans (hcap _)
        exact_mod_cast h'
      have hv : (0:ℝ) ≤ v 0 := by positivity
      have hv' : (0:ℝ) ≤ v (i+1) := by positivity
      change 200 * ((i : ℝ) + 1 + u (i+1) + v 0) ≤ S * geom (r+1+1) ∧
        200 * ((i : ℝ) + 1 + v 0) ≤ S * geom (r+1) + 200 * (v (i+1) : ℝ)
      constructor
      · rw [geom]
        linarith only [ih.1, hu', h, hv]
      · linarith only [ih.1, hu', hv']

/-- The number of mismatches bounds the length of an entire lap, including its seam. -/
theorem cyclic_bound (p S : ℕ) (bad : ℕ → Bool) (u v : ℕ → ℕ)
    (hu : ∀ i, 1 ≤ u i) (hv : v p = v 0)
    (hcap : ∀ i, 200 * (u i + v i) ≤ S + 117 * i)
    (hstep : ∀ i, bad i = false → u (i+1) + 1 ≤ u i ∧ v (i+1) = v i + 1) :
    200 * (p : ℝ) ≤ S * geom ((Finset.range p).filter (fun j => bad j)).card := by
  have h := (prefix_bounds S bad u v hu hcap hstep p).2
  rw [hv] at h
  linarith only [h]

/-- The prefix bound keeps the unit contribution of the dyadic valuation at the endpoint. -/
theorem window_bound (N S d : ℕ) (bad : ℕ → Bool) (u v : ℕ → ℕ)
    (hu : ∀ i, 1 ≤ u i)
    (hcap : ∀ i, 200 * (u i + v i) ≤ S + 117 * i)
    (hstep : ∀ i, bad i = false → u (i+1) + 1 ≤ u i ∧ v (i+1) = v i + 1)
    (hd : ((Finset.range N).filter (fun j => bad j)).card ≤ d) :
    200 * ((N+1 : ℕ) : ℝ) ≤ S * geom (d+1) := by
  have h := (prefix_bounds S bad u v hu hcap hstep N).1
  have hv : (0:ℝ) ≤ v 0 := by positivity
  have hu' : (1:ℝ) ≤ u N := by exact_mod_cast hu N
  have hg := SyracuseCapacity.geom_mono (Nat.add_le_add_right hd 1)
  have hmul := mul_le_mul_of_nonneg_left hg (by positivity : (0:ℝ) ≤ S)
  rw [Nat.cast_succ]
  linarith only [h, hmul, hu', hv]

end SyracuseLag

/-!
# Three-gap obstruction for periodic valuation tracks

Three marks suffice to partition a lap whenever there are at most three
disagreements. Two consecutive marks then give a joint bound on their gaps.
-/

set_option autoImplicit false

namespace SyracuseLag

/-- Extend a support of size at most three to an increasing triple in the lap. -/
private lemma three_marks (p : ℕ) (bad : ℕ → Bool) (hp : 3 ≤ p)
    (hcard : ((Finset.range p).filter (fun i => bad i)).card ≤ 3) :
    ∃ a b c : ℕ, a < b ∧ b < c ∧ c < p ∧
      ∀ i < p, bad i = true → i = a ∨ i = b ∨ i = c := by
  obtain ⟨s, hcover, hs, hthree⟩ := Finset.exists_subsuperset_card_eq
    (Finset.filter_subset _ _) hcard (by simpa only [Finset.card_range] using hp)
  let e := s.orderEmbOfFin hthree
  refine ⟨e 0, e 1, e 2, e.strictMono (by decide), e.strictMono (by decide), ?_, ?_⟩
  · exact Finset.mem_range.mp (hs (s.orderEmbOfFin_mem hthree 2))
  · intro i hi hbad
    have his : i ∈ s := hcover (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hbad⟩)
    have hir : i ∈ Set.range e := by
      change i ∈ Set.range (s.orderEmbOfFin hthree)
      rwa [Finset.range_orderEmbOfFin]
    obtain ⟨j, rfl⟩ := hir
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

/-- Each matched row in an interval increases the terminal valuation by one. -/
private lemma valuation_on_matches (bad : ℕ → Bool) (v : ℕ → ℕ)
    (hstep : ∀ i, bad i = false → v (i+1) = v i + 1)
    (i n : ℕ) (hmatch : ∀ k < n, bad (i+k) = false) :
    v (i+n) = v i + n := by
  induction n with
  | zero => simp only [Nat.add_zero]
  | succ n ih =>
    have hprev := ih (fun k hk => hmatch k (Nat.lt_succ_of_lt hk))
    have hlast := hstep (i+n) (hmatch n (Nat.lt_succ_self n))
    calc
      v (i+(n+1)) = v (i+n) + 1 := by simpa only [Nat.add_assoc] using hlast
      _ = v i + (n+1) := by rw [hprev, Nat.add_assoc]

/-- The open interval between marks bounds their distance by the terminal valuation. -/
private lemma gap_le_valuation (bad : ℕ → Bool) (v : ℕ → ℕ)
    (hstep : ∀ i, bad i = false → v (i+1) = v i + 1)
    {i j : ℕ} (hij : i < j) (hmatch : ∀ k, i < k → k < j → bad k = false) :
    j-i ≤ v j + 1 := by
  have h := valuation_on_matches bad v hstep (i+1) (j-(i+1))
    (fun k hk => hmatch (i+1+k) (by omega) (by omega))
  rw [show i+1+(j-(i+1)) = j by omega] at h
  omega

/-- The coupled bound on two consecutive gaps makes three gaps too short for a lap. -/
private lemma three_gaps_impossible {p B x y z : ℕ} (hp : 0 < p)
    (hB : B ≤ 38*p) (hsum : x+y+z = p) (hxy : 100*x+37*y ≤ B)
    (hy : 100*y ≤ B) (hz : 100*z ≤ B) : False := by
  have hpair : 10000*(x+y) ≤ 163*B := by omega
  have hlap : 10000*p ≤ 263*B := by omega
  omega

/-- Periodic valuation growth and the paired time bound force four disagreements. -/
theorem four_disagreements (p t M : ℕ) (bad : ℕ → Bool) (v : ℕ → ℕ)
    (hp : 3 ≤ p) (ht : t < p) (hM : 100*M ≤ p)
    (hb : ∀ i, bad (i+p) = bad i) (hv : ∀ i, v (i+p) = v i)
    (hstep : ∀ i, bad i = false → v (i+1) = v i + 1)
    (hcap : ∀ i, i < p → 100 * (v i + 1) ≤ 100*M + 37*max i ((i+t)%p)) :
    4 ≤ ((Finset.range p).filter (fun i => bad i)).card := by
  by_contra hcard
  obtain ⟨a, b, c, hab, hbc, hcp, hmarks⟩ := three_marks p bad hp (by omega)
  have hp0 : 0 < p := by omega
  have hap : a < p := by omega
  have hbp : b < p := by omega
  have hmatch (i : ℕ) (hi : i < p) (ha : i ≠ a) (hb' : i ≠ b) (hc : i ≠ c) :
      bad i = false := by
    cases hbad : bad i with
    | false => rfl
    | true => exact ((hmarks i hi hbad).elim ha (fun h => h.elim hb' hc)).elim
  let aGap := a+p-c
  let bGap := b-a
  let cGap := c-b
  have haGap : aGap ≤ v a + 1 := by
    have hwrap := gap_le_valuation bad v hstep (i := c) (j := a+p) (by omega) (by
      intro i hci hia
      by_cases hi : i < p
      · exact hmatch i hi (by omega) (by omega) (by omega)
      · have hperiod := hb (i-p)
        rw [show i-p+p = i by omega] at hperiod
        rw [hperiod]
        exact hmatch (i-p) (by omega) (by omega) (by omega) (by omega))
    rwa [hv] at hwrap
  have hbGap : bGap ≤ v b + 1 := gap_le_valuation bad v hstep hab (by
    intro i hai hib
    exact hmatch i (by omega) (by omega) (by omega) (by omega))
  have hcGap : cGap ≤ v c + 1 := gap_le_valuation bad v hstep hbc (by
    intro i hbi hic
    exact hmatch i (by omega) (by omega) (by omega) (by omega))
  have hsum : aGap+bGap+cGap = p := by
    dsimp [aGap, bGap, cGap]
    omega
  let B := 100*M+37*p
  have hB : B ≤ 38*p := by
    dsimp [B]
    omega
  have htop (i : ℕ) (hi : i < p) : 100 * (v i + 1) ≤ B := by
    have hr : max i ((i+t)%p) ≤ p := max_le hi.le (Nat.mod_lt _ hp0).le
    exact (hcap i hi).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 37 hr) _)
  have hres (i : ℕ) (hi : i < p) :
      max i ((i+t)%p) = if i+t < p then i+t else i := by
    split
    · rename_i h
      rw [Nat.mod_eq_of_lt h, max_eq_right (by omega)]
    · rw [Nat.mod_eq_sub_mod (by omega : p ≤ i+t),
          Nat.mod_eq_of_lt (by omega : i+t-p < p), max_eq_left (by omega)]
  have haTop : 100*aGap ≤ B := (Nat.mul_le_mul_left 100 haGap).trans (htop a hap)
  have hbTop : 100*bGap ≤ B := (Nat.mul_le_mul_left 100 hbGap).trans (htop b hbp)
  have hcTop : 100*cGap ≤ B := (Nat.mul_le_mul_left 100 hcGap).trans (htop c hcp)
  by_cases hbt : b+t < p
  · have hat : a+t < p := by omega
    have haCap := (Nat.mul_le_mul_left 100 haGap).trans (hcap a hap)
    rw [hres a hap, if_pos hat] at haCap
    have habCap : 100*aGap+37*bGap ≤ B := by
      dsimp [B, bGap]
      omega
    exact three_gaps_impossible hp0 hB hsum habCap hbTop hcTop
  · have hbCap := (Nat.mul_le_mul_left 100 hbGap).trans (hcap b hbp)
    rw [hres b hbp, if_neg hbt] at hbCap
    have hbcCap : 100*bGap+37*cGap ≤ B := by
      dsimp [B, cGap]
      omega
    exact three_gaps_impossible hp0 hB (by omega) hbcCap hcTop haTop

end SyracuseLag

/-!
# Comparing a periodic orbit with a translate of itself

The same two prime valuations give the full-lap inequality and the
lower bound of four disagreements. The origin need not be the first
letter. The output counts are translated back to the given word.
-/

set_option autoImplicit false

namespace SyracuseLag

open SyracuseCapacity (geom)

/-- Every periodically indexed letter of a positive nonempty word is positive. -/
private lemma positive_letter (w : List ℕ) (hp : 0 < w.length)
    (hpos : ∀ a ∈ w, 0 < a) (i : ℕ) : 0 < letter w i := by
  rw [letter, List.getD_eq_getElem _ 0 (Nat.mod_lt _ hp)]
  exact hpos _ (List.getElem_mem _)

/-- Track both valuations forward from a chosen cut at a given lag. -/
theorem compare_lag (w : List ℕ) (hpos : ∀ z ∈ w, 0 < z)
    (a t K B : ℕ) (X : ℕ → ℕ) (ht₀ : 0 < t) (ht : t < w.length) (hB : 3 ≤ B)
    (hper : ∀ i, X (i+w.length) = X i)
    (hodd : ∀ i, X i % 2 ≠ 0)
    (hrow : ∀ i, 2^(letter w i)*X (i+1) = 3*X i + K)
    (hdist : ∀ i, X i ≠ X (i+t))
    (hx : X a + K ≤ 2^B) (hy : X (a+t) + K ≤ 2^(B+mass w t)) :
    200 * (w.length : ℝ) ≤
      ((200*B + min (117*t) (200*mass w t) : ℕ) : ℝ) * geom (distance w t) ∧
    (100*B ≤ w.length → 4 ≤ distance w t) ∧
    (∀ N d : ℕ,
      ((Finset.range N).filter (fun i => differs w t (a+i))).card ≤ d →
      200 * ((N+1 : ℕ) : ℝ) ≤
        ((200*B + min (117*t) (200*mass w t) : ℕ) : ℝ) * geom (d+1)) := by
  let x := fun i => X (a+i)
  let bad := fun i => differs w t (a+i)
  have hp := ht₀.trans ht
  have he (i : ℕ) : 0 < letter w (a+i) := positive_letter w hp hpos _
  have hxper (i : ℕ) : x (i+w.length) = x i := by
    unfold x
    rw [← Nat.add_assoc, hper]
  have hxd (i : ℕ) : x i ≠ x (i+t) := by
    unfold x
    rw [← Nat.add_assoc]
    exact hdist _
  have hxrow (i : ℕ) : 2 ^ letter w (a+i) * x (i+1) = 3*x i + K := by
    unfold x
    rw [← Nat.add_assoc, hrow]
  have hpair (i : ℕ) (h : bad i = false) : ∃ e : ℕ, 0 < e ∧
      2^e * x (i+1) = 3*x i + K ∧ 2^e * x (i+1+t) = 3*x (i+t) + K := by
    have heq : letter w (a+i) = letter w (a+i+t) := by
      simpa only [bad, differs, decide_eq_false_iff_not, not_not] using h
    refine ⟨_, he i, hxrow i, ?_⟩
    rw [heq, Nat.add_assoc a, show i+1+t = i+t+1 by omega, hxrow]
  have hyper (i : ℕ) : x (i+w.length+t) = x (i+t) := by
    rw [show i+w.length+t = i+t+w.length by omega, hxper]
  obtain ⟨u, v, hu, hv, hprod, hstep⟩ :=
    valuation_tracks_add K w.length x (fun i => x (i+t)) bad hxper hyper
      (fun i => ⟨hodd _, hodd _⟩) hxd hpair
  have hrise (i : ℕ) : 2 * (x (i+1) + K) ≤ 3 * (x i + K) := by
    have hh : (2:ℕ)^1 ≤ 2^letter w (a+i) := Nat.pow_le_pow_right (by decide) (he i)
    rw [pow_one] at hh
    have h := Nat.mul_le_mul_right (x (i+1)) hh
    rw [hxrow] at h
    omega
  obtain ⟨hjoint, hval⟩ := paired_estimates x u v w.length t K B (mass w t)
    hB hxper ht hrise (by simpa only [x, Nat.add_zero] using hx) hy hu hprod
  rw [← distance_translate w t a]
  refine ⟨?_, ?_, ?_⟩
  · exact cyclic_bound _ _ bad u v hu (by simpa only [Nat.zero_add] using hv 0) hjoint hstep
  · intro hb
    have hbper (i : ℕ) : bad (i+w.length) = bad i := by
      unfold bad differs letter
      rw [← Nat.add_assoc a i w.length, show a+i+w.length+t = a+i+t+w.length by omega,
        Nat.add_mod_right, Nat.add_mod_right]
    exact four_disagreements _ _ _ bad v (by omega) ht hb hbper hv
      (fun i h => (hstep i h).2) hval
  · intro N d hd
    exact window_bound N _ d bad u v hu hjoint hstep hd

end SyracuseLag

/-!
# Integer numerators for an affine orbit

The gcd of the initial affine constant and the power gap divides every
rotated constant. Dividing by that gcd gives odd integer states with a
common additive term equal to the reduced denominator.
-/

set_option autoImplicit false

namespace SyracuseLag

/-- The affine constant of two successive words is obtained by composing their rows. -/
private theorem append_affine_constant (u v : List ℕ) :
    syracuseAffineConstant (u ++ v) =
      3 ^ v.length * syracuseAffineConstant u + 2 ^ u.sum * syracuseAffineConstant v := by
  induction u with
  | nil => simp [syracuseAffineConstant]
  | cons a u ih =>
    simp only [List.cons_append, syracuseAffineConstant, List.length_append, List.sum_cons]
    rw [ih, pow_add, pow_add]
    ring

/-- Moving the first letter to the end gives the exact row for the affine constants. -/
private theorem rotate_one_affine_constant (u : List ℕ) (hu : u ≠ [])
    (hg : 3 ^ u.length < 2 ^ u.sum) :
    2 ^ u.head! * syracuseAffineConstant (u.rotate 1) =
      3 * syracuseAffineConstant u + (2 ^ u.sum - 3 ^ u.length) := by
  cases u with
  | nil => contradiction
  | cons a v =>
    have hbalance :
        2 ^ a * syracuseAffineConstant ((a :: v).rotate 1) + 3 ^ (a :: v).length =
          3 * syracuseAffineConstant (a :: v) + 2 ^ (a :: v).sum := by
      simp only [List.rotate_cons_succ, List.rotate_zero, append_affine_constant,
        List.sum_cons, List.length_cons, syracuseAffineConstant,
        List.length_nil, pow_zero, mul_zero, add_zero]
      rw [pow_add, pow_succ]
      ring
    simp only [List.head!_cons]
    omega

/-- The letter at any cyclic cut is the head of its rotation. -/
private theorem head_cyclic_letter (w : List ℕ) (hp : 0 < w.length) (i : ℕ) :
    (w.rotate i).head! = letter w i := by
  have hi := Nat.mod_lt i hp
  rw [← List.rotate_mod w i, List.head!_eq_head?_getD, List.head?_rotate hi,
    List.getElem?_eq_getElem hi, letter, List.getD_eq_getElem w 0 hi]
  rfl

/-- The first affine term is odd and the later terms are even. -/
private theorem odd_affine_constant (u : List ℕ) (hu : u ≠ [])
    (hpos : ∀ a ∈ u, 0 < a) : Odd (syracuseAffineConstant u) := by
  cases u with
  | nil => contradiction
  | cons a v =>
    have ha := hpos a List.mem_cons_self
    change Odd (3 ^ v.length + 2 ^ a * syracuseAffineConstant v)
    exact ((by decide : Odd (3 : ℕ)).pow).add_even
      ((even_two.pow_of_ne_zero ha.ne').mul_right _)

/-- The positive power gap is odd. -/
private theorem odd_affine_gap (w : List ℕ) (hg : 3 ^ w.length < 2 ^ w.sum) :
    Odd (2 ^ w.sum - 3 ^ w.length) := by
  have hsum : w.sum ≠ 0 := by
    intro h
    rw [h, pow_zero] at hg
    have hthree : 0 < (3 : ℕ) ^ w.length := by positivity
    omega
  rw [Nat.odd_sub' hg.le]
  exact iff_of_true ((by decide : Odd (3 : ℕ)).pow) (even_two.pow_of_ne_zero hsum)

/-- An odd cofactor uniquely determines the exponent in a power-of-two factorization. -/
private theorem odd_cofactor_unique {a b x y : ℕ} (hx : ¬ 2 ∣ x) (hy : ¬ 2 ∣ y)
    (he : (2 : ℕ) ^ a * x = 2 ^ b * y) : a = b ∧ x = y := by
  have hx0 : x ≠ 0 := fun hz => hx (hz ▸ dvd_zero 2)
  have hy0 : y ≠ 0 := fun hz => hy (hz ▸ dvd_zero 2)
  have hf := congrArg (fun k : ℕ => k.factorization 2) he
  beta_reduce at hf
  rw [Nat.factorization_mul (by positivity) hx0, Nat.factorization_mul (by positivity) hy0,
    Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_pow_self Nat.prime_two,
    Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hx,
    Nat.factorization_eq_zero_of_not_dvd hy] at hf
  have hab : a = b := by simpa only [Nat.add_zero] using hf
  refine ⟨hab, Nat.eq_of_mul_eq_mul_left (show 0 < (2 : ℕ) ^ a by positivity) ?_⟩
  simpa only [hab] using he

/-- The reduced numerators of a primitive affine word are distinct odd periodic
states with a common additive term in the exact rows. -/
theorem scaled_orbit (w : List ℕ) (hpos : ∀ a ∈ w, 0 < a)
    (hprim : ∀ t : ℕ, 0 < t → t < w.length → w.rotate t ≠ w)
    (hg : 3^w.length < 2^w.sum) :
    let D := 2 ^ w.sum - 3 ^ w.length
    let g := Nat.gcd D (syracuseAffineConstant w)
    let K := D / g
    ∃ X : ℕ → ℕ, 0 < g ∧ 0 < K ∧ g * K = D ∧
      (∀ i, g * X i = syracuseAffineConstant (w.rotate i)) ∧
      (∀ i, X (i+w.length) = X i) ∧
      (∀ i, X i % 2 ≠ 0) ∧
      (∀ i, 2 ^ (letter w i) * X (i+1) = 3 * X i + K) ∧
      (∀ i t, 0 < t → t < w.length → X i ≠ X (i+t)) := by
  intro D g K
  have hw : w ≠ [] := by
    rintro rfl
    simp at hg
  have hp := List.length_pos_iff.mpr hw
  have hD : 0 < D := Nat.sub_pos_of_lt hg
  have hgd : g ∣ D := Nat.gcd_dvd_left _ _
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ hD
  have hfactorD : g * K = D := Nat.mul_div_cancel' hgd
  have hKpos : 0 < K := by
    apply Nat.pos_of_ne_zero
    intro hzero
    rw [hzero, mul_zero] at hfactorD
    omega
  have hgodd : Odd g :=
    (Nat.odd_mul.mp (show Odd (g * K) by rw [hfactorD]; exact odd_affine_gap w hg)).1
  have hconst (i : ℕ) :
      2 ^ letter w i * syracuseAffineConstant (w.rotate (i+1)) =
        3 * syracuseAffineConstant (w.rotate i) + D := by
    have hsum := (List.rotate_perm w i).sum_eq
    have hr := rotate_one_affine_constant (w.rotate i) (by simpa using hw)
      (by simpa only [List.length_rotate, hsum] using hg)
    simpa only [head_cyclic_letter w hp i, List.rotate_rotate, List.length_rotate, hsum] using hr
  have hdvd (i : ℕ) : g ∣ syracuseAffineConstant (w.rotate i) := by
    induction i with
    | zero => simpa only [List.rotate_zero] using Nat.gcd_dvd_right D (syracuseAffineConstant w)
    | succ i ih =>
      have h := dvd_add (dvd_mul_of_dvd_right ih 3) hgd
      rw [← hconst i] at h
      exact (hgodd.coprime_two_right.pow_right _).dvd_of_dvd_mul_left h
  let X (i : ℕ) := syracuseAffineConstant (w.rotate i) / g
  have hfactor (i : ℕ) : g * X i = syracuseAffineConstant (w.rotate i) :=
    Nat.mul_div_cancel' (hdvd i)
  have hperiod (i : ℕ) : X (i+w.length) = X i := by
    unfold X
    rw [← List.rotate_rotate, ← List.length_rotate w i, List.rotate_length]
  have hodd (i : ℕ) : X i % 2 ≠ 0 := by
    have h := odd_affine_constant (w.rotate i) (by simpa using hw)
      (fun a ha => hpos a (List.mem_rotate.mp ha))
    rw [← hfactor i] at h
    rw [Nat.odd_iff.mp (Nat.odd_mul.mp h).2]
    decide
  have hstep (i : ℕ) : 2 ^ letter w i * X (i+1) = 3 * X i + K := by
    apply Nat.eq_of_mul_eq_mul_left hgpos
    calc
      _ = 2 ^ letter w i * (g * X (i+1)) := by ring
      _ = 3 * (g * X i) + g * K := by rw [hfactor, hfactor, hfactorD]; exact hconst i
      _ = _ := by ring
  have hnext {i j : ℕ} (he : X i = X j) :
      letter w i = letter w j ∧ X (i+1) = X (j+1) := by
    apply odd_cofactor_unique
      (fun h => hodd (i+1) (Nat.mod_eq_zero_of_dvd h))
      (fun h => hodd (j+1) (Nat.mod_eq_zero_of_dvd h))
    rw [hstep i, hstep j, he]
  refine ⟨X, hgpos, hKpos, hfactorD, hfactor, hperiod, hodd, hstep, ?_⟩
  intro i t ht hlt he
  have hstates (k : ℕ) : X (i+k) = X (i+t+k) := by
    induction k with
    | zero => simpa only [Nat.add_zero] using he
    | succ k ih => simpa only [Nat.add_assoc] using (hnext ih).2
  have hrot : w.rotate i = w.rotate (i+t) := by
    apply List.ext_getElem (by simp only [List.length_rotate])
    intro k _ _
    have h := (hnext (hstates k)).1
    simp only [letter, List.getD_eq_getElem w 0 (Nat.mod_lt _ hp)] at h
    simpa only [List.getElem_rotate, Nat.add_comm k i, Nat.add_comm k (i+t)] using h
  apply hprim t ht hlt
  apply List.rotate_injective i
  change (w.rotate t).rotate i = w.rotate i
  rw [List.rotate_rotate, Nat.add_comm t i]
  exact hrot.symm

end SyracuseLag

/-!
# An integer form of the growth bound

Multiplication by a common dyadic and decimal scale eliminates the
geometric sum from the exported inequality.
-/

set_option autoImplicit false

namespace SyracuseLag

/-- Clear all denominators in the bound on the period. -/
theorem integer_form (p d S : ℕ) (h : 200 * (p : ℝ) ≤ (S : ℝ) * SyracuseCapacity.geom d) :
    117*p*200^d ≤ (317^d-200^d)*S := by
  have hgeom : 117 * SyracuseCapacity.geom d * (200:ℝ)^d =
      200 * ((317:ℝ)^d - (200:ℝ)^d) := by
    have hg := SyracuseCapacity.geom_formula d
    rw [div_pow] at hg
    have hm : (117/200 * SyracuseCapacity.geom d) * (200:ℝ)^d =
        ((317:ℝ)^d / 200^d - 1) * 200^d := congrArg (fun z : ℝ => z * 200^d) hg
    rw [sub_mul, div_mul_cancel₀ _ (by positivity), one_mul] at hm
    linarith only [hm]
  have hd : (200:ℕ)^d ≤ 317^d := Nat.pow_le_pow_left (by decide) _
  have hfinal : 117 * (p : ℝ) * (200:ℝ)^d ≤ ((317:ℝ)^d - (200:ℝ)^d) * S := by
    have h₁ := mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ 117 * (200:ℝ)^d)
    have h₂ : 117 * SyracuseCapacity.geom d * (200:ℝ)^d * S =
        200 * ((317:ℝ)^d - 200^d) * S := congrArg (fun z : ℝ => z * S) hgeom
    linarith only [h₁, h₂]
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hd]
  exact_mod_cast hfinal

end SyracuseLag

/-!
# Numerical thresholds for integral words

At every candidate period the geometric estimate forces a positive difference
sum of at least nine, and a lag of at most 48 forces at least 17 disagreements.
-/

set_option autoImplicit false

namespace SyracuseLag

/-- The linear charge for large binary logarithms stays below the scaled period. -/
private theorem wide_threshold_charge (q : ℕ) (hq : 39 ≤ q) :
    2711 * (200 * (177 + 76 * q) + 5616) < 200 * 2 ^ q := by
  induction q, hq using Nat.le_induction with
  | base => decide
  | succ q hq ih =>
    calc
      _ ≤ 2711 * ((200 * (177 + 76 * q) + 5616) * 2) :=
        Nat.mul_le_mul_left 2711 (by omega)
      _ = (2711 * (200 * (177 + 76 * q) + 5616)) * 2 := by rw [Nat.mul_assoc]
      _ < (200 * 2 ^ q) * 2 := Nat.mul_lt_mul_of_pos_right ih (by decide)
      _ = _ := by rw [pow_succ, Nat.mul_assoc]

/-- The charge for 16 disagreements and a lag of 48 stays below every candidate period. -/
private theorem threshold_charge_lt_period (p : ℕ) (hp : 190537 ≤ p) :
    2711 * (200 * origin_bits p + 5616) < 200 * p := by
  have hp0 : p ≠ 0 := by omega
  unfold origin_bits
  dsimp only
  split
  · rename_i hp23
    by_cases hp18 : p < 2 ^ 18
    · have hq := Nat.log_lt_of_lt_pow hp0 hp18
      omega
    · have hq := Nat.log_lt_of_lt_pow hp0 hp23
      omega
  · rename_i hp23
    split
    · rename_i hp39
      have hq := Nat.log_lt_of_lt_pow hp0 hp39
      omega
    · rename_i hp39
      have hq := Nat.le_log_of_pow_le (by decide : 1 < 2) (le_of_not_gt hp39)
      exact (wide_threshold_charge _ hq).trans_le
        (Nat.mul_le_mul_left 200 (Nat.pow_log_le_self _ hp0))

/-- The cyclic estimate forces at least nine units of positive difference, and at least
17 disagreements for lags of at most 48. -/
theorem integral_thresholds (p d E t : ℕ) (hp : 190537 ≤ p)
    (hm : d ≤ 2*E)
    (h : 200 * (p : ℝ) ≤
      ((200*origin_bits p + min (117*t) (200*E) : ℕ) : ℝ) * SyracuseCapacity.geom d) :
    9 ≤ E ∧ (t ≤ 48 → 17 ≤ d) := by
  have hgeom16 : SyracuseCapacity.geom 16 < 2711 := by
    have hformula := SyracuseCapacity.geom_formula 16
    norm_num at hformula
    linarith only [hformula]
  have hthreshold : (2711 : ℝ) * ((200 * origin_bits p + 5616 : ℕ) : ℝ) < 200 * (p : ℝ) := by
    exact_mod_cast threshold_charge_lt_period p hp
  have hexclude (hd : d ≤ 16) (hmin : min (117 * t) (200 * E) ≤ 5616) : False := by
    have hgeom := (SyracuseCapacity.geom_mono hd).trans hgeom16.le
    have hcoefficient : ((200 * origin_bits p + min (117 * t) (200 * E) : ℕ) : ℝ) ≤
        ((200 * origin_bits p + 5616 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_left hmin (200 * origin_bits p)
    have hupper : ((200 * origin_bits p + min (117 * t) (200 * E) : ℕ) : ℝ) *
        SyracuseCapacity.geom d ≤ ((200 * origin_bits p + 5616 : ℕ) : ℝ) * 2711 :=
      mul_le_mul hcoefficient hgeom (SyracuseCapacity.geom_nonneg d) (by positivity)
    rw [mul_comm _ (2711 : ℝ)] at hupper
    exact (not_lt_of_ge h) (hupper.trans_lt hthreshold)
  constructor
  · by_contra! he
    exact hexclude (by omega) ((min_le_right _ _).trans (by omega))
  · intro ht
    by_contra! hd
    exact hexclude (by omega) ((min_le_left _ _).trans (by omega))

end SyracuseLag

/-!
# The reduced denominator and cyclic self-comparisons

Compare at the shorter of a lag and its complement. Both distances and
positive masses agree for these two lags. The normalized numerator orbit
supplies all assumptions needed by the two valuation arguments.
-/

set_option autoImplicit false

namespace SyracuseLag

open SyracuseCapacity (geom)

/-- The denominator charge vanishes in the integral case. -/
lemma denominator_one (D C : ℕ) (hD : 0 < D) (hd : D ∣ C) :
    Nat.clog 2 (D / Nat.gcd D C) = 0 := by
  have hg : Nat.gcd D C = D := Nat.dvd_antisymm (Nat.gcd_dvd_left _ _)
    (Nat.dvd_gcd (dvd_refl _) hd)
  rw [hg, Nat.div_self hD]
  decide

/-- Compare at the shorter lag using one common cut and the minimum of two height bounds. -/
theorem rotation_estimates (w : List ℕ) (hpositive : ∀ a ∈ w, 0 < a)
    (hprimitive : ∀ t : ℕ, 0 < t → t < w.length → w.rotate t ≠ w)
    (hgap : 3 ^ w.length < 2 ^ w.sum) (t : ℕ) (ht₀ : 0 < t) (ht : t < w.length) :
    let D := 2 ^ w.sum - 3 ^ w.length
    let K := D / Nat.gcd D (syracuseAffineConstant w)
    let B := Nat.clog 2 K + origin_bits w.length
    200 * (w.length : ℝ) ≤
      ((200*B + min (117*min t (w.length-t)) (200*mass w t) : ℕ) : ℝ) * geom (distance w t) ∧
    (100*B ≤ w.length → 4 ≤ distance w t) := by
  intro D K B
  let g := Nat.gcd D (syracuseAffineConstant w)
  obtain ⟨X, hg, _, hD, hX, hper, hodd, hrow, hdist⟩ :=
    scaled_orbit w hpositive hprimitive hgap
  obtain ⟨a, hx, hy⟩ := exists_origin w (ht₀.trans ht) hgap g K X hg hD hX
  have hb : 3 ≤ B := (origin_three _).trans (Nat.le_add_left _ _)
  let r := min t (w.length-t)
  have hr₀ : 0 < r := lt_min ht₀ (Nat.sub_pos_of_lt ht)
  have hr : r < w.length := lt_of_le_of_lt (min_le_left _ _) ht
  have hd : distance w r = distance w t := by
    rcases min_choice t (w.length-t) with h | h
    · rw [show r = t from h]
    · rw [show r = w.length-t from h, distance_complement _ _ ht.le]
  have hm : mass w r = mass w t := by
    rcases min_choice t (w.length-t) with h | h
    · rw [show r = t from h]
    · rw [show r = w.length-t from h, mass_complement _ _ ht.le]
  have result := compare_lag w hpositive a r K B X hr₀ hr hb hper hodd hrow
    (fun i => hdist i r hr₀ hr) hx (hy r)
  rw [hd, hm] at result
  exact ⟨result.1, result.2.1⟩

/-- Return a natural inequality, the absolute threshold and its integral specialization. -/
theorem denominator_estimates (w : List ℕ) (hpositive : ∀ a ∈ w, 0 < a)
    (hprimitive : ∀ t : ℕ, 0 < t → t < w.length → w.rotate t ≠ w)
    (hgap : 3 ^ w.length < 2 ^ w.sum) (t : ℕ) (ht₀ : 0 < t) (ht : t < w.length) :
    let p := w.length
    let D := 2 ^ w.sum - 3 ^ p
    let K := D / Nat.gcd D (syracuseAffineConstant w)
    let B := Nat.clog 2 K + origin_bits p
    let d := distance w t
    let E := mass w t
    let r := min t (p-t)
    117*p*200^d ≤ (317^d-200^d)*(200*B + min (117*r) (200*E)) ∧
    (100*B ≤ p → 4 ≤ d) ∧
    (D ∣ syracuseAffineConstant w → 190537 ≤ p →
      4 ≤ d ∧ 9 ≤ E ∧ (r ≤ 48 → 17 ≤ d)) := by
  intro p D K B d E r
  obtain ⟨h, hf⟩ := rotation_estimates w hpositive hprimitive hgap t ht₀ ht
  refine ⟨integer_form _ _ _ h, hf, ?_⟩
  intro hdiv hp
  have hz := denominator_one _ _ (Nat.sub_pos_of_lt hgap) hdiv
  rw [hz, Nat.zero_add] at h hf
  exact ⟨hf (origin_small _ hp), integral_thresholds p d E r hp (twice_mass w t) h⟩

/-- The Boolean counter counts exactly the unequal periodically indexed letters. -/
theorem distance_letters (w : List ℕ) (t : ℕ) : distance w t =
    ((Finset.range w.length).filter (fun i =>
      w.getD (i % w.length) 0 ≠ w.getD ((i+t) % w.length) 0)).card := by
  apply congrArg Finset.card
  ext i
  rw [Finset.mem_filter, Finset.mem_filter]
  unfold differs letter
  apply and_congr_right
  intro _
  simp

end SyracuseLag

/-- Every primitive positive word with positive power gap obeys a simultaneous
lower bound on its reduced denominator, lag distances and positive shift masses. -/
theorem SyracuseLag.cyclic_denominator (w : List ℕ)
    (hpositive : ∀ a ∈ w, 0 < a)
    (hprimitive : ∀ t : ℕ, 0 < t → t < w.length → w.rotate t ≠ w)
    (hgap : 3 ^ w.length < 2 ^ w.sum) :
    ∀ t : ℕ, 0 < t → t < w.length →
      let p := w.length
      let D := 2 ^ w.sum - 3 ^ p
      let K := D / Nat.gcd D (syracuseAffineConstant w)
      let q := Nat.log 2 p
      let B := Nat.clog 2 K + (if p < 2^23 then q+25 else if p < 2^39 then q+43 else 177+76*q)
      let d := ((Finset.range p).filter (fun i =>
        w.getD (i % p) 0 ≠ w.getD ((i+t) % p) 0)).card
      let E := ∑ i ∈ Finset.range p, (w.getD ((i+t) % p) 0 - w.getD (i % p) 0)
      let r := min t (p-t)
      117*p*200^d ≤ (317^d-200^d)*(200*B + min (117*r) (200*E)) ∧
      (100*B ≤ p → 4 ≤ d) ∧
      (D ∣ syracuseAffineConstant w → 190537 ≤ p →
        4 ≤ d ∧ 9 ≤ E ∧ (r ≤ 48 → 17 ≤ d)) := by
  intro t ht₀ ht
  have h := SyracuseLag.denominator_estimates w hpositive hprimitive hgap t ht₀ ht
  dsimp only at h
  rw [SyracuseLag.distance_letters] at h
  exact h

/-!
# Counting mismatches in a return window

Before a modular return, the separation of the earlier multiples makes the
map from window offsets and edge indices to cyclic cuts injective.
-/

set_option autoImplicit false

namespace SyracuseLag

/-- The shorter circular distance from zero to the `j`th multiple of the lag. -/
def return_distance (p t j : ℕ) : ℕ :=
  min ((j*t)%p) (p-(j*t)%p)

/-- Periodic indexing assigns equal letters to congruent cuts. -/
private theorem letter_of_congr (w : List ℕ) {x y : ℕ} (h : Nat.ModEq w.length x y) :
    letter w x = letter w y := by
  exact congrArg (fun i => w.getD i 0) h

/-- A chain with different endpoints contains an edge with different letters. -/
private theorem changed_edge {f : ℕ → ℕ} {k : ℕ} (hk : 0 < k) (h : f 0 ≠ f k) :
    ∃ j < k, f j ≠ f (j + 1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases he : f k = f (k + 1)
    · have hn : f 0 ≠ f k := fun hh => h (hh.trans he)
      have hk' : 0 < k := by
        by_cases hk' : k = 0
        · exact (hn (by rw [hk'])).elim
        · omega
      obtain ⟨j, hj, hd⟩ := ih hk' hn
      exact ⟨j, hj.trans (Nat.lt_succ_self _), hd⟩
    · exact ⟨k, Nat.lt_succ_self _, he⟩

/-- Equal cyclic cuts from two ordered edge indices in the rectangle have equal coordinates. -/
private theorem grid_eq_of_le {p t k N s i l j h : ℕ} (hp : 0 < p) (hN : N ≤ p)
    (hsep : ∀ d : ℕ, 0 < d → d < k → N ≤ return_distance p t d)
    (hi : i < N) (hl : l < N) (hjh : j ≤ h) (hh : h < k)
    (he : (s + i + j*t) % p = (s + l + h*t) % p) : i = l ∧ j = h := by
  have hshift : h*t = j*t + (h-j)*t := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hjh]
  have hm : Nat.ModEq p (i + (s + j*t)) (l + (h-j)*t + (s + j*t)) := by
    rw [show i + (s + j*t) = s + i + j*t by omega,
      show l + (h-j)*t + (s + j*t) = s + l + h*t by rw [hshift]; omega]
    exact he
  have hc := Nat.ModEq.add_right_cancel' (s + j*t) hm
  rcases eq_or_lt_of_le hjh with hj | hj
  · subst h
    have hc' : Nat.ModEq p i l := by simpa only [Nat.sub_self, Nat.zero_mul, Nat.add_zero] using hc
    change i % p = l % p at hc'
    rw [Nat.mod_eq_of_lt (hi.trans_le hN), Nat.mod_eq_of_lt (hl.trans_le hN)] at hc'
    exact ⟨hc', rfl⟩
  · let r := ((h-j)*t) % p
    have hrp : r < p := Nat.mod_lt _ hp
    have hr : N ≤ r ∧ N ≤ p-r := le_min_iff.mp (hsep (h-j) (by omega) (by omega))
    have hre : Nat.ModEq p ((h-j)*t) r := by
      change ((h-j)*t) % p = r % p
      simp only [r, Nat.mod_mod]
    have hd := hc.trans (hre.add_left l)
    change i % p = (l+r) % p at hd
    rw [Nat.mod_eq_of_lt (hi.trans_le hN), Nat.mod_eq_of_lt (by omega : l+r < p)] at hd
    omega

/-- A window at a derived return lag contains at most the original lag's disagreement count. -/
theorem window_count (w : List ℕ) (a t k N : ℕ)
    (hk : 0 < k) (hN : N ≤ w.length)
    (hsep : ∀ j : ℕ, 0 < j → j < k → N ≤ return_distance w.length t j) :
    ((Finset.range N).filter (fun i =>
      differs w (return_distance w.length t k) (a+i))).card ≤ distance w t := by
  by_cases hNz : N = 0
  · simp [hNz]
  have hp : 0 < w.length := by omega
  let b := return_distance w.length t k
  let r := (k*t) % w.length
  let s := if r = b then a else a+b
  have hres : Nat.ModEq w.length (k*t) r := by
    change (k*t) % w.length = r % w.length
    simp only [r, Nat.mod_mod]
  have hend (i : ℕ) (hi : letter w (a+i) ≠ letter w (a+i+b)) :
      letter w (s+i) ≠ letter w (s+i+k*t) := by
    by_cases hr : r = b
    · have hmod := hres.add_left (a+i)
      rw [hr] at hmod
      simpa only [s, if_pos hr, letter_of_congr w hmod] using hi
    · have hb : b = w.length-r := by
        rcases min_choice r (w.length-r) with hh | hh
        · exact (hr hh.symm).elim
        · exact hh
      have hrlt : r < w.length := Nat.mod_lt _ hp
      have hsum : b+r = w.length := by omega
      have hmod := hres.add_left b
      rw [hsum] at hmod
      have hzero : Nat.ModEq w.length w.length 0 := by simp [Nat.ModEq]
      have hmod' := (hmod.trans hzero).add_left (a+i)
      rw [Nat.add_zero] at hmod'
      dsimp only [s]
      rw [if_neg hr, show a+b+i+k*t = a+i+(b+k*t) by omega, letter_of_congr w hmod',
        show a+b+i = a+i+b by omega]
      exact hi.symm
  let I := (Finset.range N).filter (fun i => differs w b (a+i))
  let P := (I.product (Finset.range k)).filter (fun ij => differs w t (s+ij.1+ij.2*t))
  let F (ij : ℕ × ℕ) := (s+ij.1+ij.2*t) % w.length
  change I.card ≤ distance w t
  have hproj : I ⊆ P.image Prod.fst := by
    intro i hi
    have hbad : letter w (a+i) ≠ letter w (a+i+b) := of_decide_eq_true (Finset.mem_filter.mp hi).2
    have hends : letter w (s+i+0*t) ≠ letter w (s+i+k*t) := by
      simpa only [Nat.zero_mul, Nat.add_zero] using hend i hbad
    obtain ⟨j, hj, hd⟩ := changed_edge (f := fun j => letter w (s+i+j*t)) hk hends
    refine Finset.mem_image.mpr ⟨(i,j), Finset.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
    · exact Finset.mem_product.mpr ⟨hi, Finset.mem_range.mpr hj⟩
    · change decide (letter w (s+i+j*t) ≠ letter w (s+i+j*t+t)) = true
      exact decide_eq_true (by simpa only [Nat.add_mul, Nat.one_mul, Nat.add_assoc] using hd)
  calc
    I.card ≤ (P.image Prod.fst).card := Finset.card_le_card hproj
    _ ≤ P.card := Finset.card_image_le
    _ ≤ distance w t := by
      unfold distance
      apply Finset.card_le_card_of_injOn F
      · rintro ⟨i,j⟩ hij
        have hbad : differs w t (s+i+j*t) = true := (Finset.mem_filter.mp (Finset.mem_coe.mp hij)).2
        have hmod : Nat.ModEq w.length (s+i+j*t) (F (i,j)) := by
          change (s+i+j*t) % w.length = F (i,j) % w.length
          simp only [F, Nat.mod_mod]
        have hd : letter w (F (i,j)) ≠ letter w (F (i,j)+t) := by
          rw [← letter_of_congr w hmod, ← letter_of_congr w (hmod.add_right t)]
          exact of_decide_eq_true hbad
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hp), decide_eq_true hd⟩
      · rintro ⟨i,j⟩ hij ⟨l,h⟩ hlh he
        have hi' := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hij)).1
        have hl' := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hlh)).1
        have hi := Finset.mem_range.mp (Finset.mem_filter.mp hi'.1).1
        have hl := Finset.mem_range.mp (Finset.mem_filter.mp hl'.1).1
        have hj := Finset.mem_range.mp hi'.2
        have hh := Finset.mem_range.mp hl'.2
        rcases le_total j h with hjh | hhj
        · obtain ⟨hil, hjh'⟩ := grid_eq_of_le hp hN hsep hi hl hjh hh he
          exact Prod.ext hil hjh'
        · obtain ⟨hli, hhj'⟩ := grid_eq_of_le hp hN hsep hl hi hhj hj he.symm
          exact Prod.ext hli.symm hhj'.symm

end SyracuseLag

/-!
# A return estimate in terms of the original lag

A modular return changes the physical lag of a comparison. A prefix
valuation bound at that derived lag can still use the original distance
when previous multiples are spaced at least the length of the window.
-/

set_option autoImplicit false

namespace SyracuseLag

/-- A direct return gives a finite window estimate for the original mismatch count. -/
theorem return_estimate (w : List ℕ) (hpositive : ∀ a ∈ w, 0 < a)
    (hprimitive : ∀ t : ℕ, 0 < t → t < w.length → w.rotate t ≠ w)
    (hgap : 3 ^ w.length < 2 ^ w.sum) (t k N : ℕ) (hk : 0 < k) (hN : N ≤ w.length)
    (hb : 0 < return_distance w.length t k)
    (hsep : ∀ j : ℕ, 0 < j → j < k → N ≤ return_distance w.length t j) :
    let D := 2 ^ w.sum - 3 ^ w.length
    let K := D / Nat.gcd D (syracuseAffineConstant w)
    let B := Nat.clog 2 K + origin_bits w.length
    let d := distance w t
    let b := return_distance w.length t k
    117*(N+1)*200^(d+1) ≤ (317^(d+1)-200^(d+1))*(200*B + min (117*b) (200*mass w b)) := by
  intro D K B d b
  have hp : 0 < w.length := List.length_pos_iff.mpr (by
    intro h
    simp [h] at hgap)
  have hb' : b < w.length := lt_of_le_of_lt (min_le_left _ _) (Nat.mod_lt _ hp)
  obtain ⟨X, hg, _, hD, hX, hper, hodd, hrow, hdist⟩ :=
    scaled_orbit w hpositive hprimitive hgap
  obtain ⟨a, hx, hy⟩ := exists_origin w hp hgap _ K X hg hD hX
  have hB : 3 ≤ B := (origin_three _).trans (Nat.le_add_left _ _)
  have h := compare_lag w hpositive a b K B X hb hb' hB hper hodd hrow
    (fun i => hdist i b hb hb') hx (hy b)
  exact integer_form _ _ _ (h.2.2 N d (window_count w a t k N hk hN hsep))

end SyracuseLag

/-- Quantitative restrictions on the reduced denominator from every cyclic
comparison and every well-spaced modular return of the same lag. -/
theorem syracuse_primitive_word_rotation_denominator (w : List ℕ)
    (hpositive : ∀ a ∈ w, 0 < a)
    (hprimitive : ∀ t : ℕ, 0 < t → t < w.length → w.rotate t ≠ w)
    (hgap : 3 ^ w.length < 2 ^ w.sum) :
    ∀ t : ℕ, 0 < t → t < w.length →
      let p := w.length
      let D := 2 ^ w.sum - 3 ^ p
      let K := D / Nat.gcd D (syracuseAffineConstant w)
      let q := Nat.log 2 p
      let B := Nat.clog 2 K + (if p < 2^23 then q+25 else if p < 2^39 then q+43 else 177+76*q)
      let d := ((Finset.range p).filter (fun i =>
        w.getD (i % p) 0 ≠ w.getD ((i+t) % p) 0)).card
      let E := ∑ i ∈ Finset.range p, (w.getD ((i+t) % p) 0 - w.getD (i % p) 0)
      let r := min t (p-t)
      117*p*200^d ≤ (317^d-200^d)*(200*B + min (117*r) (200*E)) ∧
      (100*B ≤ p → 4 ≤ d) ∧
      (D ∣ syracuseAffineConstant w → 190537 ≤ p →
        4 ≤ d ∧ 9 ≤ E ∧ (r ≤ 48 → 17 ≤ d)) ∧
      (∀ k N : ℕ, 0 < k → N ≤ p →
        let ρ := fun j : ℕ => min ((j*t)%p) (p-(j*t)%p)
        let b := ρ k
        let E' := ∑ i ∈ Finset.range p, (w.getD ((i+b) % p) 0 - w.getD (i % p) 0)
        0 < b → (∀ j : ℕ, 0 < j → j < k → N ≤ ρ j) →
          117*(N+1)*200^(d+1) ≤ (317^(d+1)-200^(d+1))*(200*B + min (117*b) (200*E'))) := by
  intro t ht₀ ht
  have h := SyracuseLag.cyclic_denominator w hpositive hprimitive hgap t ht₀ ht
  refine ⟨h.1, h.2.1, h.2.2, ?_⟩
  intro k N hk hN ρ b E' hb hsep
  have hr := SyracuseLag.return_estimate w hpositive hprimitive hgap t k N hk hN hb hsep
  dsimp only at hr
  rw [SyracuseLag.distance_letters] at hr
  exact hr

theorem solution (w : List ℕ)
    (hpositive : ∀ a ∈ w, 0 < a)
    (hprimitive : ∀ t : ℕ, 0 < t → t < w.length → w.rotate t ≠ w)
    (hgap : 3 ^ w.length < 2 ^ w.sum) :
    ∀ t : ℕ, 0 < t → t < w.length →
      let p := w.length
      let D := 2 ^ w.sum - 3 ^ p
      let K := D / Nat.gcd D (syracuseAffineConstant w)
      let q := Nat.log 2 p
      let B := Nat.clog 2 K + (if p < 2^23 then q+25 else if p < 2^39 then q+43 else 177+76*q)
      let d := ((Finset.range p).filter (fun i =>
        w.getD (i % p) 0 ≠ w.getD ((i+t) % p) 0)).card
      let E := ∑ i ∈ Finset.range p, (w.getD ((i+t) % p) 0 - w.getD (i % p) 0)
      let r := min t (p-t)
      117*p*200^d ≤ (317^d-200^d)*(200*B + min (117*r) (200*E)) ∧
      (100*B ≤ p → 4 ≤ d) ∧
      (D ∣ syracuseAffineConstant w → 190537 ≤ p →
        4 ≤ d ∧ 9 ≤ E ∧ (r ≤ 48 → 17 ≤ d)) ∧
      (∀ k N : ℕ, 0 < k → N ≤ p →
        let ρ := fun j : ℕ => min ((j*t)%p) (p-(j*t)%p)
        let b := ρ k
        let E' := ∑ i ∈ Finset.range p, (w.getD ((i+b) % p) 0 - w.getD (i % p) 0)
        0 < b → (∀ j : ℕ, 0 < j → j < k → N ≤ ρ j) →
          117*(N+1)*200^(d+1) ≤ (317^(d+1)-200^(d+1))*(200*B + min (117*b) (200*E'))) :=
  syracuse_primitive_word_rotation_denominator w hpositive hprimitive hgap
