-- Prove2me | solution 1 for PriorAgnosticAgg.Reg01_power_mean_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T08:59:41.756083+00:00
-- url     : https://prove2.me/submissions/a4abd8d4-7008-404d-8d2d-c566b5a72561

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_24.hex_86.Thm_PriorAgnosticAgg_RegGen_parity_ge
import Theorems.hex_ef.hex_60.Thm_PriorAgnosticAgg_RegGen_ge_diag
import Theorems.hex_6e.hex_92.Thm_PriorAgnosticAgg_RegGen_power_mean_iff

universe u

namespace PriorAgnosticAgg

/-- parity lower bounds, Reg_{0,1} conjuncts placed where the RegGen ones were -/
lemma parity01 (f : ℝ → ℝ → ℝ) (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a + 2 * b + c = 1) :
    True ∧
    ((a * f (b / (a + b)) (b / (a + b)) ^ 2 + b * (1 - f (b / (a + b)) (b / (c + b))) ^ 2
        + b * (1 - f (b / (c + b)) (b / (a + b))) ^ 2 + c * f (b / (c + b)) (b / (c + b)) ^ 2 : ℝ)
        : EReal) ≤ Reg.{u} f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) ∧
    True ∧
    ((a * (1 - f (a / (b + a)) (a / (b + a))) ^ 2 + b * f (a / (b + a)) (c / (b + c)) ^ 2
        + b * f (c / (b + c)) (a / (b + a)) ^ 2 + c * (1 - f (c / (b + c)) (c / (b + c))) ^ 2 : ℝ)
        : EReal) ≤ Reg.{u} f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) :=
  ⟨trivial, (RegGen_parity_ge.{u} f a b c ha hb hc h).1, trivial,
    (RegGen_parity_ge.{u} f a b c ha hb hc h).2.2.1⟩

namespace PMSharp

lemma diag (p : ℝ) (hp : p ≠ 0) {y : ℝ} (hy : 0 ≤ y) : ((y ^ p + y ^ p) / 2) ^ (1 / p) = y := by
  have : (y ^ p + y ^ p) / 2 = y ^ p := by ring
  rw [this, ← Real.rpow_mul hy, mul_one_div_cancel hp, Real.rpow_one]

/-- `r ≤ M_p(x, y)` for every `p ≥ k`, from `r^k ≤ (x^k + y^k)/2` (convexity of `t ↦ t^{p/k}`). -/
lemma lower (k : ℕ) (hk : 0 < k) (p : ℝ) (hp : (k : ℝ) ≤ p) {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hr : 0 ≤ r) (h : r ^ k ≤ (x ^ k + y ^ k) / 2) :
    r ≤ ((x ^ p + y ^ p) / 2) ^ (1 / p) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hp0 : 0 < p := lt_of_lt_of_le hk0 hp
  have hq : 1 ≤ p / k := by rw [le_div_iff₀ hk0]; linarith
  have hxk : 0 ≤ x ^ k := pow_nonneg hx k
  have hyk : 0 ≤ y ^ k := pow_nonneg hy k
  have hconv := (convexOn_rpow hq).2 (Set.mem_Ici.2 hxk) (Set.mem_Ici.2 hyk)
    (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have epow : ∀ z : ℝ, 0 ≤ z → (z ^ k) ^ (p / k) = z ^ p := by
    intro z hz
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz, mul_div_cancel₀ _ hk0.ne']
  rw [epow x hx, epow y hy] at hconv
  have hA : ((x ^ k + y ^ k) / 2) ^ (p / k) ≤ (x ^ p + y ^ p) / 2 := by
    have e : (x ^ k + y ^ k) / 2 = 1 / 2 * x ^ k + 1 / 2 * y ^ k := by ring
    rw [e]; linarith
  have hrp : r ^ p ≤ (x ^ p + y ^ p) / 2 := by
    calc r ^ p = (r ^ k) ^ (p / k) := (epow r hr).symm
      _ ≤ ((x ^ k + y ^ k) / 2) ^ (p / k) :=
          Real.rpow_le_rpow (pow_nonneg hr k) h (by positivity)
      _ ≤ _ := hA
  have := Real.rpow_le_rpow (Real.rpow_nonneg hr p) hrp (by positivity : (0:ℝ) ≤ 1 / p)
  rwa [← Real.rpow_mul hr, mul_one_div_cancel hp0.ne', Real.rpow_one] at this

/-- `M_p(x, y) ≤ r` for every `p ≤ -k`, from `(1/r)^k ≤ ((1/x)^k + (1/y)^k)/2`. -/
lemma upper (k : ℕ) (hk : 0 < k) (p : ℝ) (hp : p ≤ -(k : ℝ)) {x y r : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hr : 0 < r) (h : r⁻¹ ^ k ≤ (x⁻¹ ^ k + y⁻¹ ^ k) / 2) :
    ((x ^ p + y ^ p) / 2) ^ (1 / p) ≤ r := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set q := -p with hqdef
  have hq0 : 0 < q := by linarith
  have hkq : (k : ℝ) ≤ q := by linarith
  have ep : ∀ z : ℝ, 0 < z → z ^ p = z⁻¹ ^ q := by
    intro z hz
    rw [Real.inv_rpow hz.le, ← Real.rpow_neg hz.le, hqdef, neg_neg]
  rw [ep x hx, ep y hy]
  have hlow := lower k hk q hkq (inv_nonneg.2 hx.le) (inv_nonneg.2 hy.le) (inv_nonneg.2 hr.le) h
  set A := (x⁻¹ ^ q + y⁻¹ ^ q) / 2 with hA
  have hA0 : 0 ≤ A := by
    rw [hA]; have := Real.rpow_nonneg (inv_nonneg.2 hx.le) q
    have := Real.rpow_nonneg (inv_nonneg.2 hy.le) q; positivity
  have e : 1 / p = -(1 / q) := by rw [hqdef]; ring
  rw [e, Real.rpow_neg hA0]
  have hpos : 0 < A ^ (1 / q) := lt_of_lt_of_le (inv_pos.2 hr) hlow
  rw [inv_le_comm₀ hpos hr]
  exact hlow

end PMSharp

namespace PMNeg

lemma diag (p : ℝ) (hp : p ≠ 0) {y : ℝ} (hy : 0 ≤ y) : ((y ^ p + y ^ p) / 2) ^ (1 / p) = y := by
  have : (y ^ p + y ^ p) / 2 = y ^ p := by ring
  rw [this, ← Real.rpow_mul hy, mul_one_div_cancel hp, Real.rpow_one]

/-- one term of the weighted AM–GM step: `z^{-2} = (z^p)^θ (z^{-1})^{1-θ}` -/
lemma amgm_term {z Sp S1 θ p : ℝ} (hz : 0 < z) (hSp : 0 < Sp) (hS1 : 0 < S1) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) (hexp : p * θ - (1 - θ) = -2) :
    (z ^ 2)⁻¹ / (Sp ^ θ * S1 ^ (1 - θ)) ≤ θ * (z ^ p / Sp) + (1 - θ) * (z⁻¹ / S1) := by
  have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := θ) (w₂ := 1 - θ) (p₁ := z ^ p / Sp) (p₂ := z⁻¹ / S1) hθ0
    (by linarith) (div_nonneg (Real.rpow_nonneg hz.le p) hSp.le)
    (div_nonneg (inv_nonneg.2 hz.le) hS1.le) (by ring)
  have e : (z ^ p / Sp) ^ θ * (z⁻¹ / S1) ^ (1 - θ) = (z ^ 2)⁻¹ / (Sp ^ θ * S1 ^ (1 - θ)) := by
    rw [Real.div_rpow (Real.rpow_nonneg hz.le p) hSp.le, Real.div_rpow (inv_nonneg.2 hz.le) hS1.le]
    have e1 : (z ^ p) ^ θ = z ^ (p * θ) := by rw [← Real.rpow_mul hz.le]
    have e2 : (z⁻¹) ^ (1 - θ) = z ^ (-(1 - θ)) := by
      rw [Real.inv_rpow hz.le, Real.rpow_neg hz.le]
    have e3 : z ^ (p * θ) * z ^ (-(1 - θ)) = (z ^ 2)⁻¹ := by
      rw [← Real.rpow_add hz, show p * θ + -(1 - θ) = -2 by linarith, Real.rpow_neg hz.le]
      norm_num
    rw [e1, e2, div_mul_div_comm, e3]
  rw [e] at h; exact h

lemma poly_neg (uu : ℝ) (hu0 : 0 < uu) (hu1 : uu ≤ 1 / 100) :
    1 + 1 / (1 + 100 * uu) * ((1 - 4 * uu) / (1 - 6 * uu) - 1) <
      (1 + 4 * uu) * (1 - 6 * uu) / (1 - 4 * uu) := by
  have hq : 0 < 3600 * uu ^ 2 - 864 * uu + 43 := by nlinarith
  obtain ⟨v, hv⟩ : ∃ v, v = 1 - 4 * uu := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = 1 - 6 * uu := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = 1 + 100 * uu := ⟨_, rfl⟩
  have hv0 : 0 < v := by rw [hv]; linarith
  have hz0 : 0 < z := by rw [hz]; linarith
  have hk0 : 0 < k := by rw [hk]; linarith
  rw [← hv, ← hz, ← hk]
  rw [← sub_pos]
  have e : (1 + 4 * uu) * z / v - (1 + 1 / k * (v / z - 1)) =
      ((1 + 4 * uu) * z ^ 2 * k - v * z * k - v * (v - z)) / (v * z * k) := by
    field_simp; ring
  rw [e]
  apply div_pos _ (by positivity)
  rw [hv, hz, hk]
  nlinarith [mul_pos (mul_pos hu0 hu0) hq]

/-- the key estimate for `-3 < p < -2`: `M_p(1/2+ε, 1/2-ε) < 1/2 - 3ε²`, `ε² = (-2-p)/100` -/
lemma key (p ε : ℝ) (hp3 : -3 < p) (hp2 : p < -2) (hε0 : 0 < ε) (hε : ε ^ 2 = (-2 - p) / 100) :
    ((((1/2 + ε) ^ p + (1/2 - ε) ^ p) / 2) ^ (1 / p)) < (1 - 6 * ε ^ 2) / 2 := by
  set uu := ε ^ 2 with huu
  have hu0 : 0 < uu := by positivity
  have hu1 : uu ≤ 1 / 100 := by rw [hε]; linarith
  have hε1 : ε < 1 / 2 := by nlinarith
  set x := 1/2 + ε with hx
  set y := 1/2 - ε with hy
  have hx0 : 0 < x := by rw [hx]; linarith
  have hy0 : 0 < y := by rw [hy]; linarith
  set Sp := (x ^ p + y ^ p) / 2 with hSp
  have hSp0 : 0 < Sp := by
    rw [hSp]; have := Real.rpow_pos_of_pos hx0 p; have := Real.rpow_pos_of_pos hy0 p; positivity
  set S1 := (x⁻¹ + y⁻¹) / 2 with hS1
  have hxy : x * y = (1 - 4 * uu) / 4 := by rw [hx, hy, huu]; ring
  have h14 : 0 < 1 - 4 * uu := by linarith
  have hS1e : S1 = 2 / (1 - 4 * uu) := by
    rw [hS1, inv_eq_one_div, inv_eq_one_div, div_add_div _ _ hx0.ne' hy0.ne']
    rw [show 1 * y + x * 1 = 1 by rw [hx, hy]; ring, hxy]; field_simp; norm_num
  have hS10 : 0 < S1 := by rw [hS1e]; positivity
  set Sm2 := ((x ^ 2)⁻¹ + (y ^ 2)⁻¹) / 2 with hSm2
  have hSm2e : Sm2 = 4 * (1 + 4 * uu) / (1 - 4 * uu) ^ 2 := by
    rw [hSm2, inv_eq_one_div, inv_eq_one_div, div_add_div _ _ (by positivity) (by positivity)]
    have hx2y2 : x ^ 2 * y ^ 2 = ((1 - 4 * uu) / 4) ^ 2 := by rw [← hxy]; ring
    rw [show 1 * y ^ 2 + x ^ 2 * 1 = (1 + 4 * uu) / 2 by rw [hx, hy, huu]; ring, hx2y2]
    field_simp; ring
  set q := -p with hq
  set θ := 1 / (q - 1) with hθ
  have hq1 : 0 < q - 1 := by rw [hq]; linarith
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := by rw [hθ, div_le_one hq1]; rw [hq]; linarith
  have hexp : p * θ - (1 - θ) = -2 := by
    rw [hθ, show p = -q by rw [hq]; ring]; field_simp; ring
  -- Lyapunov: Sm2 ≤ Sp^θ S1^(1-θ)
  have tx := amgm_term hx0 hSp0 hS10 hθ0 hθ1 hexp
  have ty := amgm_term hy0 hSp0 hS10 hθ0 hθ1 hexp
  have hden : 0 < Sp ^ θ * S1 ^ (1 - θ) :=
    mul_pos (Real.rpow_pos_of_pos hSp0 _) (Real.rpow_pos_of_pos hS10 _)
  have hLy : Sm2 ≤ Sp ^ θ * S1 ^ (1 - θ) := by
    have hsumxy : (x ^ 2)⁻¹ / (Sp ^ θ * S1 ^ (1 - θ)) + (y ^ 2)⁻¹ / (Sp ^ θ * S1 ^ (1 - θ)) ≤ 2 := by
      have e1 : θ * (x ^ p / Sp) + (1 - θ) * (x⁻¹ / S1) + (θ * (y ^ p / Sp) + (1 - θ) * (y⁻¹ / S1)) = 2 := by
        have h1 : θ * (x ^ p / Sp) + θ * (y ^ p / Sp) = 2 * θ := by
          rw [← mul_add, ← add_div, hSp]; field_simp
        have h2 : (1 - θ) * (x⁻¹ / S1) + (1 - θ) * (y⁻¹ / S1) = 2 * (1 - θ) := by
          rw [← mul_add, ← add_div, hS1]; field_simp
        linarith
      linarith
    rw [← add_div, div_le_iff₀ hden] at hsumxy
    rw [hSm2]; linarith
  -- r and α
  set r := (1 - 6 * uu) / 2 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  set α := 1 / (S1 * r) with hα
  have hα0 : 0 < α := by positivity
  have hB := rpow_one_add_le_one_add_mul_self (s := α - 1) (by linarith) hθ0 hθ1
  rw [show 1 + (α - 1) = α by ring] at hB
  have hpoly : 1 + θ * (α - 1) < Sm2 * r / S1 := by
    have hθu : θ = 1 / (1 + 100 * uu) := by rw [hθ, hq, hε]; congr 1; ring
    have hαe : α = (1 - 4 * uu) / (1 - 6 * uu) := by
      rw [hα, hS1e, hr]; field_simp
    have hRe : Sm2 * r / S1 = (1 + 4 * uu) * (1 - 6 * uu) / (1 - 4 * uu) := by
      rw [hSm2e, hr, hS1e]; field_simp; ring
    rw [hθu, hαe, hRe]
    exact poly_neg uu hu0 hu1
  have hαθ : α ^ θ < Sm2 * r / S1 := lt_of_le_of_lt hB hpoly
  -- α^θ = S1^(-θ) r^(-θ)
  have hαθe : α ^ θ = (S1 ^ θ)⁻¹ * (r ^ θ)⁻¹ := by
    rw [hα, one_div, Real.inv_rpow (by positivity), Real.mul_rpow hS10.le hr0.le, mul_inv]
  rw [hαθe] at hαθ
  have hS1θ : 0 < S1 ^ θ := Real.rpow_pos_of_pos hS10 _
  have hrθ : 0 < r ^ θ := Real.rpow_pos_of_pos hr0 _
  have hS1sub : S1 ^ (1 - θ) = S1 / S1 ^ θ := by rw [Real.rpow_sub hS10, Real.rpow_one]
  -- combine: (r^θ)⁻¹ < Sp^θ * r
  have hc : (r ^ θ)⁻¹ < Sp ^ θ * r := by
    have h1 : (S1 ^ θ)⁻¹ * (r ^ θ)⁻¹ < Sp ^ θ * (S1 / S1 ^ θ) * r / S1 := by
      calc (S1 ^ θ)⁻¹ * (r ^ θ)⁻¹ < Sm2 * r / S1 := hαθ
        _ ≤ Sp ^ θ * (S1 / S1 ^ θ) * r / S1 := by
            rw [← hS1sub]; gcongr
    have e : Sp ^ θ * (S1 / S1 ^ θ) * r / S1 = (S1 ^ θ)⁻¹ * (Sp ^ θ * r) := by
      field_simp
    rw [e] at h1
    exact lt_of_mul_lt_mul_left h1 (inv_nonneg.2 hS1θ.le)
  -- raise to 1/θ = q - 1: r^p < Sp
  have hc2 : r ^ (-(θ + 1)) < Sp ^ θ := by
    rw [Real.rpow_neg hr0.le, Real.rpow_add hr0, Real.rpow_one]
    have : (r ^ θ * r)⁻¹ = (r ^ θ)⁻¹ / r := by rw [mul_inv, div_eq_mul_inv]
    rw [this, div_lt_iff₀ hr0]; exact hc
  have hc3 := Real.rpow_lt_rpow (Real.rpow_nonneg hr0.le _) hc2 (by positivity : (0:ℝ) < q - 1)
  rw [← Real.rpow_mul hr0.le, ← Real.rpow_mul hSp0.le] at hc3
  have e1 : -(θ + 1) * (q - 1) = p := by
    rw [hθ, show p = -q by rw [hq]; ring]; field_simp; ring
  have e2 : θ * (q - 1) = 1 := by rw [hθ]; field_simp
  rw [e1, e2, Real.rpow_one] at hc3
  -- t ↦ t^(1/p) is decreasing (1/p < 0)
  have hp0 : 1 / p < 0 := by rw [one_div]; exact inv_lt_zero.2 (by linarith)
  have h4 := Real.rpow_lt_rpow_of_neg (Real.rpow_pos_of_pos hr0 p) hc3 hp0
  rw [← Real.rpow_mul hr0.le, mul_one_div_cancel (by linarith : p ≠ 0), Real.rpow_one] at h4
  exact h4

end PMNeg
namespace PMFour

lemma diag (p : ℝ) (hp : p ≠ 0) {y : ℝ} (hy : 0 ≤ y) : ((y ^ p + y ^ p) / 2) ^ (1 / p) = y := by
  have : (y ^ p + y ^ p) / 2 = y ^ p := by ring
  rw [this, ← Real.rpow_mul hy, mul_one_div_cancel hp, Real.rpow_one]

/-- one term of the weighted AM–GM step of Lyapunov's inequality -/
lemma amgm_term {z S2 Sp θ w p : ℝ} (hz : 0 < z) (hS2 : 0 < S2) (hSp : 0 < Sp) (hθ : 0 ≤ θ)
    (hw : 0 ≤ w) (hsum : θ + w = 1) (hexp : 2 * θ + p * w = 4) :
    z ^ 4 / (S2 ^ θ * Sp ^ w) ≤ θ * (z ^ 2 / S2) + w * (z ^ p / Sp) := by
  have h := Real.geom_mean_le_arith_mean2_weighted (p₁ := z ^ 2 / S2) (p₂ := z ^ p / Sp) hθ hw
    (div_nonneg (by positivity) hS2.le)
    (div_nonneg (Real.rpow_nonneg hz.le p) hSp.le) hsum
  have e : (z ^ 2 / S2) ^ θ * (z ^ p / Sp) ^ w = z ^ 4 / (S2 ^ θ * Sp ^ w) := by
    rw [Real.div_rpow (by positivity) hS2.le, Real.div_rpow (Real.rpow_nonneg hz.le p) hSp.le]
    have e1 : (z ^ 2) ^ θ = z ^ (2 * θ) := by
      rw [← Real.rpow_natCast z 2, ← Real.rpow_mul hz.le]; norm_num
    have e2 : (z ^ p) ^ w = z ^ (p * w) := by rw [← Real.rpow_mul hz.le]
    have e3 : z ^ (2 * θ) * z ^ (p * w) = z ^ 4 := by
      rw [← Real.rpow_add hz, hexp]; norm_num
    rw [e1, e2, div_mul_div_comm, e3]
  rw [e] at h; exact h

lemma poly_step2 (uu : ℝ) (hu0 : 0 < uu) (hu1 : uu ≤ 1 / 100) :
    (1 / 4 + uu) * ((1 + 8 * uu - 16 * uu ^ 2) / (4 * (1 - 4 * uu))) +
      2 / (2 + 100 * uu) * ((1 + 8 * uu - 16 * uu ^ 2) / (4 * (1 - 4 * uu))) *
        ((1 + 8 * uu - 16 * uu ^ 2) / (4 * (1 - 4 * uu)) - (1 / 4 + uu)) <
      1 / 16 + 3 / 2 * uu + uu ^ 2 := by
  have hq : 0 < 1200 * uu ^ 2 - 368 * uu + 13 := by nlinarith
  obtain ⟨v, hv⟩ : ∃ v, v = 1 - 4 * uu := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = 2 + 100 * uu := ⟨_, rfl⟩
  have hv0 : 0 < v := by rw [hv]; linarith
  have hz0 : 0 < z := by rw [hz]; linarith
  rw [← hv, ← hz]
  have e1 : (1 + 8 * uu - 16 * uu ^ 2) / (4 * v) - (1 / 4 + uu) = 2 * uu / v := by
    rw [div_sub' (by positivity), div_eq_div_iff (by positivity) hv0.ne']
    rw [hv]; ring
  rw [e1]
  have e2 : (1 / 4 + uu) * ((1 + 8 * uu - 16 * uu ^ 2) / (4 * v)) +
      2 / z * ((1 + 8 * uu - 16 * uu ^ 2) / (4 * v)) * (2 * uu / v) =
      ((1 + 4 * uu) * (1 + 8 * uu - 16 * uu ^ 2) * v * z + 16 * uu * (1 + 8 * uu - 16 * uu ^ 2)) /
        (16 * v ^ 2 * z) := by
    field_simp; ring
  rw [e2, div_lt_iff₀ (by positivity), hv, hz]
  nlinarith [mul_pos (mul_pos hu0 hu0) hq, mul_pos hu0 hu0, hu0]

/-- the key estimate: `M_p(1/2+ε, 1/2-ε)² > 1/4 + ε² + 2ε²/(1-4ε²)` for `ε² = (p-4)/100`, `4 < p < 5` -/
lemma key (p ε : ℝ) (hp4 : 4 < p) (hp5 : p < 5) (hε0 : 0 < ε) (hε : ε ^ 2 = (p - 4) / 100) :
    (1 + 8 * ε ^ 2 - 16 * (ε ^ 2) ^ 2) / (4 * (1 - 4 * ε ^ 2)) <
      ((((1/2 + ε) ^ p + (1/2 - ε) ^ p) / 2) ^ (1 / p)) ^ 2 := by
  set uu := ε ^ 2 with huu
  have hu0 : 0 < uu := by positivity
  have hu1 : uu ≤ 1 / 100 := by rw [hε]; linarith
  have hε1 : ε < 1 / 2 := by nlinarith
  set x := 1/2 + ε with hx
  set y := 1/2 - ε with hy
  have hx0 : 0 < x := by rw [hx]; linarith
  have hy0 : 0 < y := by rw [hy]; linarith
  set Sp := (x ^ p + y ^ p) / 2 with hSp
  have hSp0 : 0 < Sp := by
    rw [hSp]; have := Real.rpow_pos_of_pos hx0 p; have := Real.rpow_pos_of_pos hy0 p; positivity
  set S2 := (x ^ 2 + y ^ 2) / 2 with hS2
  have hS2e : S2 = 1 / 4 + uu := by rw [hS2, hx, hy, huu]; ring
  have hS20 : 0 < S2 := by rw [hS2e]; positivity
  set S4 := (x ^ 4 + y ^ 4) / 2 with hS4
  have hS4e : S4 = 1 / 16 + 3 / 2 * uu + uu ^ 2 := by rw [hS4, hx, hy, huu]; ring
  have hp2 : 0 < p - 2 := by linarith
  set w := 2 / (p - 2) with hw
  set θ := (p - 4) / (p - 2) with hθ
  have hw0 : 0 ≤ w := by positivity
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hp2.le
  have hsum : θ + w = 1 := by rw [hθ, hw]; field_simp; ring
  have hexp : 2 * θ + p * w = 4 := by rw [hθ, hw]; field_simp; ring
  -- Lyapunov: S4 ≤ S2^θ Sp^w
  have tx := amgm_term hx0 hS20 hSp0 hθ0 hw0 hsum hexp
  have ty := amgm_term hy0 hS20 hSp0 hθ0 hw0 hsum hexp
  have hden : 0 < S2 ^ θ * Sp ^ w := mul_pos (Real.rpow_pos_of_pos hS20 _) (Real.rpow_pos_of_pos hSp0 _)
  have hLy : S4 ≤ S2 ^ θ * Sp ^ w := by
    have hsumxy : x ^ 4 / (S2 ^ θ * Sp ^ w) + y ^ 4 / (S2 ^ θ * Sp ^ w) ≤ 2 := by
      have e1 : θ * (x ^ 2 / S2) + w * (x ^ p / Sp) + (θ * (y ^ 2 / S2) + w * (y ^ p / Sp)) = 2 := by
        have : θ * (x ^ 2 / S2) + θ * (y ^ 2 / S2) = 2 * θ := by
          rw [← mul_add, ← add_div, hS2]; field_simp
        have h2 : w * (x ^ p / Sp) + w * (y ^ p / Sp) = 2 * w := by
          rw [← mul_add, ← add_div, hSp]; field_simp
        linarith
      linarith
    rw [← add_div, div_le_iff₀ hden] at hsumxy
    rw [hS4]; linarith
  -- target T (closed form)
  set T := (1 + 8 * uu - 16 * uu ^ 2) / (4 * (1 - 4 * uu)) with hT
  have h14 : 0 < 1 - 4 * uu := by linarith
  have hT0 : 0 < T := by rw [hT]; apply div_pos (by nlinarith) (by positivity)
  -- Bernoulli: (T/S2)^w ≤ 1 + w (T/S2 - 1)
  have hB := rpow_one_add_le_one_add_mul_self (s := T / S2 - 1) (by
      have : 0 < T / S2 := div_pos hT0 hS20
      linarith) hw0 (by rw [hw, div_le_one hp2]; linarith)
  rw [show 1 + (T / S2 - 1) = T / S2 by ring] at hB
  have hpoly : S2 * T + w * T * (T - S2) < S4 := by
    have hwu : w = 2 / (2 + 100 * uu) := by rw [hw, hε]; congr 1; ring
    rw [hwu, hS4e, hS2e, hT]
    exact poly_step2 uu hu0 hu1
  have hBT : (T / S2) ^ w * (S2 * T) < S4 := by
    have e : (1 + w * (T / S2 - 1)) * (S2 * T) = S2 * T + w * T * (T - S2) := by
      field_simp; try ring
    calc (T / S2) ^ w * (S2 * T) ≤ (1 + w * (T / S2 - 1)) * (S2 * T) :=
          mul_le_mul_of_nonneg_right hB (by positivity)
      _ = _ := e
      _ < S4 := hpoly
  rw [Real.div_rpow hT0.le hS20.le] at hBT
  have hS2w : 0 < S2 ^ w := Real.rpow_pos_of_pos hS20 _
  have hTw : 0 < T ^ w := Real.rpow_pos_of_pos hT0 _
  have hθe : S2 ^ θ = S2 / S2 ^ w := by
    rw [show θ = 1 - w by linarith, Real.rpow_sub hS20, Real.rpow_one]
  rw [hθe] at hLy
  have h1 : T ^ (1 + w) < Sp ^ w := by
    rw [Real.rpow_add hT0, Real.rpow_one]
    have a1 : T ^ w * (S2 * T) < S4 * S2 ^ w := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hS2w] at hBT; linarith
    have a2 : S4 * S2 ^ w ≤ S2 * Sp ^ w := by
      have := mul_le_mul_of_nonneg_right hLy hS2w.le
      have e : S2 / S2 ^ w * Sp ^ w * S2 ^ w = S2 * Sp ^ w := by field_simp
      linarith
    have a3 : S2 * (T * T ^ w) < S2 * Sp ^ w := by linarith
    exact lt_of_mul_lt_mul_left a3 hS20.le
  have h2 := Real.rpow_lt_rpow (Real.rpow_nonneg hT0.le _) h1 (by positivity : (0:ℝ) < (p - 2) / p)
  rw [← Real.rpow_mul hT0.le, ← Real.rpow_mul hSp0.le] at h2
  have hp0 : p ≠ 0 := by linarith
  have e1 : (1 + w) * ((p - 2) / p) = 1 := by rw [hw]; field_simp; ring
  have e2 : w * ((p - 2) / p) = 2 / p := by rw [hw]; field_simp
  rw [e1, e2, Real.rpow_one] at h2
  have e3 : (Sp ^ (1 / p)) ^ 2 = Sp ^ (2 / p) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hSp0.le]; congr 1; push_cast; ring
  rw [e3]; exact h2

end PMFour
lemma gt_of_agree01 (p : ℝ) (hp : p < -2) (f : ℝ → ℝ → ℝ)
    (hf : ∀ x y : ℝ, 0 < x → 0 < y → f x y = ((x ^ p + y ^ p) / 2) ^ (1 / p)) :
    ((1 / 4 : ℝ) : EReal) < Reg.{u} f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) := by
  have hp0 : p ≠ 0 := by linarith
  rcases le_or_gt p (-3) with h3 | h3
  · have h := (parity01.{u} f (4/9) (2/9) (1/9) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).2.1
    have e1 : (2/9 : ℝ) / (4/9 + 2/9) = 1/3 := by norm_num
    have e2 : (2/9 : ℝ) / (1/9 + 2/9) = 2/3 := by norm_num
    rw [e1, e2, hf (1/3) (1/3) (by norm_num) (by norm_num), hf (1/3) (2/3) (by norm_num) (by norm_num),
      hf (2/3) (1/3) (by norm_num) (by norm_num), hf (2/3) (2/3) (by norm_num) (by norm_num),
      PMSharp.diag p hp0 (by norm_num : (0:ℝ) ≤ 1/3),
      PMSharp.diag p hp0 (by norm_num : (0:ℝ) ≤ 2/3)] at h
    have hU := PMSharp.upper 3 (by norm_num) p (by exact_mod_cast h3) (x := 1/3) (y := 2/3)
      (r := 41/100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hU' := PMSharp.upper 3 (by norm_num) p (by exact_mod_cast h3) (x := 2/3) (y := 1/3)
      (r := 41/100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine lt_of_lt_of_le ?_ h
    rw [EReal.coe_lt_coe_iff]
    have s1 : (59/100 : ℝ) ^ 2 ≤ (1 - (((1/3 : ℝ) ^ p + (2/3) ^ p) / 2) ^ (1 / p)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 2
    have s2 : (59/100 : ℝ) ^ 2 ≤ (1 - (((2/3 : ℝ) ^ p + (1/3) ^ p) / 2) ^ (1 / p)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 2
    nlinarith [s1, s2]
  · set ε := Real.sqrt ((-2 - p) / 100) with hεdef
    have hε0 : 0 < ε := Real.sqrt_pos.2 (by linarith)
    have hε : ε ^ 2 = (-2 - p) / 100 := Real.sq_sqrt (by linarith)
    have hu1 : ε ^ 2 ≤ 1 / 100 := by rw [hε]; linarith
    have hε1 : ε < 1 / 2 := by nlinarith
    have hb : 0 < 1 / 4 - ε ^ 2 := by linarith
    have h := (parity01.{u} f
      ((1/2 + ε) ^ 2) (1 / 4 - ε ^ 2) ((1/2 - ε) ^ 2) (by positivity) hb.le (by positivity)
      (by ring)).2.1
    have e1 : (1 / 4 - ε ^ 2) / ((1/2 + ε) ^ 2 + (1 / 4 - ε ^ 2)) = 1/2 - ε := by
      rw [div_eq_iff (by nlinarith)]; ring
    have e2 : (1 / 4 - ε ^ 2) / ((1/2 - ε) ^ 2 + (1 / 4 - ε ^ 2)) = 1/2 + ε := by
      rw [div_eq_iff (by nlinarith)]; ring
    have hxp : 0 < 1/2 + ε := by linarith
    have hyp : 0 < 1/2 - ε := by linarith
    rw [e1, e2, hf _ _ hyp hyp, hf _ _ hyp hxp, hf _ _ hxp hyp, hf _ _ hxp hxp, PMNeg.diag p hp0 (by linarith : (0:ℝ) ≤ 1/2 + ε),
      PMNeg.diag p hp0 (by linarith : (0:ℝ) ≤ 1/2 - ε)] at h
    refine lt_of_lt_of_le ?_ h
    rw [EReal.coe_lt_coe_iff]
    have hM := PMNeg.key p ε h3 hp hε0 hε
    set M := (((1/2 + ε) ^ p + (1/2 - ε) ^ p) / 2) ^ (1 / p) with hM_def
    have hswap : (((1/2 - ε) ^ p + (1/2 + ε) ^ p) / 2) ^ (1 / p) = M := by rw [hM_def, add_comm]
    rw [hswap]
    have h1M : (1 / 2 + 3 * ε ^ 2) ^ 2 < (1 - M) ^ 2 := by
      have : 1 / 2 + 3 * ε ^ 2 < 1 - M := by linarith
      exact pow_lt_pow_left₀ this (by positivity) (by norm_num)
    set T := 1 / 4 + ε ^ 2 + 2 * ε ^ 2 / (1 - 4 * ε ^ 2) with hT
    have h14 : 0 < 1 - 4 * ε ^ 2 := by linarith
    have h14' : (1 - 4 * ε ^ 2) ≠ 0 := h14.ne'
    have hTle : T ≤ (1 / 2 + 3 * ε ^ 2) ^ 2 := by
      rw [hT, ← sub_nonneg]
      obtain ⟨w, hw⟩ : ∃ w, w = ε ^ 2 := ⟨_, rfl⟩
      rw [← hw] at h14 ⊢
      obtain ⟨v, hv⟩ : ∃ v, v = 1 - 4 * w := ⟨_, rfl⟩
      rw [← hv] at h14 ⊢
      have e : (1 / 2 + 3 * w) ^ 2 - (1 / 4 + w + 2 * w / v) = w ^ 2 * (1 - 36 * w) / v := by
        field_simp; rw [hv]; ring
      rw [e]; apply div_nonneg _ h14.le
      exact mul_nonneg (by positivity) (by rw [hw]; linarith)
    have hid : 2 * (1 / 4 - ε ^ 2) * (1 / 4 - ε ^ 2 + T) = 1 / 4 := by
      rw [hT]; field_simp; ring
    nlinarith [mul_pos hb (sub_pos.2 (lt_of_le_of_lt hTle h1M))]


lemma ge5 (p : ℝ) (hp : 5 ≤ p) :
    ((1 / 4 : ℝ) : EReal) < Reg.{u} (fun x₁ x₂ => ((x₁ ^ p + x₂ ^ p) / 2) ^ (1 / p))
      (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) := by
  have hp0 : p ≠ 0 := by intro h; rw [h] at hp; norm_num at hp
  have h := (parity01.{u} (fun x₁ x₂ => ((x₁ ^ p + x₂ ^ p) / 2) ^ (1 / p))
    (21/55) (14/55) (6/55) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2.2
  have e1 : (21/55 : ℝ) / (14/55 + 21/55) = 3/5 := by norm_num
  have e2 : (6/55 : ℝ) / (14/55 + 6/55) = 3/10 := by norm_num
  rw [e1, e2, PMSharp.diag p hp0 (by norm_num : (0:ℝ) ≤ 3/5),
    PMSharp.diag p hp0 (by norm_num : (0:ℝ) ≤ 3/10)] at h
  have hL := PMSharp.lower 5 (by norm_num) p (by exact_mod_cast hp) (x := 3/5) (y := 3/10)
    (r := 13/25) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hL' := PMSharp.lower 5 (by norm_num) p (by exact_mod_cast hp) (x := 3/10) (y := 3/5)
    (r := 13/25) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine lt_of_lt_of_le ?_ h
  rw [EReal.coe_lt_coe_iff]
  have s1 : (13/25 : ℝ) ^ 2 ≤ ((((3/5 : ℝ) ^ p + (3/10) ^ p) / 2) ^ (1 / p)) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hL 2
  have s2 : (13/25 : ℝ) ^ 2 ≤ ((((3/10 : ℝ) ^ p + (3/5) ^ p) / 2) ^ (1 / p)) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hL' 2
  nlinarith [s1, s2]
lemma gt4_01 (p : ℝ) (hp : 4 < p) :
    ((1 / 4 : ℝ) : EReal) < Reg.{u} (fun x₁ x₂ => ((x₁ ^ p + x₂ ^ p) / 2) ^ (1 / p))
      (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) := by
  rcases le_or_gt 5 p with h5 | h5
  · exact ge5.{u} p h5
  have hp0 : p ≠ 0 := by linarith
  set ε := Real.sqrt ((p - 4) / 100) with hεdef
  have hε0 : 0 < ε := Real.sqrt_pos.2 (by linarith)
  have hε : ε ^ 2 = (p - 4) / 100 := Real.sq_sqrt (by linarith)
  have hu1 : ε ^ 2 ≤ 1 / 100 := by rw [hε]; linarith
  have hε1 : ε < 1 / 2 := by nlinarith
  have hb : 0 < 1 / 4 - ε ^ 2 := by linarith
  have h := (parity01.{u} (fun x₁ x₂ => ((x₁ ^ p + x₂ ^ p) / 2) ^ (1 / p))
    ((1/2 + ε) ^ 2) (1 / 4 - ε ^ 2) ((1/2 - ε) ^ 2) (by positivity) hb.le (by positivity)
    (by ring)).2.2.2
  have e1 : (1/2 + ε) ^ 2 / (1 / 4 - ε ^ 2 + (1/2 + ε) ^ 2) = 1/2 + ε := by
    rw [div_eq_iff (by nlinarith)]; ring
  have e2 : (1/2 - ε) ^ 2 / (1 / 4 - ε ^ 2 + (1/2 - ε) ^ 2) = 1/2 - ε := by
    rw [div_eq_iff (by nlinarith)]; ring
  rw [e1, e2, PMFour.diag p hp0 (by linarith : (0:ℝ) ≤ 1/2 + ε),
    PMFour.diag p hp0 (by linarith : (0:ℝ) ≤ 1/2 - ε)] at h
  refine lt_of_lt_of_le ?_ h
  rw [EReal.coe_lt_coe_iff]
  have hM := PMFour.key p ε hp h5 hε0 hε
  set M := (((1/2 + ε) ^ p + (1/2 - ε) ^ p) / 2) ^ (1 / p) with hM_def
  have hswap : (((1/2 - ε) ^ p + (1/2 + ε) ^ p) / 2) ^ (1 / p) = M := by rw [hM_def, add_comm]
  rw [hswap]
  set T := (1 + 8 * ε ^ 2 - 16 * (ε ^ 2) ^ 2) / (4 * (1 - 4 * ε ^ 2)) with hT
  have h14 : (1 - 4 * ε ^ 2) ≠ 0 := by nlinarith
  have hid : 2 * (1 / 4 - ε ^ 2) * (1 / 4 - ε ^ 2 + T) = 1 / 4 := by
    rw [hT]; field_simp; ring
  nlinarith [mul_pos hb (sub_pos.2 hM)]


lemma reg01_le_gen (f : ℝ → ℝ → ℝ) :
    Reg.{u} f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) ≤ RegGen.{u} f := by
  unfold RegGen Reg
  exact iSup_mono fun I => iSup_le fun _ => le_iSup (fun _ : True => ((regret f I : ℝ) : EReal)) trivial

/-- **Power means on known `{0,1}` states: exact minimax window `[-2, 4]`.** -/
theorem Reg01_power_mean_iff_aux (p : ℝ) :
    Reg.{u} (fun x₁ x₂ =>
        if p = 0 then Real.sqrt (x₁ * x₂)
        else if 0 < p then ((x₁ ^ p + x₂ ^ p) / 2) ^ (1 / p)
        else if 0 < x₁ ∧ 0 < x₂ then ((x₁ ^ p + x₂ ^ p) / 2) ^ (1 / p) else 0)
      (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1)
      = ((1 / 4 : ℝ) : EReal) ↔ -2 ≤ p ∧ p ≤ 4 := by
  set f : ℝ → ℝ → ℝ := fun x₁ x₂ =>
        if p = 0 then Real.sqrt (x₁ * x₂)
        else if 0 < p then ((x₁ ^ p + x₂ ^ p) / 2) ^ (1 / p)
        else if 0 < x₁ ∧ 0 < x₂ then ((x₁ ^ p + x₂ ^ p) / 2) ^ (1 / p) else 0 with hf
  have hlow : ((1 / 4 : ℝ) : EReal) ≤ Reg.{u} f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) := by
    refine le_trans ?_ (RegGen_ge_diag.{u} f (1 / 2) ⟨by norm_num, by norm_num⟩).1
    rw [EReal.coe_le_coe_iff]
    nlinarith [sq_nonneg (f (1 / 2) (1 / 2) - 1 / 2)]
  constructor
  · intro h
    by_contra hc
    rcases not_and_or.1 hc with h2 | h4
    · have hp : p < -2 := lt_of_not_ge h2
      have hne : p ≠ 0 := by linarith
      have hnp : ¬ 0 < p := by linarith
      have := gt_of_agree01.{u} p hp f (fun x y hx hy => by
        simp only [hf, hne, hnp, hx, hy, and_self, if_true, if_false])
      rw [h] at this
      exact lt_irrefl _ this
    · have hp : 4 < p := lt_of_not_ge h4
      have hne : p ≠ 0 := by linarith
      have hpos : 0 < p := by linarith
      have hfe : f = fun x₁ x₂ => ((x₁ ^ p + x₂ ^ p) / 2) ^ (1 / p) := by
        funext x₁ x₂; simp only [hf, hne, hpos, if_true, if_false]
      have := gt4_01.{u} p hp
      rw [← hfe, h] at this
      exact lt_irrefl _ this
  · intro h
    refine le_antisymm ?_ hlow
    exact (reg01_le_gen.{u} f).trans ((RegGen_power_mean_iff.{u} p).2 h).le

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (p : ℝ) :
    Reg.{u} (fun x₁ x₂ =>
        if p = 0 then Real.sqrt (x₁ * x₂)
        else if 0 < p then ((x₁ ^ p + x₂ ^ p) / 2) ^ (1 / p)
        else if 0 < x₁ ∧ 0 < x₂ then ((x₁ ^ p + x₂ ^ p) / 2) ^ (1 / p) else 0)
      (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1)
      = ((1 / 4 : ℝ) : EReal) ↔ -2 ≤ p ∧ p ≤ 4 :=
  Reg01_power_mean_iff_aux.{u} p
