-- Prove2me | solution 1 for Gadjev2026Hardy.lem_telescope
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T17:45:01.508583+00:00
-- url     : https://prove2.me/submissions/5b3679ee-79ab-48a7-9289-3764f935c44a

import Mathlib
import Definitions.hex_32.hex_49.Def_Gadjev2026Hardy_Defs
set_option autoImplicit false

open Finset Real Filter

namespace Gadjev2026Hardy



/-- Lemma 2.1 (restated as Lemma 2.5): `(1 + x)^α ≤ 1 + α x` for `x ≥ -1`, `0 ≤ α ≤ 1`. -/
theorem lem_bernoulli {x α : ℝ} (hx : -1 ≤ x) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (1 + x) ^ α ≤ 1 + α * x :=
  rpow_one_add_le_one_add_mul_self hx hα0 hα1

/-- `e^{-t} ≤ 1 - t + t²/2` for `t ≥ 0`. -/
theorem exp_neg_le_quad {t : ℝ} (ht : 0 ≤ t) : Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
  set g : ℝ → ℝ := fun s => 1 - s + s ^ 2 / 2 - Real.exp (-s) with hg
  have hd : ∀ s, HasDerivAt g (-1 + s + Real.exp (-s)) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-s) * (-1)) s :=
      (hasDerivAt_neg s).exp
    have h2 : HasDerivAt (fun s : ℝ => 1 - s + s ^ 2 / 2) (-1 + s) s := by
      have h := ((hasDerivAt_id' s).const_sub 1).add ((hasDerivAt_pow 2 s).div_const 2)
      exact h.congr_deriv (by norm_num)
    exact (h2.sub h1).congr_deriv (by ring)
  have hmono : Monotone g := by
    apply monotone_of_deriv_nonneg (fun s => (hd s).differentiableAt)
    intro s
    rw [(hd s).deriv]
    have := Real.add_one_le_exp (-s)
    linarith
  have h0 : g 0 = 0 := by simp [hg]
  have := hmono ht
  rw [h0] at this
  simp only [hg] at this
  linarith

/-- Lemma 2.4: `(1 - x)^α ≤ 1 - α x + (α x)²/2` for `0 ≤ x ≤ 1`, `α ≥ 0`. -/
theorem lem_exp_minus {x α : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hα : 0 ≤ α) :
    (1 - x) ^ α ≤ 1 - α * x + (α * x) ^ 2 / 2 := by
  have h1 : (1 - x) ^ α ≤ (Real.exp (-x)) ^ α :=
    Real.rpow_le_rpow (by linarith) (Real.one_sub_le_exp_neg x) hα
  rw [← Real.exp_mul] at h1
  have h2 := exp_neg_le_quad (mul_nonneg hα hx0)
  rw [show -x * α = -(α * x) by ring] at h1
  linarith

/-- Lemma 2.6: `(1 + x)^α ≤ 1 + α x + (α x)²` for `x ≥ 0`, `α ≥ 0`, `α x < 1`. -/
theorem lem_exp_plus {x α : ℝ} (hx : 0 ≤ x) (hα : 0 ≤ α) (h : α * x < 1) :
    (1 + x) ^ α ≤ 1 + α * x + (α * x) ^ 2 := by
  have h1 : (1 + x) ^ α ≤ (Real.exp x) ^ α :=
    Real.rpow_le_rpow (by linarith) (by linarith [Real.add_one_le_exp x]) hα
  rw [← Real.exp_mul] at h1
  have hax : 0 ≤ α * x := mul_nonneg hα hx
  have h2 := Real.abs_exp_sub_one_sub_id_le (x := α * x) (by rw [abs_of_nonneg hax]; linarith)
  rw [show x * α = α * x by ring] at h1
  have := (abs_le.mp h2).2
  linarith

/-- Bernoulli's inequality used in Lemma 2.7: `(1 - x)^α ≤ 1 - α x/(1 + (α - 1) x)` for
`α ≥ 1`, `0 ≤ x < 1`. -/
theorem bernoulli_ge_one {x α : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (hα : 1 ≤ α) :
    (1 - x) ^ α ≤ 1 - α * x / (1 + (α - 1) * x) := by
  set β := α - 1 with hβ
  have hβ0 : 0 ≤ β := by linarith
  have hpos : 0 < 1 - x := by linarith
  have hden : 0 < 1 + β * x := by nlinarith
  have hsplit : (1 - x) ^ α = (1 - x) * (1 - x) ^ β := by
    rw [show α = 1 + β by ring, Real.rpow_add hpos, Real.rpow_one]
  have h1 : (1 - x) ^ β ≤ Real.exp (-(β * x)) := by
    have := Real.rpow_le_rpow hpos.le (Real.one_sub_le_exp_neg x) hβ0
    rwa [← Real.exp_mul, show -x * β = -(β * x) by ring] at this
  have h2 : Real.exp (-(β * x)) * (1 + β * x) ≤ 1 := by
    have := Real.add_one_le_exp (β * x)
    have he : Real.exp (-(β * x)) * Real.exp (β * x) = 1 := by
      rw [← Real.exp_add]; simp
    have hpos' : 0 < Real.exp (-(β * x)) := Real.exp_pos _
    nlinarith
  have h3 : (1 - x) ^ β * (1 + β * x) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right h1 hden.le) h2
  rw [hsplit, show 1 - α * x / (1 + β * x) = (1 - x) / (1 + β * x) by
    field_simp; ring, le_div_iff₀ hden]
  nlinarith [Real.rpow_nonneg hpos.le β]




/-- Facts about `q = p/(p-1)` for `p > 2`: `1 < q < 2`, `p/q = p - 1`, `1/q = 1 - 1/p`. -/
theorem conjExp_facts {p : ℝ} (hp : 2 < p) :
    1 < conjExp p ∧ conjExp p < 2 ∧ p / conjExp p = p - 1 ∧ 1 / conjExp p = 1 - 1 / p := by
  have hp1 : 0 < p - 1 := by linarith
  have hp0 : 0 < p := by linarith
  unfold conjExp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hp1]; linarith
  · rw [div_lt_iff₀ hp1]; linarith
  · field_simp
  · field_simp

/-- Young's inequality in the form `k^{1/q} ≤ k/q + 1/p` for `k ≥ 1`. -/
theorem rpow_inv_q_le {p k : ℝ} (hp : 2 < p) (hk : 1 ≤ k) :
    k ^ (1 / conjExp p) ≤ k / conjExp p + 1 / p := by
  obtain ⟨hq1, hq2, -, hqi⟩ := conjExp_facts hp
  have h := lem_bernoulli' (x := k - 1) (α := 1 / conjExp p) (by linarith)
    (by positivity) (by rw [div_le_one (by linarith)]; linarith)
  rw [show 1 + (k - 1) = k by ring] at h
  have : 1 / conjExp p * (k - 1) = k / conjExp p - 1 / conjExp p := by ring
  rw [this] at h
  linarith
where
  lem_bernoulli' {x α : ℝ} (hx : -1 ≤ x) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
      (1 + x) ^ α ≤ 1 + α * x :=
    rpow_one_add_le_one_add_mul_self hx hα0 hα1

/-- One term of Lemma 2.7: for `k ≥ 1`,
`k^{-1-1/q}(1 - 1/(p k^{1/q}))^{p/q} ≤ q (k^{-1/q} - (k+1)^{-1/q})`. -/
theorem telescope_term {p : ℝ} (hp : 2 < p) {k : ℕ} (hk : 1 ≤ k) :
    1 / (k : ℝ) ^ (1 + 1 / conjExp p) * (1 - 1 / (p * (k : ℝ) ^ (1 / conjExp p))) ^ (p / conjExp p) ≤
      conjExp p * (1 / (k : ℝ) ^ (1 / conjExp p) - 1 / ((k : ℝ) + 1) ^ (1 / conjExp p)) := by
  obtain ⟨hq1, hq2, hpq, hqi⟩ := conjExp_facts hp
  set q := conjExp p with hqdef
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hp0 : 0 < p := by linarith
  set K := (k : ℝ) ^ (1 / q) with hK
  have hK1 : 1 ≤ K := Real.one_le_rpow hkR (by positivity)
  have hK0 : 0 < K := by linarith
  -- (a) X ≤ k/(k+1)
  set x := 1 / (p * K) with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 := by
    rw [hx, div_lt_one (by positivity)]; nlinarith
  have hX := bernoulli_ge_one hx0 hx1 (α := p / q) (by rw [hpq]; linarith)
  have hY := rpow_inv_q_le hp hkR
  rw [← hK] at hY
  have hXa : (1 - x) ^ (p / q) ≤ (k : ℝ) / (k + 1) := by
    refine hX.trans ?_
    rw [hpq]
    have hden : 0 < 1 + (p - 2) * x := by nlinarith
    rw [show p - 1 - 1 = p - 2 by ring]
    rw [show 1 - (p - 1) * x / (1 + (p - 2) * x) = (1 - x) / (1 + (p - 2) * x) by
      rw [eq_div_iff hden.ne', sub_mul, div_mul_cancel₀ _ hden.ne']; ring]
    rw [div_le_div_iff₀ (by nlinarith) (by linarith)]
    -- (1 - x)(k+1) ≤ k (1 + (p-2) x)  ⇔  1 ≤ x (k (p-1) + 1)
    have hxK : x * (p * K) = 1 := by rw [hx]; field_simp
    have hq' : (k : ℝ) / q = k * (1 - 1 / p) := by rw [div_eq_mul_one_div, hqi]
    rw [hq'] at hY
    have : 1 ≤ x * ((k : ℝ) * (p - 1) + 1) := by
      have hpK : p * K ≤ (k : ℝ) * (p - 1) + 1 := by
        have := mul_le_mul_of_nonneg_left hY hp0.le
        have e : p * ((k : ℝ) * (1 - 1 / p) + 1 / p) = (k : ℝ) * (p - 1) + 1 := by
          field_simp
        linarith
      calc (1 : ℝ) = x * (p * K) := hxK.symm
        _ ≤ x * ((k : ℝ) * (p - 1) + 1) := mul_le_mul_of_nonneg_left hpK hx0
    nlinarith
  -- (b) (k/(k+1))^{1/q} ≤ 1 - 1/(q(k+1))
  have hb := rpow_inv_q_le.lem_bernoulli' (x := -1 / ((k : ℝ) + 1)) (α := 1 / q)
    (by rw [neg_div, neg_le_neg_iff, div_le_one (by linarith)]; linarith) (by positivity)
    (by rw [div_le_one (by linarith)]; linarith)
  have hfrac : 1 + -1 / ((k : ℝ) + 1) = (k : ℝ) / (k + 1) := by field_simp; ring
  rw [hfrac] at hb
  -- (c) combine
  have hsplit : (k : ℝ) ^ (1 + 1 / q) = k * K := by
    rw [Real.rpow_add hk0, Real.rpow_one]
  have hk1K : ((k : ℝ) + 1) ^ (1 / q) = K / ((k : ℝ) / (k + 1)) ^ (1 / q) := by
    rw [Real.div_rpow hk0.le (by linarith), hK]
    have : 0 < ((k : ℝ) + 1) ^ (1 / q) := by positivity
    field_simp
  have hr0 : 0 < ((k : ℝ) / (k + 1)) ^ (1 / q) := by positivity
  rw [hsplit, hk1K]
  rw [show (1 : ℝ) / (K / ((k : ℝ) / (k + 1)) ^ (1 / q)) = ((k : ℝ) / (k + 1)) ^ (1 / q) / K by
    field_simp]
  have hXn : 0 ≤ (1 - x) ^ (p / q) := Real.rpow_nonneg (by linarith) _
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  have e2 : q * (1 / K - ((k : ℝ) / (k + 1)) ^ (1 / q) / K) * (k * K) =
      q * k * (1 - ((k : ℝ) / (k + 1)) ^ (1 / q)) := by field_simp
  rw [e2]
  have : q * k * (1 - ((k : ℝ) / (k + 1)) ^ (1 / q)) ≥ q * k * (1 / (q * (k + 1))) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have : 1 / q * (-1 / ((k : ℝ) + 1)) = -(1 / (q * (k + 1))) := by field_simp
    linarith
  have e3 : q * k * (1 / (q * ((k : ℝ) + 1))) = (k : ℝ) / (k + 1) := by field_simp
  linarith

/-- Lemma 2.7: `∑_{k=i}^n k^{-1-1/q}(1 - 1/(p k^{1/q}))^{p/q} ≤ q (i^{-1/q} - (n+1)^{-1/q})`. -/
theorem lem_telescope_arch {p : ℝ} (hp : 2 < p) {i n : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) :
    ∑ k ∈ Icc i n,
        1 / (k : ℝ) ^ (1 + 1 / conjExp p) * (1 - 1 / (p * (k : ℝ) ^ (1 / conjExp p))) ^ (p / conjExp p) ≤
      conjExp p * (1 / (i : ℝ) ^ (1 / conjExp p) - 1 / ((n : ℝ) + 1) ^ (1 / conjExp p)) := by
  induction n, hin using Nat.le_induction with
  | base =>
    rw [Icc_self, sum_singleton]
    exact telescope_term hp hi
  | succ m hm ih =>
    rw [sum_Icc_succ_top (by omega)]
    have ht := telescope_term hp (k := m + 1) (by omega)
    push_cast at ht ⊢
    have e : (m : ℝ) + 1 + 1 = (m : ℝ) + 2 := by ring
    rw [e] at ht
    rw [show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring]
    linarith




/-- For `p > 1`: `q > 1` and `1/q = 1 - 1/p`. -/
theorem conjExp_gt_one {p : ℝ} (hp : 1 < p) : 1 < conjExp p ∧ 1 / conjExp p = 1 - 1 / p := by
  have hp1 : 0 < p - 1 := by linarith
  have hp0 : 0 < p := by linarith
  unfold conjExp
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ hp1]; linarith
  · field_simp

/-- The antiderivative of `f*`: `d/dx [q x^{1/q} sin(α ln x)] = f*(x)` for `x > 0`, `p > 1`. -/
theorem hasDerivAt_antideriv {p α x : ℝ} (hp : 1 < p) (hx : 0 < x) :
    HasDerivAt (fun y => conjExp p * y ^ (1 / conjExp p) * Real.sin (α * Real.log y))
      (fStar p α x) x := by
  obtain ⟨hq1, hqi⟩ := conjExp_gt_one hp
  set q := conjExp p
  have d1 : HasDerivAt (fun y : ℝ => y ^ (1 / q)) ((1 / q) * x ^ (1 / q - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have d2 : HasDerivAt (fun y : ℝ => Real.sin (α * Real.log y))
      (Real.cos (α * Real.log x) * (α * x⁻¹)) x :=
    ((Real.hasDerivAt_log hx.ne').const_mul α).sin
  refine ((d1.const_mul q).mul d2).congr_deriv ?_
  have e1 : x ^ (1 / q - 1) = x ^ (-(1 / p)) := by
    congr 1; rw [hqi]; ring
  have e2 : x ^ (1 / q) = x ^ (-(1 / p)) * x := by
    rw [← e1, Real.rpow_sub_one hx.ne']; field_simp
  rw [e1, e2]
  unfold fStar
  have hq0 : q ≠ 0 := by linarith
  field_simp
  ring

/-- `f*` is continuous on `(0, ∞)`. -/
theorem continuousAt_fStar {p α x : ℝ} (hx : 0 < x) : ContinuousAt (fStar p α) x := by
  unfold fStar
  have hl : ContinuousAt Real.log x := Real.continuousAt_log hx.ne'
  have hr : ContinuousAt (fun y : ℝ => y ^ (-(1 / p))) x :=
    Real.continuousAt_rpow_const x _ (Or.inl hx.ne')
  have hla : ContinuousAt (fun y => α * Real.log y) x := hl.const_mul α
  exact hr.mul ((continuousAt_const.mul (Real.continuous_cos.continuousAt.comp hla)).add
    (Real.continuous_sin.continuousAt.comp hla))

/-- One step: `a*_j = F(j+1) - F(j)` with `F(x) = q x^{1/q} sin(α ln x)`. -/
theorem aStar_eq {p : ℝ} (hp : 1 < p) (α : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    aStar p α j =
      conjExp p * ((j : ℝ) + 1) ^ (1 / conjExp p) * Real.sin (α * Real.log ((j : ℝ) + 1)) -
        conjExp p * (j : ℝ) ^ (1 / conjExp p) * Real.sin (α * Real.log j) := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  unfold aStar
  have hpos : ∀ x ∈ Set.uIcc (j : ℝ) ((j : ℝ) + 1), 0 < x := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    linarith [hx.1]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun y => conjExp p * y ^ (1 / conjExp p) * Real.sin (α * Real.log y))
    (fun x hx => hasDerivAt_antideriv hp (hpos x hx))
    (ContinuousOn.intervalIntegrable fun x hx =>
      (continuousAt_fStar (hpos x hx)).continuousWithinAt)

/-- Section 3: `∑_{j=1}^k a*_j = ∫_1^{k+1} f* = q (k+1)^{1/q} sin(α ln(k+1))`. -/
theorem partial_sum_aStar {p : ℝ} (hp : 1 < p) (α : ℝ) (k : ℕ) :
    ∑ j ∈ Icc 1 k, aStar p α j =
      conjExp p * ((k : ℝ) + 1) ^ (1 / conjExp p) * Real.sin (α * Real.log ((k : ℝ) + 1)) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [sum_Icc_succ_top (by omega), ih, aStar_eq hp α (by omega)]
    push_cast
    ring

/-- Section 4: `∫_1^k ln² x / x^{1/p} dx = q k^{1/q}(ln² k - 2q ln k + 2q²) - 2q³` for `k ≥ 1`. -/
theorem integral_log_sq {p k : ℝ} (hp : 1 < p) (hk : 1 ≤ k) :
    ∫ x in (1 : ℝ)..k, Real.log x ^ 2 / x ^ (1 / p) =
      conjExp p * k ^ (1 / conjExp p) *
        (Real.log k ^ 2 - 2 * conjExp p * Real.log k + 2 * conjExp p ^ 2) - 2 * conjExp p ^ 3 := by
  obtain ⟨hq1, hqi⟩ := conjExp_gt_one hp
  set q := conjExp p
  have hpos : ∀ x ∈ Set.uIcc (1 : ℝ) k, 0 < x := by
    intro x hx
    rw [Set.uIcc_of_le hk] at hx
    linarith [hx.1]
  have key : ∀ x : ℝ, 0 < x → HasDerivAt
      (fun y => q * y ^ (1 / q) * (Real.log y ^ 2 - 2 * q * Real.log y + 2 * q ^ 2))
      (Real.log x ^ 2 / x ^ (1 / p)) x := by
    intro x hx
    have d1 : HasDerivAt (fun y : ℝ => y ^ (1 / q)) ((1 / q) * x ^ (1 / q - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx.ne')
    have dl := Real.hasDerivAt_log hx.ne'
    have d2 : HasDerivAt (fun y : ℝ => Real.log y ^ 2 - 2 * q * Real.log y + 2 * q ^ 2)
        (2 * Real.log x * x⁻¹ - 2 * q * x⁻¹) x := by
      have := ((dl.pow 2).sub (dl.const_mul (2 * q))).add_const (2 * q ^ 2)
      exact this.congr_deriv (by push_cast; ring)
    refine ((d1.const_mul q).mul d2).congr_deriv ?_
    have e1 : x ^ (1 / q - 1) = (x ^ (1 / p))⁻¹ := by
      rw [← Real.rpow_neg hx.le]; congr 1; rw [hqi]; ring
    have e2 : x ^ (1 / q) = (x ^ (1 / p))⁻¹ * x := by
      rw [← e1, Real.rpow_sub_one hx.ne']; field_simp
    rw [e1, e2]
    have hq0 : q ≠ 0 := by linarith
    have hx1 : 0 < x ^ (1 / p) := Real.rpow_pos_of_pos hx _
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => key x (hpos x hx))]
  · simp only [Real.one_rpow, Real.log_one]
    ring
  · apply ContinuousOn.intervalIntegrable
    intro x hx
    have hx0 := hpos x hx
    exact ((Real.continuousAt_log hx0.ne').pow 2).div
      (Real.continuousAt_rpow_const x _ (Or.inl hx0.ne'))
      (Real.rpow_pos_of_pos hx0 _).ne' |>.continuousWithinAt




/-- `powSum` is nonnegative for nonnegative sequences. -/
theorem powSum_nonneg {p : ℝ} {n : ℕ} {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) : 0 ≤ powSum p n a :=
  sum_nonneg fun k _ => Real.rpow_nonneg (ha k) p

/-- Admissibility is monotone in the constant. -/
theorem IsHardyConst.mono {p : ℝ} {n : ℕ} {d d' : ℝ} (hd : IsHardyConst p n d) (h : d ≤ d') :
    IsHardyConst p n d' := fun a ha =>
  (hd a ha).trans (mul_le_mul_of_nonneg_right h (powSum_nonneg ha))

/-- Admissible constants are at least `1` (test with `a = e₁`), for `n ≥ 1`, `p > 0`. -/
theorem one_le_of_isHardyConst {p : ℝ} (hp : 0 < p) {n : ℕ} (hn : 1 ≤ n) {d : ℝ}
    (hd : IsHardyConst p n d) : 1 ≤ d := by
  set e : ℕ → ℝ := fun j => if j = 1 then 1 else 0 with he
  have he0 : ∀ k, 0 ≤ e k := fun k => by simp only [he]; split_ifs <;> norm_num
  have h1 : (1 : ℕ) ∈ Icc 1 n := mem_Icc.mpr ⟨le_refl 1, hn⟩
  have hS : powSum p n e = 1 := by
    unfold powSum
    rw [sum_eq_single_of_mem 1 h1]
    · simp [he]
    · intro k _ hk
      simp [he, hk, Real.zero_rpow hp.ne']
  have hL : 1 ≤ hardyLHS p n e := by
    unfold hardyLHS
    have := single_le_sum (f := fun k : ℕ => ((1 / (k : ℝ)) * ∑ j ∈ Icc 1 k, e j) ^ p)
      (fun k _ => Real.rpow_nonneg
        (mul_nonneg (by positivity) (sum_nonneg fun j _ => he0 j)) p) h1
    simpa [he] using this
  have := hd e he0
  rw [hS, mul_one] at this
  linarith

/-- The crude constant `n` is admissible (power-mean inequality), for `p ≥ 1`. -/
theorem isHardyConst_n {p : ℝ} (hp : 1 ≤ p) (n : ℕ) : IsHardyConst p n n := by
  intro a ha
  unfold hardyLHS powSum
  have hterm : ∀ k ∈ Icc 1 n, ((1 / (k : ℝ)) * ∑ j ∈ Icc 1 k, a j) ^ p ≤
      ∑ j ∈ Icc 1 n, a j ^ p := by
    intro k hk
    obtain ⟨hk1, hkn⟩ := mem_Icc.mp hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    have hw : ∑ j ∈ Icc 1 k, (1 / (k : ℝ)) = 1 := by
      rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; field_simp; simp
    have hJ := Real.rpow_arith_mean_le_arith_mean_rpow (s := Icc 1 k) (fun _ => 1 / (k : ℝ)) a
      (fun _ _ => by positivity) hw (fun j _ => ha j) hp
    rw [mul_sum]
    refine hJ.trans ?_
    rw [← mul_sum]
    have hsub : ∑ j ∈ Icc 1 k, a j ^ p ≤ ∑ j ∈ Icc 1 n, a j ^ p :=
      sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hkn)
        (fun j _ _ => Real.rpow_nonneg (ha j) p)
    have hS0 : 0 ≤ ∑ j ∈ Icc 1 k, a j ^ p := sum_nonneg fun j _ => Real.rpow_nonneg (ha j) p
    have h1k : 1 / (k : ℝ) ≤ 1 := by rw [div_le_one hk0]; exact_mod_cast hk1
    nlinarith
  calc ∑ k ∈ Icc 1 n, ((1 / (k : ℝ)) * ∑ j ∈ Icc 1 k, a j) ^ p
      ≤ ∑ k ∈ Icc 1 n, ∑ j ∈ Icc 1 n, a j ^ p := sum_le_sum hterm
    _ = n * ∑ j ∈ Icc 1 n, a j ^ p := by
      rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; simp

/-- `d_n(p) ≥ 1` for `n ≥ 1`, `p ≥ 1`. -/
theorem one_le_dConst {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ dConst p n :=
  le_csInf ⟨n, isHardyConst_n hp n⟩ fun _ hd => one_le_of_isHardyConst (by linarith) hn hd

/-- Any admissible constant bounds `d_n` from above (`p ≥ 1`, `n ≥ 1`). -/
theorem dConst_le {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (hn : 1 ≤ n) {d : ℝ} (hd : IsHardyConst p n d) :
    dConst p n ≤ d :=
  csInf_le ⟨1, fun _ hd' => one_le_of_isHardyConst (by linarith) hn hd'⟩ hd

/-- The best constant is itself admissible: `∑ ((1/k) ∑ a_j)^p ≤ d_n ∑ a_k^p` for every
nonnegative `a` (`p ≥ 1`, `n ≥ 1`); this is the inequality `d_n ≥ ∑ M_i a_i^p / ∑ a_i^p`
used in Section 3. -/
theorem isHardyConst_dConst {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (_hn : 1 ≤ n) :
    IsHardyConst p n (dConst p n) := by
  intro a ha
  have hS0 := powSum_nonneg (p := p) (n := n) ha
  rcases hS0.eq_or_lt with hS | hS
  · -- all `a_k = 0`, so the left side vanishes
    have hz : ∀ k ∈ Icc 1 n, a k = 0 := by
      intro k hk
      have h := (sum_eq_zero_iff_of_nonneg (fun j _ => Real.rpow_nonneg (ha j) p)).mp hS.symm k hk
      exact (Real.rpow_eq_zero (ha k) (by linarith)).mp h
    have hL : hardyLHS p n a = 0 := by
      unfold hardyLHS
      apply sum_eq_zero
      intro k hk
      have : ∑ j ∈ Icc 1 k, a j = 0 := sum_eq_zero fun j hj =>
        hz j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, (mem_Icc.mp hj).2.trans (mem_Icc.mp hk).2⟩)
      rw [this, mul_zero, Real.zero_rpow (by linarith)]
    rw [hL, ← hS, mul_zero]
  · have : hardyLHS p n a / powSum p n a ≤ dConst p n :=
      le_csInf ⟨n, isHardyConst_n hp n⟩ fun d hd => by
        rw [div_le_iff₀ hS]; exact hd a ha
    rwa [div_le_iff₀ hS] at this

/-- Eq. (4.1): `∑_{j=1}^k j^{-1/p} ≤ q k^{1/q} - q + 1` for `k ≥ 1`. -/
theorem sum_rpow_le {p : ℝ} (hp : 1 < p) {k : ℕ} (hk : 1 ≤ k) :
    ∑ j ∈ Icc 1 k, ((j : ℝ) ^ (1 / p))⁻¹ ≤
      conjExp p * (k : ℝ) ^ (1 / conjExp p) - conjExp p + 1 := by
  have hq1 : 1 < conjExp p := by
    unfold conjExp; rw [lt_div_iff₀ (by linarith)]; linarith
  have hqi : 1 / conjExp p = 1 - 1 / p := by unfold conjExp; field_simp
  set q := conjExp p
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [sum_Icc_succ_top (by omega)]
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by linarith
    -- m^{1/q} ≤ (m+1)^{1/q} - (1/q)(m+1)^{-1/p}
    have hb := rpow_one_add_le_one_add_mul_self (s := -1 / ((m : ℝ) + 1)) (p := 1 / q)
      (by rw [neg_div, neg_le_neg_iff, div_le_one hm1]; linarith) (by positivity)
      (by rw [div_le_one (by linarith)]; linarith)
    have hfrac : 1 + -1 / ((m : ℝ) + 1) = (m : ℝ) / (m + 1) := by field_simp; ring
    rw [hfrac, Real.div_rpow hm0.le hm1.le, div_le_iff₀ (by positivity)] at hb
    have hneg : ((m : ℝ) + 1) ^ (1 / q) * (1 / q * (-1 / ((m : ℝ) + 1))) =
        -(1 / q) * (((m : ℝ) + 1) ^ (1 / p))⁻¹ := by
      have e : ((m : ℝ) + 1) ^ (1 / q) = ((m : ℝ) + 1) ^ (1 / q - 1) * ((m : ℝ) + 1) := by
        rw [Real.rpow_sub_one hm1.ne']; field_simp
      rw [e, show 1 / q - 1 = -(1 / p) by rw [hqi]; ring, Real.rpow_neg hm1.le]
      field_simp
    have hexp : (1 + 1 / q * (-1 / ((m : ℝ) + 1))) * ((m : ℝ) + 1) ^ (1 / q) =
        ((m : ℝ) + 1) ^ (1 / q) - (1 / q) * (((m : ℝ) + 1) ^ (1 / p))⁻¹ := by
      rw [mul_comm, mul_add, mul_one, hneg]; ring
    rw [hexp] at hb
    push_cast
    have hq0 : 0 < q := by linarith
    have : q * (m : ℝ) ^ (1 / q) ≤
        q * ((m : ℝ) + 1) ^ (1 / q) - (((m : ℝ) + 1) ^ (1 / p))⁻¹ := by
      have := mul_le_mul_of_nonneg_left hb hq0.le
      rw [mul_sub, ← mul_assoc, mul_one_div_cancel hq0.ne', one_mul] at this
      linarith
    linarith




/-- One step of the Hardy, Littlewood and Polya argument: for `x, y ≥ 0`, `k ≥ 1`,
`(p-1)(x^p - q x^{p-1}(k x - (k-1) y)) ≤ (k-1) y^p - k x^p`. -/
theorem hardy_term {p x y k : ℝ} (hp : 1 < p) (hx : 0 ≤ x) (hy : 0 ≤ y) (hk : 1 ≤ k) :
    (p - 1) * (x ^ p - conjExp p * (x ^ (p - 1) * (k * x - (k - 1) * y))) ≤
      (k - 1) * y ^ p - k * x ^ p := by
  have hp1 : 0 < p - 1 := by linarith
  have hp0 : 0 < p := by linarith
  have hq : conjExp p * (p - 1) = p := by unfold conjExp; field_simp
  have hxx : x ^ (p - 1) * x = x ^ p := by
    have := Real.rpow_add' hx (show (p - 1) + 1 ≠ 0 by linarith)
    rw [show p - 1 + 1 = p by ring, Real.rpow_one] at this
    exact this.symm
  have hY := Real.geom_mean_le_arith_mean2_weighted (w₁ := (p - 1) / p) (w₂ := 1 / p)
    (p₁ := x ^ p) (p₂ := y ^ p) (by positivity) (by positivity)
    (Real.rpow_nonneg hx p) (Real.rpow_nonneg hy p) (by field_simp; ring)
  rw [← Real.rpow_mul hx, ← Real.rpow_mul hy, show p * ((p - 1) / p) = p - 1 by field_simp,
    show p * (1 / p) = 1 by field_simp, Real.rpow_one] at hY
  have hY' : p * (x ^ (p - 1) * y) ≤ (p - 1) * x ^ p + y ^ p := by
    have := mul_le_mul_of_nonneg_left hY hp0.le
    have e : p * ((p - 1) / p * x ^ p + 1 / p * y ^ p) = (p - 1) * x ^ p + y ^ p := by
      field_simp
    linarith
  have hk1 : 0 ≤ k - 1 := by linarith
  have hY'' := mul_le_mul_of_nonneg_left hY' hk1
  have e2 : (p - 1) * (x ^ p - conjExp p * (x ^ (p - 1) * (k * x - (k - 1) * y))) =
      (p - 1) * x ^ p - p * k * x ^ p + (k - 1) * (p * (x ^ (p - 1) * y)) := by
    linear_combination (-k * x ^ (p - 1) * x + (k - 1) * x ^ (p - 1) * y) * hq - p * k * hxx
  rw [e2]
  linear_combination hY''

/-- Telescoped form: if `a_k = k α_k - (k-1) α_{k-1}` with `α ≥ 0`, then
`(p-1) ∑_{k=1}^n (α_k^p - q α_k^{p-1} a_k) ≤ -n α_n^p`. -/
theorem hardy_telescope {p : ℝ} (hp : 1 < p) (a α : ℕ → ℝ) (hα : ∀ k, 0 ≤ α k)
    (hrel : ∀ k, 1 ≤ k → a k = k * α k - ((k : ℝ) - 1) * α (k - 1)) (n : ℕ) :
    (p - 1) * ∑ k ∈ Icc 1 n, (α k ^ p - conjExp p * (α k ^ (p - 1) * a k)) ≤
      -((n : ℝ) * α n ^ p) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [sum_Icc_succ_top (by omega), mul_add, hrel (m + 1) (by omega), Nat.add_sub_cancel]
    have ht := hardy_term hp (hα (m + 1)) (hα m) (k := ((m + 1 : ℕ) : ℝ))
      (by push_cast; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
    push_cast at ht ⊢
    rw [show (m : ℝ) + 1 - 1 = m by ring] at ht ⊢
    linarith

/-- Hardy's inequality for finite sequences (Remark 4.1): `q^p` is admissible. -/
theorem hardy_finite {p : ℝ} (hp : 2 < p) (n : ℕ) : IsHardyConst p n (conjExp p ^ p) := by
  intro a ha
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  obtain ⟨hq1, hqi⟩ := conjExp_gt_one hp1
  have hq0 : 0 < conjExp p := by linarith
  have hqp : (p - 1) * conjExp p = p := by
    have : p - 1 ≠ 0 := by linarith
    unfold conjExp; field_simp
  set q := conjExp p with hqdef
  set α : ℕ → ℝ := fun k => (1 / (k : ℝ)) * ∑ j ∈ Icc 1 k, a j with hαdef
  have hα : ∀ k, 0 ≤ α k := fun k => mul_nonneg (by positivity) (sum_nonneg fun j _ => ha j)
  have hrel : ∀ k, 1 ≤ k → a k = k * α k - ((k : ℝ) - 1) * α (k - 1) := by
    intro k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    simp only [hαdef, Nat.add_sub_cancel]
    rw [sum_Icc_succ_top (by omega)]
    push_cast
    have h1 : ((m : ℝ) + 1) * (1 / ((m : ℝ) + 1) * (∑ j ∈ Icc 1 m, a j + a (m + 1))) =
        ∑ j ∈ Icc 1 m, a j + a (m + 1) := by field_simp
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm; simp
    · have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
      have h2 : ((m : ℝ) + 1 - 1) * (1 / (m : ℝ) * ∑ j ∈ Icc 1 m, a j) = ∑ j ∈ Icc 1 m, a j := by
        rw [show (m : ℝ) + 1 - 1 = m by ring]; field_simp
      rw [h1, h2]; ring
  have hT := hardy_telescope hp1 a α hα hrel n
  change ∑ k ∈ Icc 1 n, α k ^ p ≤ q ^ p * ∑ k ∈ Icc 1 n, a k ^ p
  set S := ∑ k ∈ Icc 1 n, α k ^ p with hS
  set T := ∑ k ∈ Icc 1 n, a k ^ p with hTdef
  set W := ∑ k ∈ Icc 1 n, α k ^ (p - 1) * a k with hW
  have hS0 : 0 ≤ S := sum_nonneg fun k _ => Real.rpow_nonneg (hα k) p
  have hT0 : 0 ≤ T := sum_nonneg fun k _ => Real.rpow_nonneg (ha k) p
  have hSW : S ≤ q * W := by
    rw [sum_sub_distrib, ← mul_sum] at hT
    have : 0 ≤ (n : ℝ) * α n ^ p := mul_nonneg (Nat.cast_nonneg n) (Real.rpow_nonneg (hα n) p)
    by_contra h
    replace h := not_le.mp h
    have := mul_pos (show 0 < p - 1 by linarith) (show 0 < S - q * W by linarith)
    linarith
  have hconj : q.HolderConjugate p := by
    rw [Real.holderConjugate_iff]
    refine ⟨hq1, ?_⟩
    rw [inv_eq_one_div, inv_eq_one_div, hqi]; ring
  have hH := Real.inner_le_Lp_mul_Lq_of_nonneg (Icc 1 n) (f := fun k => α k ^ (p - 1)) (g := a)
    hconj (fun k _ => Real.rpow_nonneg (hα k) _) (fun k _ => ha k)
  have hfq : ∑ k ∈ Icc 1 n, (α k ^ (p - 1)) ^ q = S := by
    refine sum_congr rfl fun k _ => ?_
    rw [← Real.rpow_mul (hα k), hqp]
  rw [hfq] at hH
  change W ≤ S ^ (1 / q) * T ^ (1 / p) at hH
  rcases hS0.eq_or_lt with h0 | hpos
  · rw [← h0]; exact mul_nonneg (Real.rpow_nonneg hq0.le p) hT0
  · have hsplit : S = S ^ (1 / q) * S ^ (1 / p) := by
      rw [← Real.rpow_add hpos, hqi, show 1 - 1 / p + 1 / p = (1 : ℝ) by ring, Real.rpow_one]
    have hSq : 0 < S ^ (1 / q) := Real.rpow_pos_of_pos hpos _
    have h1 : S ^ (1 / q) * S ^ (1 / p) ≤ S ^ (1 / q) * (q * T ^ (1 / p)) := by
      rw [← hsplit]
      calc S ≤ q * W := hSW
        _ ≤ q * (S ^ (1 / q) * T ^ (1 / p)) := mul_le_mul_of_nonneg_left hH hq0.le
        _ = S ^ (1 / q) * (q * T ^ (1 / p)) := by ring
    have h2 : S ^ (1 / p) ≤ q * T ^ (1 / p) := le_of_mul_le_mul_left h1 hSq
    have h3 := Real.rpow_le_rpow (Real.rpow_nonneg hS0 _) h2 hp0.le
    rw [← Real.rpow_mul hS0, Real.mul_rpow hq0.le (Real.rpow_nonneg hT0 _),
      ← Real.rpow_mul hT0, show 1 / p * p = (1 : ℝ) by field_simp, Real.rpow_one,
      Real.rpow_one] at h3
    exact h3

/-- `d_n(p) ≤ q^p` (`p > 2`, `n ≥ 1`). -/
theorem dConst_le_qp {p : ℝ} (hp : 2 < p) {n : ℕ} (hn : 1 ≤ n) : dConst p n ≤ conjExp p ^ p :=
  dConst_le (by linarith) hn (hardy_finite hp n)




/-- The root `α` of `tan(α ln b) + α q = 0` in `(π/(2 ln b), π/ln b)` exists for every `b > 1`
(`p > 1`), so the hypothesis `IsAlphaRoot` of Theorem 1.2(ii) is satisfiable. -/
theorem exists_alphaRoot {p b : ℝ} (hp : 1 < p) (hb : 1 < b) : ∃ α, IsAlphaRoot p b α := by
  obtain ⟨hq1, -⟩ := conjExp_gt_one hp
  have hL : 0 < Real.log b := Real.log_pos hb
  set L := Real.log b with hLdef
  set q := conjExp p with hqdef
  set g : ℝ → ℝ := fun α => Real.sin (α * L) + α * q * Real.cos (α * L) with hg
  have hlo : π / (2 * L) < π / L := by
    rw [div_lt_div_iff₀ (by positivity) hL]; nlinarith [Real.pi_pos]
  have hcont : ContinuousOn g (Set.Icc (π / (2 * L)) (π / L)) := by
    apply Continuous.continuousOn
    exact (Real.continuous_sin.comp (continuous_id.mul continuous_const)).add
      ((continuous_id.mul continuous_const).mul
        (Real.continuous_cos.comp (continuous_id.mul continuous_const)))
  have hga : g (π / (2 * L)) = 1 := by
    simp only [hg]
    rw [show π / (2 * L) * L = π / 2 by field_simp, Real.sin_pi_div_two, Real.cos_pi_div_two]
    ring
  have hgb : g (π / L) = -(π / L * q) := by
    simp only [hg]
    rw [show π / L * L = π by field_simp, Real.sin_pi, Real.cos_pi]
    ring
  have hneg : g (π / L) < 0 := by
    rw [hgb]; have : 0 < π / L * q := by positivity
    linarith
  obtain ⟨α, ⟨h1, h2⟩, hα⟩ :=
    intermediate_value_Ioo' hlo.le hcont (show (0 : ℝ) ∈ Set.Ioo (g (π / L)) (g (π / (2 * L))) by
      rw [hga]; exact ⟨hneg, one_pos⟩)
  refine ⟨α, h1, h2, ?_⟩
  have hαL1 : π / 2 < α * L := by
    have := mul_lt_mul_of_pos_right h1 hL
    rwa [show π / (2 * L) * L = π / 2 by field_simp] at this
  have hαL2 : α * L < π := by
    have := mul_lt_mul_of_pos_right h2 hL
    rwa [show π / L * L = π by field_simp] at this
  have hcos : Real.cos (α * L) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt hαL1 (by linarith [Real.pi_pos])
  simp only [hg] at hα
  show Real.tan (α * L) + α * q = 0
  rw [Real.tan_eq_sin_div_cos, div_add' _ _ _ hcos.ne, div_eq_zero_iff]
  left
  linarith

end Gadjev2026Hardy



set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Gadjev2026Hardy in
theorem solution {p : ℝ} (hp : 2 < p) {i n : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) :
    ∑ k ∈ Icc i n,
        1 / (k : ℝ) ^ (1 + 1 / conjExp p) * (1 - 1 / (p * (k : ℝ) ^ (1 / conjExp p))) ^ (p / conjExp p) ≤
      conjExp p * (1 / (i : ℝ) ^ (1 / conjExp p) - 1 / ((n : ℝ) + 1) ^ (1 / conjExp p)) := by
  apply Gadjev2026Hardy.lem_telescope_arch <;> assumption
