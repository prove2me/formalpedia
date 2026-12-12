-- Prove2me | Definitions.hex_31.hex_75.Def_HeilGiraudinPrimeParameters
-- name    : HeilGiraudinPrimeParameters
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T14:47:59.733255+00:00
-- url     : https://prove2.me/theorems/31751183-d2db-5861-b285-e77a14c357d3
-- title:
--   Heilbronn Giraudin module GiraudinPrimeParameters
-- statement:
--   Module `GiraudinPrimeParameters` of the Giraudin Heilbronn family construction (six-level digit design, lift box division by $r^3$), as part of the Heilbronn family theorem upload. Definitions and proved lemmas from mvp593/math heilbronn-triangle, retargeted to Lean v4.33.1 with minimal drift fixes documented in the branch.
-- source:
--   mvp593/math heilbronn-triangle/Submission/GiraudinPrimeParameters.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1 (ite/dite renames, prod_le_prod, isClosed_of_discrete, convert fixes).

import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic
import Mathlib.Analysis.SpecificLimits.Basic
import Definitions.hex_ff.hex_34.Def_HeilCompositeWindow
import Definitions.hex_73.hex_63.Def_HeilGiraudinLift

namespace Heilbronn.Giraudin

/-- The source's exact row-three digit range at `k = 1260`. -/
def giraudinRowWidth (r : ℕ) : ℕ := 4800 * 1260^2 * r^3

/-- The source's prime-search threshold `Q = 600 k² r² M`. -/
def giraudinPrimeSearchBound (r : ℕ) : ℕ :=
  600 * 1260^2 * r^2 * giraudinRowWidth r

/-- The fixed coefficient in Giraudin's main-prime search interval. -/
def giraudinPrimeConstant : ℕ := 600 * 1260^2 * 4800 * 1260^2

/-- The main-prime search bound is exactly a constant times `r^5`. -/
theorem giraudinPrimeSearchBound_eq (r : ℕ) :
    giraudinPrimeSearchBound r = giraudinPrimeConstant * r^5 := by
  unfold giraudinPrimeSearchBound giraudinRowWidth giraudinPrimeConstant
  ring

/-- The chosen main auxiliary prime lies in the fixed-factor `r^5` interval. -/
theorem auxiliary_prime_rpow5_bounds {r b : ℕ}
    (hlo : giraudinPrimeSearchBound r < b)
    (hhi : b ≤ 2 * giraudinPrimeSearchBound r) :
    giraudinPrimeConstant * r^5 < b ∧
      b ≤ 2 * giraudinPrimeConstant * r^5 := by
  rw [giraudinPrimeSearchBound_eq r] at hlo hhi
  exact ⟨hlo, by simpa [Nat.mul_assoc] using hhi⟩

/-- Bertrand's postulate supplies the auxiliary prime used in Giraudin's
composite modulus. The additional inequality `r M < B₂` is the source's
`L₃ < B₂` requirement. -/
theorem exists_giraudin_auxiliary_prime (r : ℕ) (hr : 0 < r) :
    ∃ q, Nat.Prime q ∧ giraudinPrimeSearchBound r < q ∧
      q ≤ 2 * giraudinPrimeSearchBound r ∧
      r * giraudinRowWidth r < q := by
  have hQ : 0 < giraudinPrimeSearchBound r := by
    dsimp [giraudinPrimeSearchBound, giraudinRowWidth]
    positivity
  obtain ⟨q, hq, hlo, hhi⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (giraudinPrimeSearchBound r) hQ.ne'
  refine ⟨q, hq, hlo, hhi, ?_⟩
  have hM : 0 < giraudinRowWidth r := by
    dsimp [giraudinRowWidth]
    positivity
  have hfactor : 2 ≤ 600 * 1260^2 * r := by omega
  have hQfactor : giraudinPrimeSearchBound r =
      (600 * 1260^2 * r) * (r * giraudinRowWidth r) := by
    unfold giraudinPrimeSearchBound
    rw [giraudinRowWidth]
    ring
  have hprod : r * giraudinRowWidth r <
      (600 * 1260^2 * r) * (r * giraudinRowWidth r) := by
    have hA : 0 < r * giraudinRowWidth r := Nat.mul_pos hr hM
    have hA2 : r * giraudinRowWidth r < 2 * (r * giraudinRowWidth r) := by omega
    exact lt_of_lt_of_le hA2 (Nat.mul_le_mul_right _ hfactor)
  calc
    r * giraudinRowWidth r < giraudinPrimeSearchBound r := by rw [hQfactor]; exact hprod
    _ < q := hlo

/-- The prime interval supplied by Bertrand satisfies both integer size
hypotheses of the composite determinant-window argument, with the exact source
choice `M = 4800·1260²·r³` and `B = r B₂`. -/
theorem giraudin_parameter_bounds (r q : ℕ) (hr : 0 < r)
    (hlo : giraudinPrimeSearchBound r < q)
    (hhi : q ≤ 2 * giraudinPrimeSearchBound r) :
    100 * (6 * (1260 : ℤ)^2 * (r : ℤ)^3 *
      (giraudinRowWidth r : ℤ)) ≤ (r : ℤ) * q - 1 ∧
    2 * (q : ℤ) * r ≤ (giraudinRowWidth r : ℤ)^2 := by
  have hQ : 600 * (1260 : ℤ)^2 * (r : ℤ)^2 *
      (giraudinRowWidth r : ℤ) < (q : ℤ) := by
    have h := hlo
    simp [giraudinPrimeSearchBound] at h
    exact_mod_cast h
  have hQupper : (q : ℤ) ≤
      1200 * (1260 : ℤ)^2 * (r : ℤ)^2 *
        (giraudinRowWidth r : ℤ) := by
    have hnat : q ≤ 1200 * 1260^2 * r^2 * giraudinRowWidth r := by
      have h := hhi
      simp [giraudinPrimeSearchBound, giraudinRowWidth] at h ⊢
      nlinarith [h]
    exact_mod_cast hnat
  have hM : (giraudinRowWidth r : ℤ) =
      4800 * (1260 : ℤ)^2 * (r : ℤ)^3 := by
    simp [giraudinRowWidth]
  have hrz : 0 < (r : ℤ) := by exact_mod_cast hr
  have hbase := CompositeWindow.giraudin_base_bound
    (k := 1260) (r := (r : ℤ)) (M := (giraudinRowWidth r : ℤ))
    (B₂ := (q : ℤ)) (B := (r : ℤ) * q) hrz hQ rfl
  have htheta := CompositeWindow.giraudin_theta_bound
    (k := 1260) (r := (r : ℤ)) (M := (giraudinRowWidth r : ℤ))
    (B₂ := (q : ℤ)) hrz hM hQupper
  exact ⟨by simpa using hbase, htheta⟩

/-- The exact theta parameter in the source's divisor-moment geometric
series is at most one half, so every finite partial geometric sum is at most 2. -/
theorem giraudin_theta_geometric_sum (r q n : ℕ) (hr : 0 < r)
    (hlo : giraudinPrimeSearchBound r < q)
    (hhi : q ≤ 2 * giraudinPrimeSearchBound r) :
    ∑ j ∈ Finset.range n,
      (((r : ℝ) * q) / (giraudinRowWidth r : ℝ)^2)^j ≤ 2 := by
  have hparam := (giraudin_parameter_bounds r q hr hlo hhi).2
  have hreal : 2 * (q : ℝ) * r ≤ (giraudinRowWidth r : ℝ)^2 := by
    exact_mod_cast hparam
  have hwidth : 0 < giraudinRowWidth r := by
    dsimp [giraudinRowWidth]
    positivity
  have hwidthR : (0 : ℝ) < (giraudinRowWidth r : ℝ) := by exact_mod_cast hwidth
  have hden : 0 < (giraudinRowWidth r : ℝ)^2 := sq_pos_of_pos hwidthR
  have hratio : 0 ≤ (r : ℝ) * q / (giraudinRowWidth r : ℝ)^2 := by positivity
  have hratio' : (r : ℝ) * q / (giraudinRowWidth r : ℝ)^2 ≤ 1 / 2 := by
    rw [div_le_iff₀ hden]
    nlinarith [hreal]
  calc
    ∑ j ∈ Finset.range n,
        (((r : ℝ) * q) / (giraudinRowWidth r : ℝ)^2)^j ≤
      ∑ j ∈ Finset.range n, (1 / (2 : ℝ))^j := by
        apply Finset.sum_le_sum
        intro j hj
        exact pow_le_pow_left₀ hratio hratio' j
    _ ≤ 2 := sum_geometric_two_le n

/-- Finite powers of the reciprocal of an integer prime at least two have
the geometric-series bound needed for the `r`-adic tail in the divisor moment. -/
theorem giraudin_inverse_prime_geometric_sum (r n : ℕ) (hr : 2 ≤ r) :
    ∑ j ∈ Finset.range n, (1 / (r : ℝ)) ^ j ≤ 2 := by
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hratio : 0 ≤ (1 / (r : ℝ)) := by positivity
  have hratio' : (1 / (r : ℝ)) ≤ (1 / (2 : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < r) (by positivity : (0 : ℝ) < 2)]
    nlinarith
  calc
    ∑ j ∈ Finset.range n, (1 / (r : ℝ)) ^ j ≤
        ∑ j ∈ Finset.range n, (1 / (2 : ℝ)) ^ j := by
      apply Finset.sum_le_sum
      intro j hj
      exact pow_le_pow_left₀ hratio hratio' j
    _ ≤ 2 := sum_geometric_two_le n

/-- The finite initial sum of powers `r, …, r^(j+1)` is at most twice
its largest term when `r ≥ 2`; this is the first inner-series estimate in the
source's divisor-moment bound. -/
theorem giraudin_prime_initial_sum_le (r j : ℕ) (hr : 2 ≤ r) :
    ∑ i ∈ Finset.range (j + 1), (r : ℝ) ^ (i + 1) ≤
      2 * (r : ℝ) ^ (j + 1) := by
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  induction j with
  | zero => simp; nlinarith
  | succ j ih =>
      rw [show j.succ + 1 = (j + 1) + 1 by omega, Finset.sum_range_succ]
      have hpow : 2 * (r : ℝ) ^ (j + 1) ≤ (r : ℝ) ^ (j + 2) := by
        calc
          2 * (r : ℝ) ^ (j + 1) ≤ (r : ℝ) * (r : ℝ) ^ (j + 1) := by
            gcongr
          _ = (r : ℝ) ^ (j + 2) := by
            rw [show j + 2 = (j + 1) + 1 by omega, pow_succ]
            ring
      have hnonneg : 0 ≤ (r : ℝ) ^ (j + 2) := pow_nonneg (by positivity) _
      nlinarith

/-- The positive-exponent tail of the reciprocal-prime geometric series is
bounded by one, as used after the initial `j+1` levels in the source's double sum. -/
theorem giraudin_inverse_prime_geometric_tail (r n : ℕ) (hr : 2 ≤ r) :
    ∑ j ∈ Finset.range n, (1 / (r : ℝ)) ^ (j + 1) ≤ 1 := by
  have hsum := giraudin_inverse_prime_geometric_sum r n hr
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hratio' : (1 / (r : ℝ)) ≤ (1 / (2 : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < r) (by positivity : (0 : ℝ) < 2)]
    nlinarith
  calc
    ∑ j ∈ Finset.range n, (1 / (r : ℝ)) ^ (j + 1) =
        (1 / (r : ℝ)) * ∑ j ∈ Finset.range n, (1 / (r : ℝ)) ^ j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [pow_succ]
      ring
    _ ≤ (1 / (2 : ℝ)) * 2 :=
      mul_le_mul hratio' hsum (by positivity) (by norm_num)
    _ = 1 := by norm_num

/-- Combining the `r^(j+1)` inner-series factor with the `j`th power of
`q/M²` produces the source's exact geometric ratio `rq/M²`. -/
theorem giraudin_moment_weight_identity (r q M : ℝ) (j : ℕ) :
    (q / M^2) ^ j * r ^ (j + 1) = r * ((r * q / M^2) ^ j) := by
  rw [div_pow, div_pow, mul_pow, pow_succ]
  field_simp
  ring

/-- The two inner ranges in the source's divisor-moment estimate combine
into at most `3 r^(j+1)`: the initial powers contribute at most twice the top
power and the later reciprocal-prime tail contributes at most once. -/
theorem giraudin_moment_inner_sum_le (r j n : ℕ) (hr : 2 ≤ r) :
    (∑ i ∈ Finset.range (j + 1), (r : ℝ) ^ (i + 1)) +
      (∑ s ∈ Finset.range n,
        (r : ℝ) ^ (j + 2 + s) * (1 / (r : ℝ)) ^ (2 * (s + 1))) ≤
      3 * (r : ℝ) ^ (j + 1) := by
  have hfirst := giraudin_prime_initial_sum_le r j hr
  have htail := giraudin_inverse_prime_geometric_tail r n hr
  have hrne : (r : ℝ) ≠ 0 := by
    have hpos : (0 : ℝ) < r := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hr)
    exact ne_of_gt hpos
  have hsecond :
      (∑ s ∈ Finset.range n,
        (r : ℝ) ^ (j + 2 + s) * (1 / (r : ℝ)) ^ (2 * (s + 1))) =
        (r : ℝ) ^ (j + 1) *
          ∑ s ∈ Finset.range n, ((r : ℝ)⁻¹) ^ (s + 1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s hs
    have hnum : (r : ℝ) ^ (j + 2 + s) =
        (r : ℝ) ^ (j + 1) * (r : ℝ) ^ (s + 1) := by
      rw [show j + 2 + s = (j + 1) + (s + 1) by omega, pow_add]
    have hden : (1 / (r : ℝ)) ^ (2 * (s + 1)) =
        ((r : ℝ)⁻¹) ^ (s + 1) * ((r : ℝ)⁻¹) ^ (s + 1) := by
      rw [show 2 * (s + 1) = (s + 1) + (s + 1) by omega, pow_add, one_div]
    rw [hnum, hden]
    have hcancel : (r : ℝ) ^ (s + 1) * ((r : ℝ)⁻¹) ^ (s + 1) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hrne, one_pow]
    calc
      ((r : ℝ) ^ (j + 1) * (r : ℝ) ^ (s + 1)) *
          (((r : ℝ)⁻¹) ^ (s + 1) * ((r : ℝ)⁻¹) ^ (s + 1)) =
          (r : ℝ) ^ (j + 1) *
            ((r : ℝ) ^ (s + 1) * ((r : ℝ)⁻¹) ^ (s + 1)) *
            ((r : ℝ)⁻¹) ^ (s + 1) := by ring
      _ = (r : ℝ) ^ (j + 1) * ((r : ℝ)⁻¹) ^ (s + 1) := by
        rw [hcancel]
        ring
  have htail' :
      ∑ s ∈ Finset.range n, ((r : ℝ)⁻¹) ^ (s + 1) ≤ 1 := by
    simpa only [one_div] using htail
  rw [hsecond]
  have hpownonneg : 0 ≤ (r : ℝ) ^ (j + 1) := pow_nonneg (by positivity) _
  nlinarith [mul_le_mul_of_nonneg_left htail' hpownonneg]

/-- The no-`r` part of the source moment estimate is also bounded by two:
its ratio `q/M²` is no larger than the source's `(rq)/M²` ratio. -/
theorem giraudin_moment_initial_series_bound (r q M k : ℕ)
    (hr : 2 ≤ r) (hM : 0 < M)
    (hgeom : ∑ j ∈ Finset.range k,
      (((r : ℝ) * q) / (M : ℝ)^2) ^ j ≤ 2) :
    ∑ j ∈ Finset.range k, ((q : ℝ) / (M : ℝ)^2) ^ j ≤ 2 := by
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hden : 0 < (M : ℝ)^2 := sq_pos_of_pos hMpos
  have hq : 0 ≤ (q : ℝ) := by positivity
  have hratio : 0 ≤ (q : ℝ) / (M : ℝ)^2 := by positivity
  have hratio' : (q : ℝ) / (M : ℝ)^2 ≤
      ((r : ℝ) * q) / (M : ℝ)^2 := by
    rw [div_le_iff₀ hden]
    have hqle : (q : ℝ) ≤ (r : ℝ) * q := by
      nlinarith [mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr hrR)]
    field_simp [ne_of_gt hden]
    simpa [mul_comm] using hqle
  calc
    ∑ j ∈ Finset.range k, ((q : ℝ) / (M : ℝ)^2)^j ≤
        ∑ j ∈ Finset.range k, (((r : ℝ) * q) / (M : ℝ)^2)^j := by
      apply Finset.sum_le_sum
      intro j hj
      exact pow_le_pow_left₀ hratio hratio' j
    _ ≤ 2 := hgeom

/-- Split the moment's source-depth range into its zero level, the initial
levels `1` through `j+1`, and the remaining levels `j+2+s`. -/
theorem giraudin_moment_range_index_split {α : Type*} [AddCommMonoid α]
    (f : ℕ → α) (j k : ℕ) (hjk : j + 2 ≤ k) :
    (∑ i ∈ Finset.range k, f i) =
      f 0 + (∑ i ∈ Finset.range (j + 1), f (i + 1)) +
        ∑ s ∈ Finset.range (k - (j + 2)), f (j + 2 + s) := by
  have hhead : (∑ i ∈ Finset.range (j + 2), f i) =
      f 0 + ∑ i ∈ Finset.range (j + 1), f (i + 1) := by
    rw [show j + 2 = 1 + (j + 1) by omega, Finset.sum_range_add]
    simp only [Finset.sum_range_one]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    omega
  calc
    (∑ i ∈ Finset.range k, f i) =
        ∑ i ∈ Finset.range ((j + 2) + (k - (j + 2))), f i := by
      exact congrArg (fun n => ∑ i ∈ Finset.range n, f i)
        (Nat.add_sub_of_le hjk).symm
    _ = (∑ i ∈ Finset.range (j + 2), f i) +
        ∑ s ∈ Finset.range (k - (j + 2)), f (j + 2 + s) := by
      rw [Finset.sum_range_add]
    _ = _ := by rw [hhead]

/-- The mixed tail at depth `j + 2 + s` has exactly the reciprocal-prime
exponent used by the source's finite arithmetic tail. This records the index
shift explicitly when transferring the actual joint-tail estimate to the
arithmetic divisor-moment sum. -/
theorem giraudin_mixed_tail_weight_index_identity (r q M j s : ℕ) :
    ((q : ℝ) / (M : ℝ)^2)^j * (r : ℝ)^(j + 2 + s) *
        (1 / (r : ℝ))^(2 * ((j + 2 + s) - j - 1)) =
      ((q : ℝ) / (M : ℝ)^2)^j *
        ((r : ℝ)^(j + 2 + s) * (1 / (r : ℝ))^(2 * (s + 1))) := by
  have hindex : (j + 2 + s) - j - 1 = s + 1 := by omega
  rw [hindex]
  ring

/-- For one auxiliary depth, the actual mixed-tail weights over all 1261
source levels are bounded by the initial and reciprocal-prime sums in the
source's divisor-moment estimate. -/
theorem giraudin_actual_tail_inner_sum_bound (r q M j : ℕ) (hj : j < 1260)
    (hr : 0 < r) :
    (∑ i ∈ Finset.range 1261,
      (r : ℝ)^i * ((q : ℝ) / (M : ℝ)^2)^j *
        (1 / (r : ℝ))^(2 * (i - j - 1))) ≤
      ((q : ℝ) / (M : ℝ)^2)^j *
        (1 + (∑ i ∈ Finset.range (j + 1), (r : ℝ)^(i + 1)) +
          ∑ s ∈ Finset.range 1260,
            (r : ℝ)^(j + 2 + s) * (1 / (r : ℝ))^(2 * (s + 1))) := by
  let a : ℝ := ((q : ℝ) / (M : ℝ)^2)^j
  let f : ℕ → ℝ := fun i => (r : ℝ)^i * a *
    (1 / (r : ℝ))^(2 * (i - j - 1))
  have hsplit := giraudin_moment_range_index_split f j 1261 (by omega)
  have hzero : f 0 = a := by
    simp [f]
  have hinitial : ∀ i < j + 1, f (i + 1) = a * (r : ℝ)^(i + 1) := by
    intro i hi
    have hexp : (i + 1) - j - 1 = 0 := by omega
    simp [f, hexp, mul_comm]
  have htailCount : 1261 - (j + 2) ≤ 1260 := by omega
  have hqreal : 0 ≤ (q : ℝ) := by exact_mod_cast Nat.zero_le q
  have ha : 0 ≤ a := pow_nonneg
    (div_nonneg hqreal (sq_nonneg (M : ℝ))) j
  have htail :
      (∑ s ∈ Finset.range (1261 - (j + 2)), f (j + 2 + s)) ≤
        a * ∑ s ∈ Finset.range 1260,
          (r : ℝ)^(j + 2 + s) * (1 / (r : ℝ))^(2 * (s + 1)) := by
    have heq : ∀ s, f (j + 2 + s) = a *
        ((r : ℝ)^(j + 2 + s) * (1 / (r : ℝ))^(2 * (s + 1))) := by
      intro s
      have hindex : (j + 2 + s) - j - 1 = s + 1 := by omega
      change (r : ℝ)^(j + 2 + s) * a *
        (1 / (r : ℝ))^(2 * ((j + 2 + s) - j - 1)) = _
      rw [hindex]
      ring
    calc
      _ = a * ∑ s ∈ Finset.range (1261 - (j + 2)),
          (r : ℝ)^(j + 2 + s) * (1 / (r : ℝ))^(2 * (s + 1)) := by
        simp_rw [heq]
        rw [Finset.mul_sum]
      _ ≤ a * ∑ s ∈ Finset.range 1260,
          (r : ℝ)^(j + 2 + s) * (1 / (r : ℝ))^(2 * (s + 1)) := by
        apply mul_le_mul_of_nonneg_left _ ha
        rw [show 1260 = (1261 - (j + 2)) + (1260 - (1261 - (j + 2))) by omega,
          Finset.sum_range_add]
        simp only [le_add_iff_nonneg_right]
        apply Finset.sum_nonneg
        intro s hs
        positivity
  have hinitial' :
      (∑ i ∈ Finset.range (j + 1), f (i + 1)) ≤
        a * ∑ i ∈ Finset.range (j + 1), (r : ℝ)^(i + 1) := by
    calc
      _ = ∑ i ∈ Finset.range (j + 1), a * (r : ℝ)^(i + 1) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact hinitial i (Finset.mem_range.mp hi)
      _ = a * ∑ i ∈ Finset.range (j + 1), (r : ℝ)^(i + 1) := by
        rw [← Finset.mul_sum]
      _ ≤ a * ∑ i ∈ Finset.range (j + 1), (r : ℝ)^(i + 1) := le_rfl
  rw [hsplit, hzero]
  calc
    a + (∑ i ∈ Finset.range (j + 1), f (i + 1)) +
        (∑ s ∈ Finset.range (1261 - (j + 2)), f (j + 2 + s)) ≤
      a + a * ∑ i ∈ Finset.range (j + 1), (r : ℝ)^(i + 1) +
        a * ∑ s ∈ Finset.range 1260,
          (r : ℝ)^(j + 2 + s) * (1 / (r : ℝ))^(2 * (s + 1)) := by
      linarith
    _ = a * (1 + (∑ i ∈ Finset.range (j + 1), (r : ℝ)^(i + 1)) +
        ∑ s ∈ Finset.range 1260,
          (r : ℝ)^(j + 2 + s) * (1 / (r : ℝ))^(2 * (s + 1))) := by ring

/-- Combining the fixed-depth actual-tail estimate over all 1260 auxiliary
levels gives the exact arithmetic expression bounded by the source's
`2 + 6r` estimate. -/
theorem giraudin_actual_tail_double_sum_bound (r q M : ℕ)
    (hr : 2 ≤ r) (hM : 0 < M)
    (hgeom : ∑ j ∈ Finset.range 1260,
      (((r : ℝ) * q) / (M : ℝ)^2)^j ≤ 2) :
    (∑ j ∈ Finset.range 1260,
      ∑ i ∈ Finset.range 1261,
        (r : ℝ)^i * ((q : ℝ) / (M : ℝ)^2)^j *
          (1 / (r : ℝ))^(2 * (i - j - 1))) ≤
      2 + 6 * (r : ℝ) := by
  have hrpos : 0 < r := by omega
  have hsum :
      (∑ j ∈ Finset.range 1260,
        ∑ i ∈ Finset.range 1261,
          (r : ℝ)^i * ((q : ℝ) / (M : ℝ)^2)^j *
            (1 / (r : ℝ))^(2 * (i - j - 1))) ≤
        ∑ j ∈ Finset.range 1260,
          ((q : ℝ) / (M : ℝ)^2)^j *
            (1 + (∑ i ∈ Finset.range (j + 1), (r : ℝ)^(i + 1)) +
              ∑ s ∈ Finset.range 1260,
                (r : ℝ)^(j + 2 + s) * (1 / (r : ℝ))^(2 * (s + 1))) := by
    apply Finset.sum_le_sum
    intro j hj
    exact giraudin_actual_tail_inner_sum_bound r q M j
      (Finset.mem_range.mp hj) hrpos
  have hbase := giraudin_moment_initial_series_bound r q M 1260 hr hM hgeom
  have hqnonneg : 0 ≤ (q : ℝ) := by exact_mod_cast Nat.zero_le q
  have hMnonneg : 0 ≤ (M : ℝ) := by positivity
  have hratio_nonneg : 0 ≤ (q : ℝ) / (M : ℝ)^2 :=
    div_nonneg hqnonneg (sq_nonneg (M : ℝ))
  have hfinite :
      (∑ j ∈ Finset.range 1260, ((q : ℝ) / (M : ℝ)^2)^j *
        ((∑ i ∈ Finset.range (j + 1), (r : ℝ)^(i + 1)) +
          ∑ s ∈ Finset.range 1260,
            (r : ℝ)^(j + 2 + s) * (1 / (r : ℝ))^(2 * (s + 1)))) ≤
        6 * (r : ℝ) := by
    have hterm : ∀ j ∈ Finset.range 1260,
        ((q : ℝ) / (M : ℝ)^2)^j *
          ((∑ i ∈ Finset.range (j + 1), (r : ℝ)^(i + 1)) +
            ∑ s ∈ Finset.range 1260,
              (r : ℝ)^(j + 2 + s) * (1 / (r : ℝ))^(2 * (s + 1))) ≤
          3 * (r : ℝ) * (((r : ℝ) * q) / (M : ℝ)^2)^j := by
      intro j hj
      have hi := giraudin_moment_inner_sum_le r j 1260 hr
      have hfactor := giraudin_moment_weight_identity
        (r : ℝ) (q : ℝ) (M : ℝ) j
      calc
        _ ≤ ((q : ℝ) / (M : ℝ)^2)^j * (3 * (r : ℝ)^(j + 1)) :=
          mul_le_mul_of_nonneg_left hi (pow_nonneg hratio_nonneg j)
        _ = 3 * (((q : ℝ) / (M : ℝ)^2)^j * (r : ℝ)^(j + 1)) := by ring
        _ = 3 * (r : ℝ) * (((r : ℝ) * q) / (M : ℝ)^2)^j := by
          rw [hfactor]
          ring
    calc
      _ ≤ ∑ j ∈ Finset.range 1260,
          3 * (r : ℝ) * (((r : ℝ) * q) / (M : ℝ)^2)^j := by
        apply Finset.sum_le_sum
        intro j hj
        exact hterm j hj
      _ = 3 * (r : ℝ) *
          ∑ j ∈ Finset.range 1260, (((r : ℝ) * q) / (M : ℝ)^2)^j := by
        rw [Finset.mul_sum]
      _ ≤ 6 * (r : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hgeom
          (by positivity : 0 ≤ 3 * (r : ℝ))
        nlinarith
  have hrewrite :
      (∑ j ∈ Finset.range 1260,
        ((q : ℝ) / (M : ℝ)^2)^j *
          (1 + (∑ i ∈ Finset.range (j + 1), (r : ℝ)^(i + 1)) +
            ∑ s ∈ Finset.range 1260,
              (r : ℝ)^(j + 2 + s) * (1 / (r : ℝ))^(2 * (s + 1)))) =
      (∑ j ∈ Finset.range 1260, ((q : ℝ) / (M : ℝ)^2)^j) +
        ∑ j ∈ Finset.range 1260, ((q : ℝ) / (M : ℝ)^2)^j *
          ((∑ i ∈ Finset.range (j + 1), (r : ℝ)^(i + 1)) +
            ∑ s ∈ Finset.range 1260,
              (r : ℝ)^(j + 2 + s) * (1 / (r : ℝ))^(2 * (s + 1))) := by
    let a : ℕ → ℝ := fun j => ((q : ℝ) / (M : ℝ)^2)^j
    let X : ℕ → ℝ := fun j =>
      ∑ i ∈ Finset.range (j + 1), (r : ℝ)^(i + 1)
    let Y : ℕ → ℝ := fun j =>
      ∑ s ∈ Finset.range 1260,
        (r : ℝ)^(j + 2 + s) * (1 / (r : ℝ))^(2 * (s + 1))
    change (∑ j ∈ Finset.range 1260, a j * (1 + X j + Y j)) =
      (∑ j ∈ Finset.range 1260, a j) +
        ∑ j ∈ Finset.range 1260, a j * (X j + Y j)
    calc
      _ = ∑ j ∈ Finset.range 1260,
          (a j + (a j * X j + a j * Y j)) := by
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = (∑ j ∈ Finset.range 1260, a j) +
          ∑ j ∈ Finset.range 1260, (a j * X j + a j * Y j) :=
        Finset.sum_add_distrib
      _ = _ := by
        have hsum :
            (∑ j ∈ Finset.range 1260, (a j * X j + a j * Y j)) =
              ∑ j ∈ Finset.range 1260, a j * (X j + Y j) := by
          apply Finset.sum_congr rfl
          intro j hj
          ring
        exact congrArg (fun z => (∑ j ∈ Finset.range 1260, a j) + z) hsum
  calc
    _ ≤ ∑ j ∈ Finset.range 1260,
        ((q : ℝ) / (M : ℝ)^2)^j *
          (1 + (∑ i ∈ Finset.range (j + 1), (r : ℝ)^(i + 1)) +
            ∑ s ∈ Finset.range 1260,
              (r : ℝ)^(j + 2 + s) * (1 / (r : ℝ))^(2 * (s + 1))) := hsum
    _ = _ := hrewrite
    _ ≤ 2 + 6 * (r : ℝ) := add_le_add hbase hfinite

/-- The finite `j`-sum in the divisor-moment argument is at most `6r`
whenever the source geometric ratio has partial sums bounded by two. -/
theorem giraudin_moment_finite_series_bound (r q M : ℕ) (k n : ℕ)
    (hr : 2 ≤ r) (hM : 0 < M)
    (hgeom : ∑ j ∈ Finset.range k,
      (((r : ℝ) * q) / (M : ℝ)^2) ^ j ≤ 2) :
    ∑ j ∈ Finset.range k, ((q : ℝ) / (M : ℝ)^2) ^ j *
      ((∑ i ∈ Finset.range (j + 1), (r : ℝ) ^ (i + 1)) +
        ∑ s ∈ Finset.range n,
          (r : ℝ) ^ (j + 2 + s) * (1 / (r : ℝ)) ^ (2 * (s + 1))) ≤
      6 * (r : ℝ) := by
  have hrR : 0 ≤ (r : ℝ) := by positivity
  have hterm : ∀ j ∈ Finset.range k,
      ((q : ℝ) / (M : ℝ)^2) ^ j *
        ((∑ i ∈ Finset.range (j + 1), (r : ℝ) ^ (i + 1)) +
          ∑ s ∈ Finset.range n,
            (r : ℝ) ^ (j + 2 + s) * (1 / (r : ℝ)) ^ (2 * (s + 1))) ≤
      3 * (r : ℝ) * (((r : ℝ) * q) / (M : ℝ)^2) ^ j := by
    intro j hj
    have hi := giraudin_moment_inner_sum_le r j n hr
    have hfactor := giraudin_moment_weight_identity (r : ℝ) (q : ℝ) (M : ℝ) j
    calc
      _ ≤ ((q : ℝ) / (M : ℝ)^2)^j * (3 * (r : ℝ)^(j+1)) :=
        mul_le_mul_of_nonneg_left hi (by positivity)
      _ = 3 * (r : ℝ) * (((r : ℝ) * q) / (M : ℝ)^2)^j := by
        calc
          _ = 3 * (((q : ℝ) / (M : ℝ)^2)^j * (r : ℝ)^(j+1)) := by ring
          _ = 3 * (r : ℝ) * (((r : ℝ) * q) / (M : ℝ)^2)^j := by rw [hfactor]; ring
  calc
    _ ≤ ∑ j ∈ Finset.range k,
        3 * (r : ℝ) * (((r : ℝ) * q) / (M : ℝ)^2)^j := by
      apply Finset.sum_le_sum
      intro j hj
      exact hterm j hj
    _ = 3 * (r : ℝ) *
        ∑ j ∈ Finset.range k, (((r : ℝ) * q) / (M : ℝ)^2)^j := by
      rw [Finset.mul_sum]
    _ ≤ 6 * (r : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hgeom (by positivity : 0 ≤ 3 * (r : ℝ))
      nlinarith

/-- The finite arithmetic contribution to the source's conditional divisor
moment is bounded by `2 + 6r`; only the probabilistic joint-tail estimate is
needed to apply this bound to the random variable. -/
theorem giraudin_moment_finite_arithmetic_bound (r q M k n : ℕ)
    (hr : 2 ≤ r) (hM : 0 < M)
    (hgeom : ∑ j ∈ Finset.range k,
      (((r : ℝ) * q) / (M : ℝ)^2) ^ j ≤ 2) :
    (∑ j ∈ Finset.range k, ((q : ℝ) / (M : ℝ)^2) ^ j) +
      ∑ j ∈ Finset.range k, ((q : ℝ) / (M : ℝ)^2) ^ j *
        ((∑ i ∈ Finset.range (j + 1), (r : ℝ) ^ (i + 1)) +
          ∑ s ∈ Finset.range n,
            (r : ℝ) ^ (j + 2 + s) * (1 / (r : ℝ)) ^ (2 * (s + 1))) ≤
      2 + 6 * (r : ℝ) := by
  have hbase := giraudin_moment_initial_series_bound r q M k hr hM hgeom
  have htail := giraudin_moment_finite_series_bound r q M k n hr hM hgeom
  linarith

/-- The finite divisor-moment arithmetic bound instantiated at the exact
Giraudin row width and Bertrand interval for the auxiliary prime. This removes
the abstract geometric-series hypothesis from the deterministic part of the
moment estimate. -/
theorem giraudin_actual_parameter_moment_arithmetic_bound (r q n : ℕ)
    (hr : 2 ≤ r) (hlo : giraudinPrimeSearchBound r < q)
    (hhi : q ≤ 2 * giraudinPrimeSearchBound r) :
    (∑ j ∈ Finset.range 1260,
        ((q : ℝ) / (giraudinRowWidth r : ℝ)^2)^j) +
      ∑ j ∈ Finset.range 1260,
        ((q : ℝ) / (giraudinRowWidth r : ℝ)^2)^j *
          ((∑ i ∈ Finset.range (j + 1), (r : ℝ)^(i + 1)) +
            ∑ s ∈ Finset.range n,
              (r : ℝ)^(j + 2 + s) * (1 / (r : ℝ))^(2 * (s + 1))) ≤
      2 + 6 * (r : ℝ) := by
  exact giraudin_moment_finite_arithmetic_bound r q (giraudinRowWidth r)
    1260 n hr (by
      dsimp [giraudinRowWidth]
      positivity) (giraudin_theta_geometric_sum r q 1260 (by omega) hlo hhi)

/-- Choosing the auxiliary prime by Bertrand makes the deterministic
composite-modulus exclusion hold simultaneously for every independent choice
of row-three digits, for any fixed triple of distinct labels. -/
theorem exists_giraudin_composite_excluding_samples (p : ℕ)
    [Fact p.Prime] (hp : 5 ≤ p) (x : Fin 3 → GaloisField p 3)
    (h01 : x 0 ≠ x 1) (h02 : x 0 ≠ x 2) (h12 : x 1 ≠ x 2) :
    ∃ q, Nat.Prime q ∧ ∀ u : GiraudinDigitSample (giraudinRowWidth p),
      ((p : ℤ) * q) ^ 1259 < 2 * |(integerDigitEvaluationMatrix 1260
        ((p : ℤ) * q) (giraudinSampleDigits x u)).det| := by
  have hp0 : 0 < p := (Fact.out : Nat.Prime p).pos
  obtain ⟨q, hq, hlo, hhi, hwidth⟩ :=
    exists_giraudin_auxiliary_prime p hp0
  have hQ : 600 * (1260 : ℤ)^2 * (p : ℤ)^2 *
      (giraudinRowWidth p : ℤ) < (q : ℤ) := by
    have h := hlo
    simp [giraudinPrimeSearchBound] at h
    exact_mod_cast h
  have hM : 1 ≤ giraudinRowWidth p := by
    have hpM : 0 < giraudinRowWidth p := by
      dsimp [giraudinRowWidth]
      positivity
    omega
  refine ⟨q, hq, ?_⟩
  intro u
  exact exclude_giraudinSampleDigits hp x h01 h02 h12 u (q : ℤ) hM hQ

/-- The construction parameters can be chosen with an arbitrarily large
source prime `r > 18`, together with its auxiliary prime `B₂`. -/
theorem exists_large_giraudin_prime_pair (R : ℕ) :
    ∃ r q, Nat.Prime r ∧ R ≤ r ∧ 18 < r ∧ Nat.Prime q ∧
      giraudinPrimeSearchBound r < q ∧ q ≤ 2 * giraudinPrimeSearchBound r ∧
      r * giraudinRowWidth r < q := by
  obtain ⟨r, hR, hr⟩ := Nat.exists_infinite_primes (max R 19)
  have hrpos : 0 < r := hr.pos
  obtain ⟨q, hq, hlo, hhi, hwidth⟩ := exists_giraudin_auxiliary_prime r hrpos
  refine ⟨r, q, hr, ?_, ?_, hq, hlo, hhi, hwidth⟩
  · exact le_trans (le_max_left _ _) hR
  · exact lt_of_lt_of_le (by decide : 18 < 19) (le_trans (le_max_right _ _) hR)

/-- A single parameter choice simultaneously supplies the source prime, the
Bertrand auxiliary prime, and the finite arithmetic divisor-moment bound used
later in the construction. -/
theorem exists_large_giraudin_pair_with_moment_bound (R n : ℕ) :
    ∃ r q, Nat.Prime r ∧ R ≤ r ∧ 18 < r ∧ Nat.Prime q ∧
      giraudinPrimeSearchBound r < q ∧
      q ≤ 2 * giraudinPrimeSearchBound r ∧
      r * giraudinRowWidth r < q ∧
      (∑ j ∈ Finset.range 1260,
          ((q : ℝ) / (giraudinRowWidth r : ℝ)^2)^j) +
        ∑ j ∈ Finset.range 1260,
          ((q : ℝ) / (giraudinRowWidth r : ℝ)^2)^j *
            ((∑ i ∈ Finset.range (j + 1), (r : ℝ)^(i + 1)) +
              ∑ s ∈ Finset.range n,
                (r : ℝ)^(j + 2 + s) * (1 / (r : ℝ))^(2 * (s + 1))) ≤
        2 + 6 * (r : ℝ) := by
  obtain ⟨r, q, hr, hR, hr18, hq, hlo, hhi, hwidth⟩ :=
    exists_large_giraudin_prime_pair R
  have hmoment := giraudin_actual_parameter_moment_arithmetic_bound
    r q n (by omega) hlo hhi
  exact ⟨r, q, hr, hR, hr18, hq, hlo, hhi, hwidth, hmoment⟩

end Heilbronn.Giraudin

#print axioms Heilbronn.Giraudin.giraudinPrimeSearchBound_eq
#print axioms Heilbronn.Giraudin.auxiliary_prime_rpow5_bounds
#print axioms Heilbronn.Giraudin.exists_giraudin_auxiliary_prime
#print axioms Heilbronn.Giraudin.giraudin_parameter_bounds
#print axioms Heilbronn.Giraudin.giraudin_theta_geometric_sum
#print axioms Heilbronn.Giraudin.giraudin_prime_initial_sum_le
#print axioms Heilbronn.Giraudin.giraudin_inverse_prime_geometric_sum
#print axioms Heilbronn.Giraudin.giraudin_inverse_prime_geometric_tail
#print axioms Heilbronn.Giraudin.giraudin_moment_inner_sum_le
#print axioms Heilbronn.Giraudin.giraudin_moment_weight_identity
#print axioms Heilbronn.Giraudin.giraudin_moment_range_index_split
#print axioms Heilbronn.Giraudin.giraudin_mixed_tail_weight_index_identity
#print axioms Heilbronn.Giraudin.giraudin_actual_tail_inner_sum_bound
#print axioms Heilbronn.Giraudin.giraudin_actual_tail_double_sum_bound
#print axioms Heilbronn.Giraudin.giraudin_moment_finite_series_bound
#print axioms Heilbronn.Giraudin.giraudin_moment_initial_series_bound
#print axioms Heilbronn.Giraudin.giraudin_moment_finite_arithmetic_bound
#print axioms Heilbronn.Giraudin.giraudin_actual_parameter_moment_arithmetic_bound
#print axioms Heilbronn.Giraudin.exists_giraudin_composite_excluding_samples
#print axioms Heilbronn.Giraudin.exists_large_giraudin_prime_pair
#print axioms Heilbronn.Giraudin.exists_large_giraudin_pair_with_moment_bound


