-- Prove2me | Definitions.hex_ea.hex_13.Def_RNotes_Foundation_JacobiWeightedCube
-- name    : RNotes_Foundation_JacobiWeightedCube
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T00:16:03.338561+00:00
-- url     : https://prove2.me/theorems/ea1314db-b4a1-56f9-afc9-a179e2338b9f
-- title:
--   Lost Notebook formalization support module Foundation.JacobiWeightedCube
-- statement:
--   Support module `RNotes.Foundation.JacobiWeightedCube` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 30 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.Foundation.JacobiWeightedCube of the rnote repository at 10f18208.

import Definitions.hex_73.hex_f5.Def_RNotes_Foundation_RamanujanThetaProduct
import Definitions.hex_3f.hex_77.Def_RNotes_Foundation_FiniteAnalyticQPochhammer
import Definitions.hex_8f.hex_50.Def_RNotes_PartII_Chapter04_Entry_4_2_1_Continuity
import Mathlib.Analysis.Normed.Group.Tannery

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Jacobi's weighted cubic series

Pair the two unilateral tails of the direct Jacobi triple product before
letting its auxiliary parameter approach one.  The resulting Laurent
polynomial has a Gaussian summable majorant, so dominated convergence gives
the cubic identity without differentiating the triple product.  Continuity
of the infinite products is imported from the established Euler-series API.
-/

open Filter Topology Finset
namespace RNotes.JacobiWeightedCube

/-- The nonnegative triangular exponent, also defined at the zero base. -/
def tri (m : ℕ) : ℕ := Nat.choose m 2 + m

/-- A finite geometric polynomial; no quotient or exceptional point is used. -/
noncomputable def geom (z : ℂ) (N : ℕ) : ℂ := ∑ k ∈ range N, z ^ k

/-- The paired Laurent polynomial, with exponents from `-m` through `m`. -/
noncomputable def laurent (m : ℕ) (z : ℂ) : ℂ :=
  geom z (m+1) + z⁻¹ * geom z⁻¹ m

/-- The paired triple-product term after removing the scalar `1-z`. -/
noncomputable def kernel (t z : ℂ) (m : ℕ) : ℂ :=
  (-1)^m * t^tri m * laurent m z

/-- The coefficient obtained by evaluating the Laurent polynomial at one. -/
noncomputable def cubeTerm (t : ℂ) (m : ℕ) : ℂ :=
  (-1)^m * t^tri m * (2*m+1 : ℕ)

/-- A Gaussian theta majorant absorbs both the linear weight and geometric
polynomial growth uniformly in the auxiliary parameter. -/
noncomputable def majorant (t : ℂ) (m : ℕ) : ℝ :=
  ‖thetaNatTerm (6*t) t m‖

/-- Finite telescoping, including the removable point `z=1`. -/
theorem geom_tel (z : ℂ) (N : ℕ) : (1-z)*geom z N = 1-z^N := by
  induction N with
  | zero => simp [geom]
  | succ N ih =>
    simp only [geom, sum_range_succ] at *
    rw [mul_add, ih, pow_succ]
    ring

@[simp] theorem laurent_one (m : ℕ) : laurent m 1 = (2*m+1 : ℕ) := by
  simp [laurent, geom]
  ring

/-- Reflection of the negative geometric tail gives the exact paired
numerator, without dividing by `1-z`. -/
theorem laurent_tel (m : ℕ) (z : ℂ) (hz : z ≠ 0) :
    (1-z)*laurent m z = z⁻¹^m-z^(m+1) := by
  have hi : (1-z)*z⁻¹ = -(1-z⁻¹) := by field_simp; ring
  rw [laurent, mul_add, ← mul_assoc, hi, neg_mul, geom_tel, geom_tel]
  ring

/-- The odd linear weight is dominated by a fixed exponential. -/
theorem weight_bound (m : ℕ) : (2*(m:ℝ)+1) ≤ 3^m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [pow_succ]
    push_cast
    nlinarith

/-- Uniform Laurent-polynomial estimate on `‖z‖≤2`, `‖z⁻¹‖≤1`. -/
theorem laurent_bound (m : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 2) (hi : ‖z⁻¹‖ ≤ 1) :
    ‖laurent m z‖ ≤ (2*(m:ℝ)+1)*2^m := by
  have hp : ‖geom z (m+1)‖ ≤ ((m:ℝ)+1)*2^m := by
    calc
      ‖geom z (m+1)‖ ≤ ∑ k ∈ range (m+1), ‖z^k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ range (m+1), (2:ℝ)^m := by
        apply sum_le_sum
        intro k hk
        rw [norm_pow]
        exact (pow_le_pow_left₀ (norm_nonneg _) hz k).trans
          (pow_le_pow_right₀ (by norm_num) (by simpa using mem_range.mp hk))
      _ = _ := by simp
  have hm : ‖geom z⁻¹ m‖ ≤ (m:ℝ) := by
    calc
      ‖geom z⁻¹ m‖ ≤ ∑ k ∈ range m, ‖z⁻¹^k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ range m, (1:ℝ) := by
        apply sum_le_sum
        intro k hk
        simpa only [norm_pow, one_pow] using
          pow_le_pow_left₀ (norm_nonneg _) hi k
      _ = _ := by simp
  have hm' : ‖z⁻¹*geom z⁻¹ m‖ ≤ (m:ℝ) := by
    rw [norm_mul]
    exact (mul_le_mul hi hm (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
  have htwo : (1:ℝ) ≤ 2^m := one_le_pow₀ (by norm_num)
  calc
    ‖laurent m z‖ ≤ ‖geom z (m+1)‖ + ‖z⁻¹*geom z⁻¹ m‖ := norm_add_le _ _
    _ ≤ ((m:ℝ)+1)*2^m + m := add_le_add hp hm'
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg m : (0:ℝ) ≤ m)]

/-- The exact theta normal form of the majorant. -/
theorem majorant_eq (t : ℂ) (m : ℕ) :
    majorant t m = 6^m * ‖t‖^tri m := by
  simp [majorant, thetaNatTerm, norm_pow, tri, mul_pow, pow_add]
  ring

/-- Pointwise domination by a summable Gaussian, uniform in `z`. -/
theorem kernel_bound (t z : ℂ) (m : ℕ) (hz : ‖z‖ ≤ 2) (hi : ‖z⁻¹‖ ≤ 1) :
    ‖kernel t z m‖ ≤ majorant t m := by
  have hw := weight_bound m
  have hl := laurent_bound m z hz hi
  rw [kernel, norm_mul, norm_mul, norm_pow, norm_pow]
  norm_num only [norm_neg, norm_one, one_pow, one_mul]
  rw [majorant_eq]
  calc
    ‖t‖^tri m * ‖laurent m z‖ ≤ ‖t‖^tri m * ((2*(m:ℝ)+1)*2^m) :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    _ ≤ ‖t‖^tri m * (3^m*2^m) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw (by positivity)) (by positivity)
    _ = 6^m*‖t‖^tri m := by rw [← mul_pow]; ring

/-- Gaussian convergence is inherited from the already proved unilateral
Ramanujan theta theorem, for arbitrary linear coefficient. -/
theorem summable_majorant (t : ℂ) (ht : ‖t‖ < 1) : Summable (majorant t) :=
  (summable_thetaNatTerm (6*t) t ht).norm

/-- Absolute summability of the paired kernel on the fixed annular arc. -/
theorem summable_kernel (t z : ℂ) (ht : ‖t‖ < 1)
    (hz : ‖z‖ ≤ 2) (hi : ‖z⁻¹‖ ≤ 1) : Summable (kernel t z) :=
  (summable_majorant t ht).of_norm_bounded (fun m => kernel_bound t z m hz hi)

/-- Absolute summability of the limiting weighted cubic coefficients. -/
theorem summable_cubeTerm (t : ℂ) (ht : ‖t‖ < 1) : Summable (cubeTerm t) := by
  convert summable_kernel t 1 ht (by norm_num) (by norm_num) using 1 <;> (try rfl)
  ext m
  simp [cubeTerm, kernel]

/-! ## Finite pairing and the exact product identity -/

/-- The positive and negative tails pair into the Laurent numerator.  All
powers of the base have natural exponents, including when the base is zero. -/
theorem theta_pair (t z : ℂ) (hz : z ≠ 0) (m : ℕ) :
    ramanujanThetaTerm (-(t/z)) (-z) (m:ℤ) +
      ramanujanThetaTerm (-(t/z)) (-z) (-((m:ℤ)+1)) =
        (1-z)*kernel t z m := by
  have hab : (-(t/z))*(-z) = t := by field_simp
  rw [show -((m:ℤ)+1) = -((m+1:ℕ):ℤ) by push_cast; rfl,
    ramanujanThetaTerm_natCast, ramanujanThetaTerm_neg_natCast, hab]
  simp only [thetaNatTerm]
  rw [neg_pow (t/z) m, neg_pow z (m+1)]
  simp only [div_pow, choose_two_succ, pow_succ (-1:ℂ)]
  rw [kernel, show (1-z)*((-1)^m*t^tri m*laurent m z) =
    (-1)^m*t^tri m*((1-z)*laurent m z) by ring, laurent_tel m z hz]
  simp only [tri, pow_add, pow_succ, div_eq_mul_inv, inv_pow]
  ring

/-- Summing the exact finite pairing factors out only the harmless scalar
`1-z`; no infinite product is canceled. -/
theorem theta_eq_kernel_sum (t z : ℂ) (ht : ‖t‖ < 1) (hz0 : z ≠ 0) :
    ramanujanTheta (-(t/z)) (-z) = (1-z)*∑' m, kernel t z m := by
  have hab : (-(t/z))*(-z) = t := by field_simp
  have hs := thetaSummable_of_norm_mul_lt_one (-(t/z)) (-z) (by simpa [hab] using ht)
  rw [ramanujanTheta, ← tsum_nat_add_neg_add_one hs]
  simp_rw [theta_pair t z hz0]
  rw [tsum_mul_left]

/-- The paired series equals the three shifted products away from the
removable auxiliary point.  The only cancellation is the scalar `1-z`. -/
theorem kernel_sum_eq_product (t z : ℂ) (ht : ‖t‖ < 1) (ht0 : t ≠ 0)
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    (∑' m, kernel t z m) =
      qPochhammerInfinity (z*t) t * qPochhammerInfinity (z⁻¹*t) t * eulerFunction t := by
  have hab : (-(t/z))*(-z) = t := by field_simp
  have hj := ramanujanTheta_eq_thetaProduct (-(t/z)) (-z)
    (neg_ne_zero.mpr (div_ne_zero ht0 hz0)) (neg_ne_zero.mpr hz0)
    (by simpa [hab] using ht)
  rw [theta_eq_kernel_sum t z ht hz0, ramanujanThetaProduct, hab] at hj
  simp only [neg_neg] at hj
  have hs := qPochhammerInfinity_eq_finite_mul_shift z t ht 1
  have hf : Upstream.finiteQPoch z t 1 = 1-z := by
    rw [show (1:ℕ) = 0+1 from rfl, Upstream.finiteQPoch_succ]
    simp
  rw [hf, pow_one] at hs
  rw [hs] at hj
  apply mul_left_cancel₀ (sub_ne_zero.mpr hz1.symm)
  convert hj using 1 <;> (try rfl)
  simp only [eulerFunction, div_eq_mul_inv, mul_comm (z⁻¹) t]
  ring

/-! ## A fixed approach to the removable point -/

/-- An exterior real approach stays in a fixed annulus and never equals one. -/
noncomputable def approach (l : ℕ) : ℂ := 1 + 1/((l:ℂ)+1)

private theorem approach_coe (l : ℕ) :
    approach l = ((1 + 1/((l:ℝ)+1) : ℝ):ℂ) := by
  simp [approach]

/-- The fixed approach has positive norm, at most two, and inverse norm at
most one; these bounds feed the common Gaussian majorant. -/
theorem approach_bounds (l : ℕ) :
    1 < ‖approach l‖ ∧ ‖approach l‖ ≤ 2 ∧ ‖(approach l)⁻¹‖ ≤ 1 := by
  have hp : (0:ℝ) < 1/((l:ℝ)+1) := by positivity
  have hle : (1:ℝ)/((l:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [(Nat.cast_nonneg l : (0:ℝ) ≤ l)])
  rw [approach_coe, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  constructor
  · linarith
  constructor
  · linarith
  · rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith)

/-- The auxiliary parameters converge to the removable point. -/
theorem approach_tendsto : Tendsto approach atTop (𝓝 1) := by
  change Tendsto (fun l : ℕ => 1 + 1/((l:ℂ)+1)) atTop (𝓝 1)
  simpa using
    ((tendsto_const_nhds (x := (1:ℂ))).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)))

/-- Finite Laurent polynomials are continuous at one. -/
theorem kernel_tendsto (t : ℂ) (m : ℕ) :
    Tendsto (fun l => kernel t (approach l) m) atTop (𝓝 (cubeTerm t m)) := by
  have hi := approach_tendsto.inv₀ (by norm_num : (1:ℂ) ≠ 0)
  have hp : Tendsto (fun l => geom (approach l) (m+1)) atTop (𝓝 (geom 1 (m+1))) := by
    exact tendsto_finset_sum _ (fun k hk => approach_tendsto.pow k)
  have hm : Tendsto (fun l => geom (approach l)⁻¹ m) atTop (𝓝 (geom 1 m)) := by
    first | exact (tendsto_finset_sum (range m) (fun k hk => hi.pow k))
          | (have hsimpa_aux := (tendsto_finset_sum (range m) (fun k hk => hi.pow k)); simp only [inv_one] at hsimpa_aux; exact hsimpa_aux)
          | (have hsimpa_aux := (tendsto_finset_sum (range m) (fun k hk => hi.pow k)); simp only [inv_one] at hsimpa_aux ⊢; exact hsimpa_aux)
          | (delta inv_one; simpa only [inv_one] using (tendsto_finset_sum (range m) (fun k hk => hi.pow k)))
          | simpa only [inv_one] using (tendsto_finset_sum (range m) (fun k hk => hi.pow k))
  have hh := (tendsto_const_nhds (x := (-1:ℂ)^m*t^tri m)).mul (hp.add (hi.mul hm))
  have hv : geom 1 (m+1) + 1*geom 1 m = (2*m+1:ℕ) := by
    simpa only [laurent, inv_one] using laurent_one m
  simpa only [inv_one, hv, kernel, laurent, cubeTerm] using hh

/-- Dominated convergence for the paired series. -/
theorem kernel_sum_tendsto (t : ℂ) (ht : ‖t‖ < 1) :
    Tendsto (fun l => ∑' m, kernel t (approach l) m) atTop (𝓝 (∑' m, cubeTerm t m)) := by
  apply tendsto_tsum_of_dominated_convergence (summable_majorant t ht) (kernel_tendsto t)
  exact Eventually.of_forall (fun l m =>
    kernel_bound t (approach l) m (approach_bounds l).2.1 (approach_bounds l).2.2)

/-- Continuity of the established infinite-product representation identifies
the same limit as the cube of Euler's product. -/
theorem product_tendsto (t : ℂ) (ht : ‖t‖ < 1) :
    Tendsto (fun l => qPochhammerInfinity (approach l*t) t *
      qPochhammerInfinity ((approach l)⁻¹*t) t * eulerFunction t)
      atTop (𝓝 (eulerFunction t ^ 3)) := by
  have hc := PartII.Chapter04.Entry_4_2_1.continuous_aqPochhammerInfinity t ht
  have h1 := (hc.tendsto (1:ℂ)).comp approach_tendsto
  have hi : Tendsto (fun l => (approach l)⁻¹) atTop (𝓝 (1:ℂ)) := by
    simpa only [inv_one] using approach_tendsto.inv₀ (by norm_num : (1:ℂ) ≠ 0)
  have h2 := (hc.tendsto (1:ℂ)).comp hi
  convert (h1.mul h2).mul_const (eulerFunction t) using 1 <;> (try rfl)
  simp only [one_mul, eulerFunction]
  ring

/-- Jacobi's cubic identity on the nonzero open disk follows by uniqueness
of limits after the finite Laurent pairing. -/
theorem cube_identity_of_ne_zero (t : ℂ) (ht : ‖t‖ < 1) (ht0 : t ≠ 0) :
    eulerFunction t ^ 3 = ∑' m, cubeTerm t m := by
  have he : (fun l => ∑' m, kernel t (approach l) m) =
      (fun l => qPochhammerInfinity (approach l*t) t *
        qPochhammerInfinity ((approach l)⁻¹*t) t * eulerFunction t) := by
    funext l
    have hb := (approach_bounds l).1
    apply kernel_sum_eq_product t (approach l) ht ht0
    · intro h; norm_num [h] at hb
    · intro h; norm_num [h] at hb
  have hl := kernel_sum_tendsto t ht
  rw [he] at hl
  exact tendsto_nhds_unique (product_tendsto t ht) hl

/-- At the zero base only index zero survives; this is kept explicit so
no analytic normalization excludes the origin. -/
theorem cube_identity_zero : eulerFunction 0 ^ 3 = ∑' m, cubeTerm 0 m := by
  rw [tsum_eq_single 0]
  · simp [cubeTerm, tri]
  · intro m hm
    have ht : tri m ≠ 0 := by unfold tri; omega
    simp [cubeTerm, zero_pow ht]

/-- The weighted cubic identity, including the zero base and natural
triangular powers.  This is the producer used by the five-dissection. -/
theorem eulerFunction_cube_unilateral (t : ℂ) (ht : ‖t‖ < 1) :
    eulerFunction t ^ 3 = ∑' m : ℕ, (-1:ℂ)^m * (2*m+1:ℕ) * t^(m*(m+1)/2) := by
  have h : eulerFunction t ^ 3 = ∑' m, cubeTerm t m := by
    by_cases hz : t = 0
    · simpa [hz] using cube_identity_zero
    · exact cube_identity_of_ne_zero t ht hz
  rw [h]
  apply tsum_congr
  intro m
  rw [forward_triangular_eq_choose_add]
  simp only [cubeTerm, tri]
  ring

/-- Absolute summability accompanies the exact conventional presentation
of the cubic formula, so later residue reindexing is justified. -/
theorem summable_eulerFunction_cube_terms (t : ℂ) (ht : ‖t‖ < 1) :
    Summable (fun m : ℕ => (-1:ℂ)^m * (2*m+1:ℕ) * t^(m*(m+1)/2)) := by
  apply (summable_cubeTerm t ht).congr
  intro m
  rw [forward_triangular_eq_choose_add]
  simp only [cubeTerm, tri]
  ring

end RNotes.JacobiWeightedCube


