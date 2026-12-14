-- Prove2me | solution 2 for OAI.PiExponent.DeterminantContradiction.eventual_fixed_minor_arithmetic_lower_bound_fixed_height_core_scaled_denominator_certificate
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:27:58.314223+00:00
-- url     : https://prove2.me/submissions/cfe82560-281e-4bcc-9785-a7cc3677b637

import Definitions.hex_84.hex_63.Def_OAI_PiExponent_TruncatedPolynomialJets
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Algebra.Polynomial.Lifts

open OAI.PiExponent OAI.PiExponent.DeterminantContradiction OAI.PiExponent.FormalInterpolation
open Filter Topology
open scoped BigOperators

namespace P2M_3cf1611f

open MvPolynomial in
theorem prod_C_add_X_pow_eq {R : Type*} [CommRing R] {m : ℕ} (c : Fin m → R) (a : Fin m → ℕ) :
    (∏ i, (C (c i) + X i) ^ (a i) : MvPolynomial (Fin m) R) =
      ∑ κ ∈ Fintype.piFinset (fun i => Finset.range (a i + 1)),
        monomial (Finsupp.equivFunOnFinite.symm κ)
          (∏ i, ((a i).choose (κ i) : R) * c i ^ (a i - κ i)) := by
  have h1 : ∀ i, (C (c i) + X i) ^ (a i) = ∑ k ∈ Finset.range (a i + 1),
      (X i ^ k * C (((a i).choose k : R) * c i ^ (a i - k)) : MvPolynomial (Fin m) R) := by
    intro i
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [map_mul, map_pow, map_natCast]
    ring
  simp_rw [h1]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  rw [Finset.prod_mul_distrib, ← map_prod, mul_comm]
  simp

open MvPolynomial in
theorem coeff_prod_C_add_X_pow {R : Type*} [CommRing R] {m : ℕ} (c : Fin m → R)
    (a b : Fin m → ℕ) :
    (∏ i, (C (c i) + X i) ^ (a i) : MvPolynomial (Fin m) R).coeff
        (Finsupp.equivFunOnFinite.symm b) =
      ∏ i, ((a i).choose (b i) : R) * c i ^ (a i - b i) := by
  rw [prod_C_add_X_pow_eq, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  simp_rw [(Finsupp.equivFunOnFinite.symm.injective).eq_iff]
  rw [Finset.sum_ite_eq']
  split_ifs with hb
  · rfl
  · simp only [Fintype.mem_piFinset, Finset.mem_range, not_forall, not_lt] at hb
    obtain ⟨i, hi⟩ := hb
    refine (Finset.prod_eq_zero (Finset.mem_univ i) ?_).symm
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem entry_eq {m : ℕ} (r : Fin m → ℂ) (G : Fin m → Polynomial ℂ) (j s : ℕ)
    (b : Fin m → ℕ) (h : ℕ) (a : Fin m → ℕ) :
    InterpolationMatrix.entry r G j s b h a =
      ((1 + Polynomial.X) ^ h * ∏ i, (((a i).choose (b i) : Polynomial ℂ) *
        (Polynomial.C ((j : ℂ) * r i) + G i) ^ (a i - b i))).coeff s := by
  unfold InterpolationMatrix.entry InterpolationMatrix.monomialImage
    InterpolationMatrix.exponentVector
  rw [MvPolynomial.coeff_C_mul, coeff_prod_C_add_X_pow]

theorem entry_eq_zero {m : ℕ} (r : Fin m → ℂ) (G : Fin m → Polynomial ℂ) (j s : ℕ)
    (b : Fin m → ℕ) (h : ℕ) (a : Fin m → ℕ) (i : Fin m) (hi : a i < b i) :
    InterpolationMatrix.entry r G j s b h a = 0 := by
  rw [entry_eq, Finset.prod_eq_zero (Finset.mem_univ i)]
  · simp
  · rw [Nat.choose_eq_zero_of_lt hi]; simp

theorem lcm_mul_truncatedLog_mem (T : ℕ) (z : ℤ) :
    Polynomial.C ((z : ℂ) * (Nat.lcmUpto T : ℂ)) * InterpolationMatrix.truncatedLog T ∈
      Polynomial.lifts GaussianInt.toComplex := by
  rw [Polynomial.lifts_iff_coeff_lifts]
  intro n
  rw [Polynomial.coeff_C_mul, InterpolationMatrix.truncatedLog, PowerSeries.coeff_trunc,
    PowerSeries.coeff_log]
  split_ifs with h1 h2
  · exact ⟨0, by simp⟩
  · have hdvd : n ∣ Nat.lcmUpto T :=
      Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    obtain ⟨k, hk⟩ := hdvd
    refine ⟨((z * k * (-1) ^ (n + 1) : ℤ) : GaussianInt), ?_⟩
    have hn : (n : ℂ) ≠ 0 := by exact_mod_cast h2
    simp only [map_intCast, hk]
    rw [show (algebraMap ℚ ℂ) ((-1) ^ (n + 1) / (n : ℚ)) = (-1) ^ (n + 1) / (n : ℂ) by simp]
    push_cast
    field_simp
  · exact ⟨0, by simp⟩

theorem det_mem_range {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ)
    (hM : ∀ i j, M i j ∈ Set.range GaussianInt.toComplex) :
    M.det ∈ Set.range GaussianInt.toComplex := by
  choose M₀ hM₀ using hM
  refine ⟨(Matrix.of M₀).det, ?_⟩
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [RingHom.mapMatrix_apply, hM₀]


theorem prod_C_mul_aux {ι : Type*} [Fintype ι] (P : Polynomial ℂ) (c : ι → ℂ)
    (Z : ι → Polynomial ℂ) :
    P * ∏ i, (Polynomial.C (c i) * Z i) = Polynomial.C (∏ i, c i) * (P * ∏ i, Z i) := by
  rw [Finset.prod_mul_distrib, map_prod]
  ring

theorem scaled_poly_mem {m : ℕ} (p : Fin m → ℤ) (q : Fin m → ℕ) (hq : ∀ i, q i ≠ 0)
    (T : Fin m → ℕ) (A : Fin m → ℕ) (j h : ℕ) (a b : Fin m → ℕ) (ha : ∀ i, a i - b i ≤ A i) :
    Polynomial.C (((∏ i, (Nat.lcmUpto (T i)) ^ (A i) : ℕ) : ℂ) *
        ∏ i, ((q i : ℂ)) ^ (a i - b i)) *
      ((1 + Polynomial.X) ^ h * ∏ i, (((a i).choose (b i) : Polynomial ℂ) *
        (Polynomial.C ((j : ℂ) * MatrixArithmetic.rationalCenters p q i) +
          InterpolationMatrix.truncatedLog (T i)) ^ (a i - b i)))
      ∈ Polynomial.lifts GaussianInt.toComplex := by
  have hper : ∀ i, Polynomial.C ((Nat.lcmUpto (T i) : ℂ) ^ (A i - (a i - b i))) *
      ((a i).choose (b i) : Polynomial ℂ) *
      (Polynomial.C ((q i : ℂ) * Nat.lcmUpto (T i)) *
        (Polynomial.C ((j : ℂ) * MatrixArithmetic.rationalCenters p q i) +
          InterpolationMatrix.truncatedLog (T i))) ^ (a i - b i) =
      Polynomial.C ((Nat.lcmUpto (T i) : ℂ) ^ (A i) * (q i : ℂ) ^ (a i - b i)) *
        (((a i).choose (b i) : Polynomial ℂ) *
        (Polynomial.C ((j : ℂ) * MatrixArithmetic.rationalCenters p q i) +
          InterpolationMatrix.truncatedLog (T i)) ^ (a i - b i)) := by
    intro i
    have hpow : (Nat.lcmUpto (T i) : ℂ) ^ (A i) =
        (Nat.lcmUpto (T i) : ℂ) ^ (A i - (a i - b i)) * (Nat.lcmUpto (T i) : ℂ) ^ (a i - b i) := by
      rw [← pow_add, Nat.sub_add_cancel (ha i)]
    rw [hpow]
    simp only [map_mul, map_pow, mul_pow]
    ring
  have key : Polynomial.C (((∏ i, (Nat.lcmUpto (T i)) ^ (A i) : ℕ) : ℂ) *
        ∏ i, ((q i : ℂ)) ^ (a i - b i)) *
      ((1 + Polynomial.X) ^ h * ∏ i, (((a i).choose (b i) : Polynomial ℂ) *
        (Polynomial.C ((j : ℂ) * MatrixArithmetic.rationalCenters p q i) +
          InterpolationMatrix.truncatedLog (T i)) ^ (a i - b i))) =
      (1 + Polynomial.X) ^ h * ∏ i, (Polynomial.C ((Nat.lcmUpto (T i) : ℂ) ^ (A i - (a i - b i))) *
      ((a i).choose (b i) : Polynomial ℂ) *
      (Polynomial.C ((q i : ℂ) * Nat.lcmUpto (T i)) *
        (Polynomial.C ((j : ℂ) * MatrixArithmetic.rationalCenters p q i) +
          InterpolationMatrix.truncatedLog (T i))) ^ (a i - b i)) := by
    rw [Finset.prod_congr rfl (fun i _ => hper i)]
    rw [prod_C_mul_aux]
    congr 2
    push_cast
    rw [Finset.prod_mul_distrib]
  rw [key]
  refine Subsemiring.mul_mem _ (Subsemiring.pow_mem _ ?_ _)
    (Subsemiring.prod_mem _ fun i _ => ?_)
  · exact Subsemiring.add_mem _ (Subsemiring.one_mem _) (Polynomial.X_mem_lifts _)
  · refine Subsemiring.mul_mem _ (Subsemiring.mul_mem _ ?_ ?_) (Subsemiring.pow_mem _ ?_ _)
    · have : Polynomial.C ((Nat.lcmUpto (T i) : ℂ) ^ (A i - (a i - b i))) =
          ((Nat.lcmUpto (T i) ^ (A i - (a i - b i)) : ℕ) : Polynomial ℂ) := by simp
      rw [this]
      exact natCast_mem _ _
    · exact natCast_mem _ _
    · rw [mul_add, ← Polynomial.C_mul]
      refine Subsemiring.add_mem _ (Polynomial.C'_mem_lifts ?_) ?_
      · refine ⟨⟨0, 2 * (Nat.lcmUpto (T i) : ℤ) * j * p i⟩, ?_⟩
        have hqi : (q i : ℂ) ≠ 0 := by exact_mod_cast hq i
        simp only [GaussianInt.toComplex_def', MatrixArithmetic.rationalCenters]
        push_cast
        field_simp
        ring
      · have := lcm_mul_truncatedLog_mem (T i) (q i)
        simpa using this


section Main

variable {nu : ℝ} (d : FixedData nu) (H : ℝ)

/-- abbreviations -/
noncomputable abbrev LW (i : Fin d.m) : ℝ :=
  MatrixArithmetic.logWeights (finiteDenominators d) i

noncomputable abbrev TO (i : Fin d.m) : ℕ :=
  MatrixArithmetic.truncationOrders (finiteDenominators d) d.F0 d.v0 i

noncomputable abbrev gScale : ℕ :=
  ∏ i, (Nat.lcmUpto (TO d i)) ^ (⌊H / LW d i⌋₊)

theorem q_ge_two (i : Fin d.m) : 2 ≤ finiteDenominators d i :=
  (d.approximations i.val).1

theorem LW_pos (i : Fin d.m) : 0 < LW d i := by
  have h2 := q_ge_two d i
  have hlog : 0 < Real.log ((finiteDenominators d i : ℕ) : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (by omega : 1 < finiteDenominators d i)
  unfold LW MatrixArithmetic.logWeights
  exact_mod_cast Nat.ceil_pos.mpr hlog

theorem LW_eq_x (i : Fin d.m) : LW d i = d.x (i.val + 1) := by
  rw [d.x_log]
  rfl

theorem col_le (c : Column d H) (i : Fin d.m) : c.1 i.succ ≤ ⌊H / LW d i⌋₊ := by
  have hc := c.2
  simp only [realWeightedSimplex, Finset.mem_filter, Fintype.mem_piFinset,
    Finset.mem_range] at hc
  have := hc.1 i.succ
  simp only [InterpolationMatrix.columnWeights, Fin.cases_succ] at this
  show c.1 i.succ ≤ ⌊H / MatrixArithmetic.logWeights (finiteDenominators d) i⌋₊
  omega

theorem col_sum (c : Column d H) : ∑ i, (c.1 i.succ : ℝ) * LW d i ≤ H := by
  have hc := c.2
  simp only [realWeightedSimplex, Finset.mem_filter, Fintype.mem_piFinset,
    Finset.mem_range] at hc
  have h2 := hc.2
  rw [Fin.sum_univ_succ] at h2
  simp only [InterpolationMatrix.columnWeights, Fin.cases_zero, Fin.cases_succ] at h2
  have hw0 : 0 ≤ (d.w0 : ℝ) * (c.1 0 : ℝ) := mul_nonneg d.w0_pos.le (Nat.cast_nonneg _)
  have : ∑ i, (c.1 i.succ : ℝ) * LW d i = ∑ i : Fin d.m,
      MatrixArithmetic.logWeights (finiteDenominators d) i * (c.1 i.succ : ℝ) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [this]
  linarith

theorem row_sum (ρ : Row d H) :
    ∑ i, (ρ.2.1 i.succ : ℝ) * (LW d i / (d.base.theta : ℝ)) < H := by
  have hc := ρ.2.2
  simp only [strictWeightedSimplex, realWeightedSimplex, Finset.mem_filter,
    Fintype.mem_piFinset, Finset.mem_range] at hc
  have h2 := hc.2
  rw [Fin.sum_univ_succ] at h2
  simp only [InterpolationMatrix.rowWeights, Fin.cases_zero, Fin.cases_succ] at h2
  have hw0 : 0 ≤ (d.v0 : ℝ) * (ρ.2.1 0 : ℝ) := mul_nonneg d.v0_pos.le (Nat.cast_nonneg _)
  have : ∑ i, (ρ.2.1 i.succ : ℝ) * (LW d i / (d.base.theta : ℝ)) = ∑ i : Fin d.m,
      MatrixArithmetic.logWeights (finiteDenominators d) i / (d.base.theta : ℝ) *
        (ρ.2.1 i.succ : ℝ) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [this]
  linarith

theorem actual_entry_zero (ρ : Row d H) (c : Column d H) (i : Fin d.m)
    (hi : c.1 i.succ < ρ.2.1 i.succ) : actualMatrix d H ρ c = 0 :=
  entry_eq_zero _ _ _ _ _ _ _ i hi

theorem actual_scaled_mem (ρ : Row d H) (c : Column d H) :
    ((gScale d H : ℕ) : ℂ) * (∏ i, ((finiteDenominators d i : ℕ) : ℂ) ^
      (c.1 i.succ - ρ.2.1 i.succ)) * actualMatrix d H ρ c ∈
      Set.range GaussianInt.toComplex := by
  have hmem := scaled_poly_mem (finiteNumerators d) (finiteDenominators d)
    (fun i => by have := q_ge_two d i; omega) (TO d) (fun i => ⌊H / LW d i⌋₊) ρ.1.val (c.1 0)
    (fun i => c.1 i.succ) (fun i => ρ.2.1 i.succ)
    (fun i => le_trans (Nat.sub_le _ _) (col_le d H c i))
  rw [Polynomial.lifts_iff_coeff_lifts] at hmem
  have h := hmem (ρ.2.1 0)
  rw [Polynomial.coeff_C_mul] at h
  have he := entry_eq (MatrixArithmetic.rationalCenters (finiteNumerators d)
    (finiteDenominators d)) (fun i => InterpolationMatrix.truncatedLog (TO d i)) ρ.1.val
    (ρ.2.1 0) (fun i => ρ.2.1 i.succ) (c.1 0) (fun i => c.1 i.succ)
  change _ * _ * InterpolationMatrix.entry _ _ _ _ _ _ _ ∈ _
  rw [he]
  exact h

theorem sum_b_le (selection : Row d H → Column d H)
    (hdet : (actualMinor d H selection).det ≠ 0) (i : Fin d.m) :
    ∑ ρ : Row d H, ρ.2.1 i.succ ≤ ∑ ρ, (selection ρ).1 i.succ := by
  by_contra hcon
  push Not at hcon
  apply hdet
  rw [Matrix.det_apply]
  refine Finset.sum_eq_zero fun σ _ => ?_
  have hsum : ∑ ρ, (selection ρ).1 i.succ < ∑ ρ, (σ ρ).2.1 i.succ := by
    rw [Equiv.sum_comp σ (fun ρ => ρ.2.1 i.succ)]
    exact hcon
  obtain ⟨ρ, _, hρ⟩ := Finset.exists_lt_of_sum_lt hsum
  rw [Finset.prod_eq_zero (Finset.mem_univ ρ)]
  · simp
  · exact actual_entry_zero d H (σ ρ) (selection ρ) i hρ

theorem log_g_le (hH : 0 < H) :
    Real.log (gScale d H : ℝ) ≤ ∑ i, (H * (Real.log 4 + 4) * d.F0 / (d.v0 : ℝ) +
      H * (Real.log 4 + 4) / LW d i) := by
  have hg : ((gScale d H : ℕ) : ℝ) = ∏ i, ((Nat.lcmUpto (TO d i) : ℕ) : ℝ) ^ (⌊H / LW d i⌋₊) := by
    unfold gScale
    push_cast
    rfl
  rw [hg, Real.log_prod (fun i _ => by
    have := Nat.lcmUpto_pos (TO d i)
    positivity)]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Real.log_pow]
  have hL := LW_pos d i
  have hv0 := d.v0_pos
  have hF0 := d.F0_pos
  have hpsi : Real.log ((Nat.lcmUpto (TO d i) : ℕ) : ℝ) ≤ (Real.log 4 + 4) * (TO d i : ℝ) := by
    rw [← Chebyshev.psi_eq_log_lcmUpto]
    exact Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg _)
  have hlog_nonneg : 0 ≤ Real.log ((Nat.lcmUpto (TO d i) : ℕ) : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast Nat.lcmUpto_pos (TO d i)
  have hT : (TO d i : ℝ) ≤ d.F0 * LW d i / (d.v0 : ℝ) + 1 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ d.F0 * LW d i / (d.v0 : ℝ) by positivity)
    exact this.le
  have hA : (⌊H / LW d i⌋₊ : ℝ) ≤ H / LW d i := Nat.floor_le (by positivity)
  have hΛ : (0 : ℝ) < Real.log 4 + 4 := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)
    linarith
  calc (⌊H / LW d i⌋₊ : ℝ) * Real.log ((Nat.lcmUpto (TO d i) : ℕ) : ℝ)
      ≤ (H / LW d i) * ((Real.log 4 + 4) * (d.F0 * LW d i / (d.v0 : ℝ) + 1)) := by
        apply mul_le_mul hA _ hlog_nonneg (by positivity)
        calc Real.log ((Nat.lcmUpto (TO d i) : ℕ) : ℝ) ≤ (Real.log 4 + 4) * (TO d i : ℝ) := hpsi
          _ ≤ (Real.log 4 + 4) * (d.F0 * LW d i / (d.v0 : ℝ) + 1) := by gcongr
    _ = H * (Real.log 4 + 4) * d.F0 / (d.v0 : ℝ) + H * (Real.log 4 + 4) / LW d i := by
        field_simp

theorem sum_bv_le (ρ : Row d H) :
    (∑ i : Fin d.m, (ρ.2.1 i.succ : ℝ)) ≤ (d.base.theta : ℝ) * H / d.wstar := by
  have hrow := row_sum d H ρ
  have hθ := d.base.theta_pos
  have hw := d.wstar_pos
  have h1 : (∑ i : Fin d.m, (ρ.2.1 i.succ : ℝ)) * (d.wstar / (d.base.theta : ℝ)) ≤
      ∑ i, (ρ.2.1 i.succ : ℝ) * (LW d i / (d.base.theta : ℝ)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply div_le_div_of_nonneg_right _ hθ.le
    rw [LW_eq_x]
    exact d.wstar_lower i
  have h2 : (∑ i : Fin d.m, (ρ.2.1 i.succ : ℝ)) * (d.wstar / (d.base.theta : ℝ)) < H :=
    lt_of_le_of_lt h1 hrow
  rw [le_div_iff₀ hw]
  have : (∑ i : Fin d.m, (ρ.2.1 i.succ : ℝ)) * d.wstar =
      ((∑ i : Fin d.m, (ρ.2.1 i.succ : ℝ)) * (d.wstar / (d.base.theta : ℝ))) *
        (d.base.theta : ℝ) := by
    field_simp
  rw [this]
  nlinarith

theorem row_term_le (selection : Row d H → Column d H) (ρ : Row d H) :
    ∑ i, (((selection ρ).1 i.succ : ℝ) - (ρ.2.1 i.succ : ℝ)) *
        Real.log ((finiteDenominators d i : ℕ) : ℝ) ≤
      H - ∑ i, (ρ.2.1 i.succ : ℝ) * LW d i + (d.base.theta : ℝ) * H / d.wstar := by
  have hcol := col_sum d H (selection ρ)
  have hb := sum_bv_le d H ρ
  have hlogle : ∀ i, Real.log ((finiteDenominators d i : ℕ) : ℝ) ≤ LW d i := fun i => Nat.le_ceil _
  have hloglt : ∀ i, LW d i < Real.log ((finiteDenominators d i : ℕ) : ℝ) + 1 := by
    intro i
    apply Nat.ceil_lt_add_one
    apply Real.log_nonneg
    have := q_ge_two d i
    exact_mod_cast (by omega : 1 ≤ finiteDenominators d i)
  have hA : ∑ i, ((selection ρ).1 i.succ : ℝ) * Real.log ((finiteDenominators d i : ℕ) : ℝ) ≤
      ∑ i, ((selection ρ).1 i.succ : ℝ) * LW d i :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hlogle i) (Nat.cast_nonneg _)
  have hB : ∑ i, (ρ.2.1 i.succ : ℝ) * LW d i - ∑ i : Fin d.m, (ρ.2.1 i.succ : ℝ) ≤
      ∑ i, (ρ.2.1 i.succ : ℝ) * Real.log ((finiteDenominators d i : ℕ) : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have := hloglt i
    have h0 : (0 : ℝ) ≤ ρ.2.1 i.succ := Nat.cast_nonneg _
    nlinarith
  have : ∑ i, (((selection ρ).1 i.succ : ℝ) - (ρ.2.1 i.succ : ℝ)) *
        Real.log ((finiteDenominators d i : ℕ) : ℝ) =
      ∑ i, ((selection ρ).1 i.succ : ℝ) * Real.log ((finiteDenominators d i : ℕ) : ℝ) -
      ∑ i, (ρ.2.1 i.succ : ℝ) * Real.log ((finiteDenominators d i : ℕ) : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [this]
  linarith

theorem rowCount_pos (hH : 0 < H) : 0 < actualRowCount d H := by
  unfold actualRowCount
  apply Fintype.card_pos_iff.mpr
  refine ⟨(⟨⟨0, d.K_pos⟩, ⟨0, ?_⟩⟩ : Row d H)⟩
  simp [strictWeightedSimplex, realWeightedSimplex, Fintype.mem_piFinset, hH, hH.le]

theorem integrality (selection : Row d H → Column d H)
    (hdet : (actualMinor d H selection).det ≠ 0) :
    ∃ z : GaussianInt, GaussianInt.toComplex z =
      (((gScale d H) ^ (actualRowCount d H) * ∏ i, (finiteDenominators d i) ^
        (∑ ρ, (selection ρ).1 i.succ - ∑ ρ : Row d H, ρ.2.1 i.succ) : ℕ) : ℂ) *
        (actualMinor d H selection).det := by
  set qC : Fin d.m → ℂ := fun i => ((finiteDenominators d i : ℕ) : ℂ) with hqC
  have hqC0 : ∀ i, qC i ≠ 0 := fun i => by
    have := q_ge_two d i
    simp only [hqC]
    exact_mod_cast (by omega : finiteDenominators d i ≠ 0)
  set u : Row d H → ℂ := fun ρ => ∏ i, qC i ^ (ρ.2.1 i.succ) with hu
  set w : Row d H → ℂ := fun ρ => ∏ i, qC i ^ ((selection ρ).1 i.succ) with hw
  have hu0 : ∀ ρ, u ρ ≠ 0 := fun ρ => Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hqC0 i)
  set g : ℂ := ((gScale d H : ℕ) : ℂ) with hg
  set M' : Matrix (Row d H) (Row d H) ℂ := Matrix.of fun ρ ρ' =>
    (g / u ρ) * ((Matrix.of fun ρ ρ' => w ρ' * actualMinor d H selection ρ ρ') ρ ρ') with hM'
  have hdetM' : M'.det = (∏ ρ, g / u ρ) * ((∏ ρ, w ρ) * (actualMinor d H selection).det) := by
    rw [hM', Matrix.det_mul_column, Matrix.det_mul_row]
  have hmem : ∀ ρ ρ', M' ρ ρ' ∈ Set.range GaussianInt.toComplex := by
    intro ρ ρ'
    by_cases hle : ∀ i : Fin d.m, ρ.2.1 i.succ ≤ (selection ρ').1 i.succ
    · have hw' : w ρ' = (∏ i, qC i ^ ((selection ρ').1 i.succ - ρ.2.1 i.succ)) * u ρ := by
        simp only [hw, hu]
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← pow_add, Nat.sub_add_cancel (hle i)]
      have : M' ρ ρ' = g * (∏ i, qC i ^ ((selection ρ').1 i.succ - ρ.2.1 i.succ)) *
          actualMatrix d H ρ (selection ρ') := by
        simp only [hM', Matrix.of_apply]
        rw [hw']
        have := hu0 ρ
        change g / u ρ * ((∏ i, qC i ^ ((selection ρ').1 i.succ - ρ.2.1 i.succ)) * u ρ *
          actualMatrix d H ρ (selection ρ')) = _
        field_simp
      rw [this]
      exact actual_scaled_mem d H ρ (selection ρ')
    · push Not at hle
      obtain ⟨i, hi⟩ := hle
      have h0 : actualMatrix d H ρ (selection ρ') = 0 := actual_entry_zero d H ρ (selection ρ') i hi
      have : M' ρ ρ' = 0 := by
        simp only [hM', Matrix.of_apply]
        change g / u ρ * (w ρ' * actualMatrix d H ρ (selection ρ')) = 0
        rw [h0]
        ring
      rw [this]
      exact ⟨0, map_zero _⟩
  obtain ⟨z, hz⟩ := det_mem_range M' hmem
  refine ⟨z, ?_⟩
  rw [hz, hdetM', ← mul_assoc]
  congr 1
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
  have hprod_u : ∏ ρ, u ρ = ∏ i, qC i ^ (∑ ρ : Row d H, ρ.2.1 i.succ) := by
    simp only [hu]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.prod_pow_eq_pow_sum]
  have hprod_w : ∏ ρ, w ρ = (∏ i, qC i ^ (∑ ρ : Row d H, ρ.2.1 i.succ)) *
      ∏ i, qC i ^ (∑ ρ, (selection ρ).1 i.succ - ∑ ρ : Row d H, ρ.2.1 i.succ) := by
    simp only [hw]
    rw [Finset.prod_comm, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.prod_pow_eq_pow_sum, ← pow_add, Nat.add_sub_cancel' (sum_b_le d H selection hdet i)]
  rw [hprod_u, hprod_w]
  have hP : (∏ i, qC i ^ (∑ ρ : Row d H, ρ.2.1 i.succ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hqC0 i)
  field_simp
  simp only [hg, hqC, actualRowCount]
  push_cast
  ring

end Main

end P2M_3cf1611f

open P2M_3cf1611f in
theorem solution
    {nu : Real} (d : FixedData nu) (H : Real) (hH : 0 < H)
    (selection : Row d H → Column d H)
    (hdet : (actualMinor d H selection).det ≠ 0) :
    0 < (actualRowCount d H : Real) * H ∧
      ∃ D : Nat, 0 < D ∧
        ∃ a b : Int,
          (D : Complex) * (actualMinor d H selection).det =
              (a : Complex) + Complex.I * (b : Complex) ∧
            1 ≤ (D : Real) * ‖(actualMinor d H selection).det‖ ∧
            -(Real.log (D : Real)) ≤
              Real.log ‖(actualMinor d H selection).det‖ ∧
            Real.log (D : Real) ≤
              ((actualRowCount d H : Real) * H) *
                (1 - actualMean d H + d.arithmeticError) := by
  have hN := rowCount_pos d H hH
  have hNH : 0 < (actualRowCount d H : Real) * H := by positivity
  refine ⟨hNH, ?_⟩
  obtain ⟨z, hz⟩ := integrality d H selection hdet
  set e : Fin d.m → ℕ := fun i =>
    ∑ ρ, (selection ρ).1 i.succ - ∑ ρ : Row d H, ρ.2.1 i.succ with he
  set D : ℕ := (gScale d H) ^ (actualRowCount d H) * ∏ i, (finiteDenominators d i) ^ (e i)
    with hD
  have hqpos : ∀ i, 0 < finiteDenominators d i := fun i => by have := q_ge_two d i; omega
  have hgpos : 0 < gScale d H := by
    apply Finset.prod_pos
    intro i _
    exact pow_pos (Nat.lcmUpto_pos _) _
  have hDpos : 0 < D := by
    apply Nat.mul_pos (pow_pos hgpos _)
    apply Finset.prod_pos
    intro i _
    exact pow_pos (hqpos i) _
  have hdetnorm : 0 < ‖(actualMinor d H selection).det‖ := norm_pos_iff.mpr hdet
  -- norm bound
  have hz0 : z ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hz
    have : ((D : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hDpos.ne'
    exact (mul_ne_zero this hdet) hz.symm
  have hznorm : 1 ≤ ‖GaussianInt.toComplex z‖ := by
    have h1 : (1 : ℝ) ≤ Complex.normSq (GaussianInt.toComplex z) := by
      rw [← GaussianInt.intCast_real_norm]
      have := GaussianInt.norm_pos.mpr hz0
      exact_mod_cast this
    rw [← Complex.sq_norm] at h1
    nlinarith [norm_nonneg (GaussianInt.toComplex z)]
  have hDnorm : 1 ≤ (D : ℝ) * ‖(actualMinor d H selection).det‖ := by
    rw [hz, norm_mul, Complex.norm_natCast] at hznorm
    exact hznorm
  refine ⟨D, hDpos, z.re, z.im, ?_, hDnorm, ?_, ?_⟩
  · rw [← hz, GaussianInt.toComplex_def]
    ring
  · have hDpos' : (0 : ℝ) < D := by exact_mod_cast hDpos
    have := Real.log_le_log one_pos hDnorm
    rw [Real.log_one, Real.log_mul hDpos'.ne' hdetnorm.ne'] at this
    linarith
  · -- the main log bound
    have hqne : ∀ i, ((finiteDenominators d i : ℕ) : ℝ) ≠ 0 := fun i => by
      exact_mod_cast (hqpos i).ne'
    have hDreal : (D : ℝ) = ((gScale d H : ℕ) : ℝ) ^ (actualRowCount d H) *
        ∏ i, ((finiteDenominators d i : ℕ) : ℝ) ^ (e i) := by
      simp only [hD]
      push_cast
      rfl
    have hgpos' : (0 : ℝ) < (gScale d H : ℕ) := by exact_mod_cast hgpos
    have hlogD : Real.log (D : ℝ) = (actualRowCount d H : ℝ) * Real.log (gScale d H : ℝ) +
        ∑ i, (e i : ℝ) * Real.log ((finiteDenominators d i : ℕ) : ℝ) := by
      rw [hDreal, Real.log_mul (by positivity)
        (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hqne i)), Real.log_pow,
        Real.log_prod (fun i _ => pow_ne_zero _ (hqne i))]
      simp only [Real.log_pow]
    have he_real : ∀ i, (e i : ℝ) = ∑ ρ, ((selection ρ).1 i.succ : ℝ) -
        ∑ ρ : Row d H, (ρ.2.1 i.succ : ℝ) := by
      intro i
      simp only [he]
      rw [Nat.cast_sub (sum_b_le d H selection hdet i)]
      push_cast
      rfl
    have hesum : ∑ i, (e i : ℝ) * Real.log ((finiteDenominators d i : ℕ) : ℝ) =
        ∑ ρ, ∑ i, (((selection ρ).1 i.succ : ℝ) - (ρ.2.1 i.succ : ℝ)) *
          Real.log ((finiteDenominators d i : ℕ) : ℝ) := by
      simp_rw [he_real, ← Finset.sum_sub_distrib, Finset.sum_mul]
      rw [Finset.sum_comm]
    have hb1 : ∑ i, (e i : ℝ) * Real.log ((finiteDenominators d i : ℕ) : ℝ) ≤
        ∑ ρ : Row d H, (H - ∑ i, (ρ.2.1 i.succ : ℝ) * LW d i +
          (d.base.theta : ℝ) * H / d.wstar) := by
      rw [hesum]
      exact Finset.sum_le_sum fun ρ _ => row_term_le d H selection ρ
    have hb2 : (actualRowCount d H : ℝ) * Real.log (gScale d H : ℝ) ≤
        (actualRowCount d H : ℝ) * ∑ i, (H * (Real.log 4 + 4) * d.F0 / (d.v0 : ℝ) +
          H * (Real.log 4 + 4) / LW d i) :=
      mul_le_mul_of_nonneg_left (log_g_le d H hH) (Nat.cast_nonneg _)
    have hmean : actualMean d H = (∑ ρ : Row d H, ∑ i, (ρ.2.1 i.succ : ℝ) * LW d i) /
        ((actualRowCount d H : ℝ) * H) := rfl
    have hE : d.arithmeticError = (Real.log 4 + 4) * d.F0 * (d.m : ℝ) / (d.v0 : ℝ) +
        (Real.log 4 + 4) * (∑ i, 1 / LW d i) + (d.base.theta : ℝ) / d.wstar := by
      unfold AdmissibleParameters.arithmeticError Arithmetic.lcmConstant
      simp only [LW_eq_x]
    have hsum_const : ∑ i : Fin d.m, (H * (Real.log 4 + 4) * d.F0 / (d.v0 : ℝ) +
        H * (Real.log 4 + 4) / LW d i) = (d.m : ℝ) * (H * (Real.log 4 + 4) * d.F0 / (d.v0 : ℝ)) +
          H * (Real.log 4 + 4) * ∑ i, 1 / LW d i := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp
    have hrow_sum : ∑ ρ : Row d H, (H - ∑ i, (ρ.2.1 i.succ : ℝ) * LW d i +
        (d.base.theta : ℝ) * H / d.wstar) = (actualRowCount d H : ℝ) * H -
          ∑ ρ : Row d H, ∑ i, (ρ.2.1 i.succ : ℝ) * LW d i +
          (actualRowCount d H : ℝ) * ((d.base.theta : ℝ) * H / d.wstar) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
        Finset.card_univ]
      simp [actualRowCount, nsmul_eq_mul]
    rw [hsum_const] at hb2
    rw [hrow_sum] at hb1
    have hNHne : (actualRowCount d H : ℝ) * H ≠ 0 := hNH.ne'
    have hv0 : (d.v0 : ℝ) ≠ 0 := d.v0_pos.ne'
    have hws : d.wstar ≠ 0 := d.wstar_pos.ne'
    rw [hlogD, hmean, hE]
    calc (actualRowCount d H : ℝ) * Real.log (gScale d H : ℝ) +
          ∑ i, (e i : ℝ) * Real.log ((finiteDenominators d i : ℕ) : ℝ)
        ≤ (actualRowCount d H : ℝ) * ((d.m : ℝ) * (H * (Real.log 4 + 4) * d.F0 / (d.v0 : ℝ)) +
            H * (Real.log 4 + 4) * ∑ i, 1 / LW d i) +
          ((actualRowCount d H : ℝ) * H - ∑ ρ : Row d H, ∑ i, (ρ.2.1 i.succ : ℝ) * LW d i +
            (actualRowCount d H : ℝ) * ((d.base.theta : ℝ) * H / d.wstar)) := add_le_add hb2 hb1
      _ = _ := by
        field_simp
        ring
