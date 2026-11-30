-- Prove2me | solution 1 for Hlawka375.cyclicBounds
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T17:31:28.196181+00:00
-- url     : https://prove2.me/submissions/a7b02b1d-e0ed-4c3e-83b9-d253f4dd52e4

import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_a5.hex_4e.Def_HlawkaSchatten_DiagonalConstruction_Coordinates
import Definitions.hex_db.hex_77.Def_HlawkaSchatten_DiagonalConstruction_Normalization
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
import Theorems.hex_d2.hex_15.Thm_HlawkaSchatten_DiagonalConstruction_antitoneOn_scalarEnvelope
import Theorems.hex_5c.hex_ab.Thm_HlawkaSchatten_DiagonalConstruction_exists_normalized_failure
import Theorems.hex_6c.hex_a4.Thm_HlawkaSchatten_DiagonalConstruction_normalized_pair_sum_le
import Theorems.hex_6f.hex_78.Thm_HlawkaSchatten_DiagonalCutoff21_complex_least_of_real_three
import Theorems.hex_0e.hex_e0.Thm_HlawkaSchatten_DiagonalCutoff4_cutoff4
import Theorems.hex_42.hex_3b.Thm_HlawkaSchatten_DiagonalCutoff4_distinct_chart_positive
import Theorems.hex_86.hex_23.Thm_HlawkaSchatten_DiagonalCutoff4_nonnegative_of_split_curvature_margins
import Theorems.hex_04.hex_dc.Thm_HlawkaSchatten_DiagonalCutoff4_ordered_main_injective
import Theorems.hex_52.hex_67.Thm_HlawkaSchatten_DiagonalCutoff4_ordered_majorant
import Theorems.hex_cc.hex_9e.Thm_HlawkaSchatten_DiagonalCutoff4_positive_chart_ratio
import Theorems.hex_bc.hex_c2.Thm_HlawkaSchatten_DiagonalCutoff6_signed_majorant
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

set_option Elab.async false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
section

/- Portions adapted from the accepted Prove2Me proofs e2a20870, 936285f6, 5be64096 and 80c17568 (Apache-2.0). -/
/- Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa,
bwdaugherty and Yuxuan Xu. All new numerical implications are checked below. -/
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalConstruction

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]

/-- The coordinate `p`-norm is nonnegative. -/
theorem lpNorm_nonneg (p : ℝ) (x : ι → E) : 0 ≤ lpNorm p x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _

/-- The coordinate `p`-norm agrees with the `PiLp` norm. -/
theorem lpNorm_eq_piLp {p : ℝ} (hp : 0 < p) (x : ι → E) :
    lpNorm p x = ‖WithLp.toLp (ENNReal.ofReal p) x‖ := by
  rw [PiLp.norm_eq_sum (by simpa only [ENNReal.toReal_ofReal hp.le] using hp)]
  simp [lpNorm, ENNReal.toReal_ofReal hp.le]

/-- The `p`-norm of zero is zero. -/
@[simp]
theorem lpNorm_zero {p : ℝ} (hp : 0 < p) : lpNorm p (0 : ι → E) = 0 := by
  simp [lpNorm, hp.ne']

/-- The `p`-norm is invariant under negation. -/
@[simp]
theorem lpNorm_neg (p : ℝ) (x : ι → E) : lpNorm p (-x) = lpNorm p x := by
  simp [lpNorm]

/-- Minkowski's inequality for the coordinate `p`-norm. -/
theorem lpNorm_add {p : ℝ} (hp : 1 ≤ p) (x y : ι → E) :
    lpNorm p (x + y) ≤ lpNorm p x + lpNorm p y := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  simpa only [lpNorm_eq_piLp hp0, ← WithLp.toLp_add] using
    norm_add_le (WithLp.toLp (ENNReal.ofReal p) x) (WithLp.toLp (ENNReal.ofReal p) y)

/-- Each coordinate norm is at most the `p`-norm. -/
theorem norm_apply_le_lpNorm {p : ℝ} (hp : 1 ≤ p) (x : ι → E) (i : ι) :
    ‖x i‖ ≤ lpNorm p x := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  rw [lpNorm_eq_piLp hp0]
  exact PiLp.norm_apply_le (WithLp.toLp (ENNReal.ofReal p) x) i

/-- Raising the `p`-norm to the `p`-th power recovers the sum of `p`-th powers. -/
theorem lpNorm_rpow {p : ℝ} (hp : 0 < p) (x : ι → E) :
    lpNorm p x ^ p = ∑ i, ‖x i‖ ^ p := by
  unfold lpNorm
  rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  rw [one_div_mul_cancel hp.ne', Real.rpow_one]

/-- The `p`-norm vanishes iff the vector is zero. -/
theorem lpNorm_eq_zero_iff {p : ℝ} (hp : 0 < p) (x : ι → E) :
    lpNorm p x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hs : (∑ i, ‖x i‖ ^ p) = 0 := by
      rw [← lpNorm_rpow hp x, h, Real.zero_rpow hp.ne']
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i (_ : i ∈ Finset.univ) ↦ Real.rpow_nonneg (norm_nonneg (x i)) p)).mp hs
    funext i
    exact norm_eq_zero.mp ((Real.rpow_eq_zero (norm_nonneg (x i)) hp.ne').mp
      (hi i (Finset.mem_univ i)))
  · rintro rfl
    exact lpNorm_zero hp

/-- A nonzero vector has strictly positive `p`-norm. -/
theorem lpNorm_pos {p : ℝ} (hp : 0 < p) {x : ι → E} (hx : x ≠ 0) :
    0 < lpNorm p x :=
  lt_of_le_of_ne (lpNorm_nonneg p x) (Ne.symm ((lpNorm_eq_zero_iff hp x).not.mpr hx))

/-- The `p`-norm of a constant vector. -/
theorem lpNorm_const {p : ℝ} (hp : 0 < p) (x : E) :
    lpNorm p (fun _ : ι ↦ x) = (Fintype.card ι : ℝ) ^ (1 / p) * ‖x‖ := by
  unfold lpNorm
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _),
    ← Real.rpow_mul (norm_nonneg x), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- The `p`-norm scales homogeneously. -/
theorem lpNorm_smul [NormedSpace ℝ E] {p : ℝ} (hp : 0 < p)
    (c : ℝ) (x : ι → E) : lpNorm p (c • x) = |c| * lpNorm p x := by
  unfold lpNorm
  simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs,
    Real.mul_rpow (abs_nonneg c) (norm_nonneg _), ← Finset.mul_sum]
  rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) _)
    (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg (x i)) _),
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- The coordinate `p`-norm is convex for `p ≥ 1`. -/
theorem convexOn_lpNorm [NormedSpace ℝ E] {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (lpNorm p : (ι → E) → ℝ) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb _
  have hp0 := zero_lt_one.trans_le hp
  simpa only [lpNorm_smul hp0, abs_of_nonneg ha, abs_of_nonneg hb, smul_eq_mul]
    using lpNorm_add hp (a • x) (b • y)

/-- The coordinate `p`-norm is continuous. -/
theorem continuous_lpNorm {p : ℝ} (hp : 0 < p) :
    Continuous (lpNorm p : (ι → E) → ℝ) := by
  exact (continuous_finsetSum _ fun i _ ↦
    (continuous_apply i).norm.rpow_const (fun _ ↦ Or.inr hp.le)).rpow_const
      (fun _ ↦ Or.inr (one_div_nonneg.mpr hp.le))

/-- The `p`-norm is at most `n^(1/p) * M` when each coordinate norm is at most `M`. -/
theorem lpNorm_le_card_root_mul {p M : ℝ} (hp : 0 < p) (hM : 0 ≤ M)
    (x : ι → E) (hx : ∀ i, ‖x i‖ ≤ M) :
    lpNorm p x ≤ (Fintype.card ι : ℝ) ^ (1 / p) * M := by
  have hsum : (∑ i, ‖x i‖ ^ p) ≤ (Fintype.card ι : ℝ) * M ^ p := by
    calc
      _ ≤ ∑ _ : ι, M ^ p :=
        Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (norm_nonneg _) (hx i) hp.le
      _ = _ := by simp
  have h := Real.rpow_le_rpow
    (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg (x i)) p)
    hsum (one_div_nonneg.mpr hp.le)
  rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg hM _),
    ← Real.rpow_mul hM, mul_one_div_cancel hp.ne', Real.rpow_one] at h
  exact h

/-- The `p`-norm of real coordinates equals the `p`-norm of their complex embeddings. -/
theorem lpNorm_ofReal (p : ℝ) (x : ι → ℝ) :
    lpNorm p (fun i ↦ (x i : ℂ)) = lpNorm p x := by
  simp [lpNorm]

/-- Appending zero coordinates does not change the `p`-norm. -/
theorem lpNorm_fin_append_zero {p : ℝ} (hp : 0 < p) {n : ℕ}
    (x : Fin n → E) (m : ℕ) :
    lpNorm p (Fin.append x (0 : Fin m → E)) = lpNorm p x := by
  simp [lpNorm, Fin.sum_univ_add, hp.ne']

/-- A Hlawka constant in dimension `n` is also admissible in every lower dimension. -/
theorem hasHlawkaConstant_fin_of_le {p C : ℝ} (hp : 0 < p)
    {m n : ℕ} (hn : m ≤ n)
    (hC : HasHlawkaConstant (lpNorm p : (Fin n → E) → ℝ) C) :
    HasHlawkaConstant (lpNorm p : (Fin m → E) → ℝ) C := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  intro x y z
  have h := hC (Fin.append x (0 : Fin k → E))
    (Fin.append y (0 : Fin k → E)) (Fin.append z (0 : Fin k → E))
  have hadd (u v : Fin m → E) :
      Fin.append u (0 : Fin k → E) + Fin.append v (0 : Fin k → E) =
        Fin.append (u + v) (0 : Fin k → E) := by
    ext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp
  simpa only [tripleGap, pairGapSum, pairGap, hadd, lpNorm_fin_append_zero hp] using h

/-- A Hlawka constant in dimension `n ≥ 3` is admissible in dimension 3. -/
theorem hasHlawkaConstant_fin_three_of_ge {p C : ℝ} (hp : 0 < p)
    {n : ℕ} (hn : 3 ≤ n)
    (hC : HasHlawkaConstant (lpNorm p : (Fin n → E) → ℝ) C) :
    HasHlawkaConstant (lpNorm p : (Fin 3 → E) → ℝ) C :=
  hasHlawkaConstant_fin_of_le hp hn hC

/-- The `p`-norm is invariant under coordinate permutation. -/
theorem lpNorm_comp_equiv {κ : Type*} [Fintype κ]
    (p : ℝ) (x : κ → E) (e : ι ≃ κ) : lpNorm p (x ∘ e) = lpNorm p x := by
  unfold lpNorm
  congr 1
  exact e.sum_comp (fun i ↦ ‖x i‖ ^ p)

/-- The `p`-norm restricted to a subtype equals the full norm when unsupported entries vanish. -/
theorem lpNorm_subtype {p : ℝ} (hp : 0 < p) (x : ι → E)
    (P : ι → Prop) [DecidablePred P] (hx : ∀ i, ¬P i → x i = 0) :
    lpNorm p (fun i : Subtype P ↦ x i.1) = lpNorm p x := by
  unfold lpNorm
  congr 1
  have hzero : (∑ i : {i : ι // ¬P i}, ‖x i.1‖ ^ p) = 0 := by
    exact Finset.sum_eq_zero fun i _ ↦ by simp [hx i.1 i.2, hp.ne']
  rw [← Fintype.sum_subtype_add_sum_subtype P (fun i ↦ ‖x i‖ ^ p), hzero, add_zero]

/-- A Hlawka constant in dimension 3 lifts to any index type of cardinality at most 3. -/
theorem hasHlawkaConstant_of_card_le_three {p C : ℝ} (hp : 0 < p)
    (hcard : Fintype.card ι ≤ 3)
    (hC : HasHlawkaConstant (lpNorm p : (Fin 3 → E) → ℝ) C) :
    HasHlawkaConstant (lpNorm p : (ι → E) → ℝ) C := by
  let e := (Fintype.equivFin ι).symm
  have hf := hasHlawkaConstant_fin_of_le hp hcard hC
  intro x y z
  have h := hf (x ∘ e) (y ∘ e) (z ∘ e)
  have hadd (u v : ι → E) : u ∘ e + v ∘ e = (u + v) ∘ e := rfl
  simpa only [tripleGap, pairGapSum, pairGap, hadd, lpNorm_comp_equiv] using h

/-- The pair deficit is nonneg for `p ≥ 1` by Minkowski. -/
theorem pairGap_nonneg {p : ℝ} (hp : 1 ≤ p) (x y : ι → E) :
    0 ≤ pairGap (lpNorm p) x y := sub_nonneg.mpr (lpNorm_add hp x y)

/-- The sum of pair deficits is nonneg for `p ≥ 1`. -/
theorem pairGapSum_nonneg {p : ℝ} (hp : 1 ≤ p) (x y z : ι → E) :
    0 ≤ pairGapSum (lpNorm p) x y z :=
  add_nonneg (add_nonneg (pairGap_nonneg hp x y) (pairGap_nonneg hp x z))
    (pairGap_nonneg hp y z)

end HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.DiagonalRealBundle
theorem sum3 (f : Fin 3 → ℝ) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∑ l, f l = f i + f j + f k := by
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> ring
theorem lpNorm_eq3 (p : ℝ) (x : Fin 3 → ℝ) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) : lpNorm p x = (|x i| ^ p + |x j| ^ p + |x k| ^ p) ^ (1/p) := by
  unfold lpNorm
  rw [sum3 (fun l ↦ ‖x l‖ ^ p) hij hik hjk]
  simp [Real.norm_eq_abs]
end HlawkaSchatten.DiagonalRealBundle
namespace HlawkaSchatten.DiagonalRealBundle
theorem le_rpow_of_pow_le {x X : ℝ} (hx : 0 ≤ x) (m k : ℕ) (hk : 0 < k)
    (h : X ^ k ≤ x ^ m) : X ≤ x ^ ((m : ℝ) / k) := by
  rcases le_or_gt X 0 with hX | hX
  · exact hX.trans (Real.rpow_nonneg hx _)
  · have e : x ^ ((m : ℝ) / k) = (x ^ m) ^ ((k : ℝ)⁻¹) := by
      rw [div_eq_mul_inv, Real.rpow_mul hx, Real.rpow_natCast]
    rw [e]
    calc X = (X ^ k) ^ ((k : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hX.le hk.ne').symm
      _ ≤ (x ^ m) ^ ((k : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h (by positivity)
theorem rpow_le_of_pow_le {x X : ℝ} (hx : 0 ≤ x) (hX : 0 ≤ X) (m k : ℕ) (hk : 0 < k)
    (h : x ^ m ≤ X ^ k) : x ^ ((m : ℝ) / k) ≤ X := by
  have e : x ^ ((m : ℝ) / k) = (x ^ m) ^ ((k : ℝ)⁻¹) := by
    rw [div_eq_mul_inv, Real.rpow_mul hx, Real.rpow_natCast]
  rw [e]
  calc (x ^ m) ^ ((k : ℝ)⁻¹) ≤ (X ^ k) ^ ((k : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) h (by positivity)
    _ = X := Real.pow_rpow_inv_natCast hX hk.ne'
end HlawkaSchatten.DiagonalRealBundle

set_option autoImplicit false
namespace HlawkaSchatten.DiagonalCutoff12
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators

theorem norm_support {ι : Type*} [Fintype ι] {p q : ℝ}
    (hpq : p.HolderConjugate q) (w x : ι → ℝ)
    (hw : (∑ i, |w i| ^ q) ≤ 1) :
    (∑ i, w i*x i) ≤ lpNorm p x := by
  have h := Real.inner_le_Lp_mul_Lq Finset.univ w x hpq.symm
  have hq : 0 ≤ 1/q := hpq.symm.one_div_nonneg
  have hr := Real.rpow_le_rpow
    (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg (w i)) q) hw hq
  rw [Real.one_rpow] at hr
  have hn := lpNorm_nonneg p x
  have hm := mul_le_mul_of_nonneg_right hr hn
  simpa only [lpNorm, Real.norm_eq_abs, one_mul] using h.trans hm

theorem power12over11_upper {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x^12 ≤ y^11) : x^(12/11 : ℝ) ≤ y := by
  have hr := Real.rpow_le_rpow (pow_nonneg hx 12) h (by norm_num : (0 : ℝ) ≤ 1/11)
  rw [← Real.rpow_natCast x 12, ← Real.rpow_natCast y 11,
    ← Real.rpow_mul hx, ← Real.rpow_mul hy] at hr
  norm_num at hr ⊢
  exact hr

theorem norm_support12 (w v x : Fin 3 → ℝ)
    (hv : ∀ i, 0 ≤ v i) (hp : ∀ i, |w i|^12 ≤ (v i)^11)
    (hs : (∑ i, v i) ≤ 1) : (∑ i, w i*x i) ≤ lpNorm 12 x := by
  apply norm_support (q := 12/11)
    (Real.holderConjugate_iff.mpr (by norm_num))
  exact (Finset.sum_le_sum fun i _ => power12over11_upper (abs_nonneg _) (hv i) (hp i)).trans hs

theorem power_ratio_upper {x y : ℝ} (m n : ℕ) (hn : 0 < n)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x^m ≤ y^n) :
    x^((m : ℝ)/(n : ℝ)) ≤ y := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hr := Real.rpow_le_rpow (pow_nonneg hx m) h (one_div_nonneg.mpr hn0.le)
  rw [← Real.rpow_natCast x m, ← Real.rpow_natCast y n,
    ← Real.rpow_mul hx, ← Real.rpow_mul hy,
    mul_one_div_cancel hn0.ne', Real.rpow_one] at hr
  simpa only [div_eq_mul_inv, one_div, one_mul] using hr

theorem norm_support_interval {p b : ℝ} (hp : 1 < p) (hb : 1 < b)
    (hpb : p ≤ b) (w x : Fin 3 → ℝ)
    (hw1 : ∀ i, |w i| ≤ 1)
    (hw : (∑ i, |w i|^(b/(b-1))) ≤ 1) :
    (∑ i, w i*x i) ≤ lpNorm p x := by
  have hqp : b/(b-1) ≤ p/(p-1) := by
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith
  have hq0 : 0 ≤ b/(b-1) := div_nonneg (by linarith) (by linarith)
  apply norm_support (q := p/(p-1))
    ((Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl)
  apply le_trans _ hw
  exact Finset.sum_le_sum fun i _ => Real.rpow_le_rpow_of_exponent_ge'
    (abs_nonneg _) (hw1 i) hq0 hqp

theorem norm_support_interval_cert {p b : ℝ} (m n : ℕ) (hn : 0 < n)
    (hp : 1 < p) (hb : 1 < b) (hpb : p ≤ b)
    (hconj : b/(b-1) = (m : ℝ)/(n : ℝ))
    (w v x : Fin 3 → ℝ) (hw1 : ∀ i, |w i| ≤ 1) (hv : ∀ i, 0 ≤ v i)
    (hpowers : ∀ i, |w i|^m ≤ (v i)^n) (hs : (∑ i, v i) ≤ 1) :
    (∑ i, w i*x i) ≤ lpNorm p x := by
  apply norm_support_interval hp hb hpb w x hw1
  rw [hconj]
  exact (Finset.sum_le_sum fun i _ =>
    power_ratio_upper m n hn (abs_nonneg _) (hv i) (hpowers i)).trans hs

end HlawkaSchatten.DiagonalCutoff12


set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators
namespace HlawkaSchatten.DiagonalCutoff6




theorem total_eq (X : Fin 3 → Fin 3 → ℝ) : total X = X 0+X 1+X 2 := by
  simp [total,Fin.sum_univ_three]
theorem pair0 (X : Fin 3 → Fin 3 → ℝ) : pair X 0 = X 1+X 2 := by
  rw [pair,total_eq];abel
theorem pair1 (X : Fin 3 → Fin 3 → ℝ) : pair X 1 = X 0+X 2 := by
  rw [pair,total_eq];abel
theorem pair2 (X : Fin 3 → Fin 3 → ℝ) : pair X 2 = X 0+X 1 := by
  rw [pair,total_eq];abel


theorem oriented_frame {p q k d : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    (h : RelativeOrientedData p q k d X) : Frame p k (3*q) d X := by
  constructor
  · simpa [Fin.sum_univ_three] using h.sum
  · simpa [total_eq] using h.norm_le_total
  · simpa [total_eq] using h.total_one
  · simpa [total_eq] using h.total_cap.le
  · intro i;fin_cases i
    · simpa [pair0] using h.main0
    · simpa [pair1] using h.main1
    · simpa [pair2] using h.main2
  · intro i h';fin_cases i
    · simpa [pair0] using h.max0 h'
    · simpa [pair1] using h.max1 h'
    · simpa [pair2] using h.max2 h'
  · simpa [total_eq,Fin.sum_univ_three,pair0,pair1,pair2] using h.linear_failure

theorem total_relabel (e : Equiv.Perm (Fin 3)) (X : Fin 3 → Fin 3 → ℝ) :
    total (relabel e X) = total X ∘ e := by
  ext h
  simp only [total,Finset.sum_apply,relabel,Function.comp_apply]
  exact Equiv.sum_comp e (fun j => X j (e h))

theorem pair_relabel (e : Equiv.Perm (Fin 3)) (X : Fin 3 → Fin 3 → ℝ) (i : Fin 3) :
    pair (relabel e X) i = pair X (e i) ∘ e := by
  ext h
  simp [pair,total_relabel,relabel]

theorem frame_relabel {p k A d : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    (h : Frame p k A d X) (e : Equiv.Perm (Fin 3)) : Frame p k A d (relabel e X) := by
  have hr (j : Fin 3) : lpNorm p (relabel e X j) = lpNorm p (X (e j)) :=
    lpNorm_comp_equiv p (X (e j)) e
  have ht : lpNorm p (total (relabel e X)) = lpNorm p (total X) := by
    rw [total_relabel,lpNorm_comp_equiv]
  have hp (i : Fin 3) : lpNorm p (pair (relabel e X) i) = lpNorm p (pair X (e i)) := by
    rw [pair_relabel,lpNorm_comp_equiv]
  constructor
  · simp_rw [hr];rw [Equiv.sum_comp e (fun j => lpNorm p (X j))];exact h.sum
  · intro j;rw [hr,ht];exact h.row_total (e j)
  · rw [ht];exact h.total_one
  · rw [ht];exact h.total_cap
  · intro i;rw [hp,pair_relabel];exact h.main (e i)
  · intro i j;rw [pair_relabel];exact h.maximal (e i) (e j)
  · simp_rw [ht,hp];rw [Equiv.sum_comp e (fun i => lpNorm p (pair X i))];exact h.linear_failure

theorem frame_box_of_base {p k A d ell u v w rho : ℝ}
    (base : ∀ X : Fin 3 → Fin 3 → ℝ, Frame p k A d X →
      (∀ i h, i ≠ h → 0 ≤ pair X i h) →
      (∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i) →
      -u ≤ X 0 0 ∧ X 0 0 ≤ -ell ∧ v ≤ X 0 1 ∧ X 0 1 ≤ w)
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p k A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i) :
    ∀ j i, if j=i then -u ≤ X j i ∧ X j i ≤ -ell else v ≤ X j i ∧ X j i ≤ w := by
  have permuted (e : Equiv.Perm (Fin 3)) :
      -u ≤ X (e 0) (e 0) ∧ X (e 0) (e 0) ≤ -ell ∧
      v ≤ X (e 0) (e 1) ∧ X (e 0) (e 1) ≤ w := by
    apply base (relabel e X) (frame_relabel hX e)
    · intro i j hij
      rw [pair_relabel]
      exact hsign (e i) (e j) (e.injective.ne hij)
    · intro i j hij
      rw [pair_relabel]
      exact hratio (e i) (e j) (e.injective.ne hij)
  have h0 := permuted (Equiv.refl (Fin 3))
  have h01 := permuted (Equiv.swap (0 : Fin 3) 1)
  have h02 := permuted (Equiv.swap (0 : Fin 3) 2)
  have h12 := permuted (Equiv.swap (1 : Fin 3) 2)
  have h120 := permuted ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1))
  have h201 := permuted ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2))
  norm_num [Equiv.swap_apply_def] at h0 h01 h02 h12 h120 h201
  intro j i
  fin_cases j <;> fin_cases i <;> simp only [ite_true,ite_false]
  · exact ⟨h0.1,h0.2.1⟩
  · exact h0.2.2
  · exact h12.2.2
  · exact h01.2.2
  · exact ⟨h01.1,h01.2.1⟩
  · exact h120.2.2
  · exact h201.2.2
  · exact h02.2.2
  · exact ⟨h02.1,h02.2.1⟩

theorem frame_ratio_of_base {p k A d rho R : ℝ}
    (base : ∀ X : Fin 3 → Fin 3 → ℝ, Frame p k A d X →
      (∀ i h, i ≠ h → 0 ≤ pair X i h) →
      (∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i) →
      pair X 0 1 ≤ R*pair X 0 0)
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p k A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i) :
    ∀ i h, i ≠ h → |pair X i h| ≤ R*pair X i i := by
  have permuted (e : Equiv.Perm (Fin 3)) :
      pair X (e 0) (e 1) ≤ R*pair X (e 0) (e 0) := by
    have hh := base (relabel e X) (frame_relabel hX e)
      (fun i j hij => by rw [pair_relabel];exact hsign (e i) (e j) (e.injective.ne hij))
      (fun i j hij => by rw [pair_relabel];exact hratio (e i) (e j) (e.injective.ne hij))
    simpa only [pair_relabel,Function.comp_apply] using hh
  have h0 := permuted (Equiv.refl (Fin 3))
  have h01 := permuted (Equiv.swap (0 : Fin 3) 1)
  have h02 := permuted (Equiv.swap (0 : Fin 3) 2)
  have h12 := permuted (Equiv.swap (1 : Fin 3) 2)
  have h120 := permuted ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1))
  have h201 := permuted ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2))
  norm_num [Equiv.swap_apply_def] at h0 h01 h02 h12 h120 h201
  intro i j hij
  rw [abs_of_nonneg (hsign i j hij)]
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals first | exact h0 | exact h01 | exact h02 | exact h12 | exact h120 | exact h201

end HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators
namespace HlawkaSchatten.DiagonalCutoff6


theorem pair_eq_of_distinct (X : Fin 3 → Fin 3 → ℝ) (i j l : Fin 3)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) : pair X i = X j+X l := by
  fin_cases i <;> fin_cases j <;> fin_cases l <;> try contradiction
  all_goals first
    | exact pair0 X
    | exact (pair0 X).trans (add_comm _ _)
    | exact pair1 X
    | exact (pair1 X).trans (add_comm _ _)
    | exact pair2 X
    | exact (pair2 X).trans (add_comm _ _)

theorem frame_linear_data {p k A d : ℝ} (hp : 1 ≤ p) (X : Fin 3 → Fin 3 → ℝ)
    (h : Frame p k A d X) :
    LinearData k A d X (fun j => lpNorm p (X j))
      (fun i => lpNorm p (pair X i)) (lpNorm p (total X)) := by
  have hn (j : Fin 3) := lpNorm_nonneg p (X j)
  have hs : lpNorm p (X 0)+lpNorm p (X 1)+lpNorm p (X 2)=3 := by
    simpa [Fin.sum_univ_three] using h.sum
  constructor
  · exact hs
  · exact hn
  · exact h.row_total
  · exact h.total_one
  · exact h.total_cap
  · intro j i;exact abs_le.mp (norm_apply_le_lpNorm hp (X j) i)
  · intro i;simpa [total_eq] using abs_le.mp (norm_apply_le_lpNorm hp (total X) i)
  · intro i;exact lpNorm_nonneg p (pair X i)
  · intro i;fin_cases i
    · change lpNorm p (pair X 0) ≤ 3-lpNorm p (X 0)
      rw [pair0];linarith only [lpNorm_add hp (X 1) (X 2),hs]
    · change lpNorm p (pair X 1) ≤ 3-lpNorm p (X 1)
      rw [pair1];linarith only [lpNorm_add hp (X 0) (X 2),hs]
    · change lpNorm p (pair X 2) ≤ 3-lpNorm p (X 2)
      rw [pair2];linarith only [lpNorm_add hp (X 0) (X 1),hs]
  · exact h.main
  · exact h.maximal
  · intro i
    have hh := lpNorm_add hp (total X) (-X i)
    simpa [pair,sub_eq_add_neg] using hh
  · intro i
    have hh := lpNorm_add hp (pair X i) (X i)
    simpa [pair] using hh
  · intro i j l hij hil hjl
    rw [pair_eq_of_distinct X i j l hij hil hjl]
    have hh := lpNorm_add hp (X j+X l) (-X l)
    have he : X j+X l+-X l = X j := by abel
    rw [he,lpNorm_neg] at hh
    linarith
  · simpa [Fin.sum_univ_three] using h.linear_failure

theorem linear_data_bounds {k A d T : ℝ} {X : Fin 3 → Fin 3 → ℝ} {N P : Fin 3 → ℝ}
    (h : LinearData k A d X N P T) (hA : A ≤ 3) :
    (∀ j i, -3 ≤ X j i ∧ X j i ≤ 3) ∧
    (∀ j, -3 ≤ N j ∧ N j ≤ 3) ∧ (∀ i, -3 ≤ P i ∧ P i ≤ 3) ∧ (-3 ≤ T ∧ T ≤ 3) := by
  have hN (j : Fin 3) : 0 ≤ N j ∧ N j ≤ 3 := by
    refine ⟨h.Nnonneg j,?_⟩
    exact ((h.Ntotal j).trans h.Tcap).trans hA
  refine ⟨?_,?_,?_,?_⟩
  · intro j i;have hc := h.coord j i;have hn := hN j;constructor <;> linarith
  · intro j;have hn := hN j;constructor <;> linarith
  · intro i;have hn := hN i;have ht := h.Ptriangle i
    have hz := h.Pnonneg i;constructor <;> linarith
  · constructor <;> linarith only [h.Tone,h.Tcap,hA]

theorem positive_pair_majorant {p a rho alpha : ℝ}
    (hp : 1 ≤ p) (ha : 0 < a) (hap : a ≤ p)
    (hrho : 0 < rho) (hrho1 : rho ≤ 1) (halpha : 0 ≤ alpha)
    (hc1 : 1+rho^a ≤ (1+alpha*rho)^a)
    (hc2 : 1+2*rho^a ≤ (1+2*alpha*rho)^a)
    (X : Fin 3 → Fin 3 → ℝ)
    (hm : ∀ i, 0 ≤ pair X i i)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i)
    (i j l : Fin 3) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    lpNorm p (pair X i) ≤ pair X i i+alpha*(pair X i j+pair X i l) := by
  rw [HlawkaSchatten.DiagonalRealBundle.lpNorm_eq3 p _ hij hil hjl]
  have hh := signed_majorant hp ha hap hrho hrho1 halpha hc1 hc2 (hm i)
    (hratio i j hij) (hratio i l hil)
  simpa only [abs_of_nonneg (hsign i j hij),abs_of_nonneg (hsign i l hil)] using hh

theorem frame_weaken {p k A d k' A' d' : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    (hp : 1 ≤ p) (h : Frame p k A d X) (hk : k' ≤ k) (hA : A ≤ A') (hd : d' ≤ d) :
    Frame p k' A' d' X := by
  have f := frame_linear_data hp X h
  have hs : (∑ i, lpNorm p (pair X i)) ≤ 6 := by
    rw [Fin.sum_univ_three]
    have hh := f.sum
    linarith only [f.Ptriangle 0,f.Ptriangle 1,f.Ptriangle 2,hh]
  constructor
  · exact h.sum
  · exact h.row_total
  · exact h.total_one
  · exact h.total_cap.trans hA
  · intro i
    exact (mul_le_mul_of_nonneg_right hd (lpNorm_nonneg p (pair X i))).trans (h.main i)
  · exact h.maximal
  · have hh := mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hs)
    linarith only [hh,h.linear_failure]

end HlawkaSchatten.DiagonalCutoff6
set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4
theorem raw_linear_data {p k A : ℝ} (hp : 1 ≤ p) (X : Fin 3 → Fin 3 → ℝ)
    (h : RawFrame p k A X) :
    RawLinearData k A X (fun j => lpNorm p (X j))
      (fun i => lpNorm p (pair X i)) (lpNorm p (total X)) := by
  have hn (j : Fin 3) := lpNorm_nonneg p (X j)
  have hs : lpNorm p (X 0)+lpNorm p (X 1)+lpNorm p (X 2)=3 := by
    simpa [Fin.sum_univ_three] using h.sum
  constructor
  · exact hs
  · exact hn
  · exact h.row_total
  · exact h.total_one
  · exact h.total_cap
  · intro j i;exact abs_le.mp (norm_apply_le_lpNorm hp (X j) i)
  · intro i;simpa [total_eq] using abs_le.mp (norm_apply_le_lpNorm hp (total X) i)
  · intro i;exact lpNorm_nonneg p (pair X i)
  · intro i;fin_cases i
    · change lpNorm p (pair X 0) ≤ 3-lpNorm p (X 0)
      rw [pair0];linarith only [lpNorm_add hp (X 1) (X 2),hs]
    · change lpNorm p (pair X 1) ≤ 3-lpNorm p (X 1)
      rw [pair1];linarith only [lpNorm_add hp (X 0) (X 2),hs]
    · change lpNorm p (pair X 2) ≤ 3-lpNorm p (X 2)
      rw [pair2];linarith only [lpNorm_add hp (X 0) (X 1),hs]
  · intro i
    have hh := lpNorm_add hp (total X) (-X i)
    simpa [pair,sub_eq_add_neg] using hh
  · intro i
    have hh := lpNorm_add hp (pair X i) (X i)
    simpa [pair] using hh
  · intro i j l hij hil hjl
    rw [pair_eq_of_distinct X i j l hij hil hjl]
    have hh := lpNorm_add hp (X j+X l) (-X l)
    have he : X j+X l+-X l = X j := by abel
    rw [he,lpNorm_neg] at hh
    linarith
  · simpa [Fin.sum_univ_three] using h.linear_failure

theorem raw_linear_data_bounds {k A T : ℝ} {X : Fin 3 → Fin 3 → ℝ} {N P : Fin 3 → ℝ}
    (h : RawLinearData k A X N P T) (hA : A ≤ 3) :
    (∀ j i, -3 ≤ X j i ∧ X j i ≤ 3) ∧
    (∀ j, -3 ≤ N j ∧ N j ≤ 3) ∧ (∀ i, -3 ≤ P i ∧ P i ≤ 3) ∧ (-3 ≤ T ∧ T ≤ 3) := by
  have hN (j : Fin 3) : 0 ≤ N j ∧ N j ≤ 3 := by
    refine ⟨h.Nnonneg j,?_⟩
    exact ((h.Ntotal j).trans h.Tcap).trans hA
  refine ⟨?_,?_,?_,?_⟩
  · intro j i;have hc := h.coord j i;have hn := hN j;constructor <;> linarith
  · intro j;have hn := hN j;constructor <;> linarith
  · intro i;have hn := hN i;have ht := h.Ptriangle i
    have hz := h.Pnonneg i;constructor <;> linarith
  · constructor <;> linarith only [h.Tone,h.Tcap,hA]



theorem abs_signValue (b : Bool) : |signValue b|=1 := by
  cases b <;> norm_num [signValue]

theorem abs_signedPair (X : Fin 3 → Fin 3 → ℝ) (signs : Fin 3 → Fin 3 → Bool) (i h : Fin 3) :
    |signedPair X signs i h|=|pair X i h| := by
  simp [signedPair,abs_mul,abs_signValue]

theorem chart_majorant {p k A d a rho alpha beta : ℝ}
    (hp : 1 ≤ p) (ha : 0 < a) (hap : a ≤ p)
    (hrho : 0 < rho) (hrho1 : rho ≤ 1) (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta)
    (hcorner1 : 1+rho^a ≤ (1+alpha*rho)^a)
    (hcorner2 : 1+2*rho^a ≤ (1+(alpha+beta)*rho)^a)
    (X : Fin 3 → Fin 3 → ℝ) (orders : Fin 3 → Fin 3 → Fin 3)
    (signs : Fin 3 → Fin 3 → Bool) (hX : OrderedChart p k A d X orders signs)
    (i : Fin 3)
    (hratio : signedPair X signs i (orders i 1) ≤ rho*signedPair X signs i (orders i 0)) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0)+
      alpha*signedPair X signs i (orders i 1)+beta*signedPair X signs i (orders i 2) := by
  obtain ⟨h2,h21,h10⟩ := hX.ordered i
  have h1 : 0 ≤ signedPair X signs i (orders i 1) := h2.trans h21
  have h0 : 0 ≤ signedPair X signs i (orders i 0) := h1.trans h10
  have hh := ordered_majorant (M := signedPair X signs i (orders i 0))
    (u := signedPair X signs i (orders i 1)) (v := signedPair X signs i (orders i 2)) hp ha hap hrho hrho1 halpha hbeta hcorner1 hcorner2 h0
    (by simpa only [abs_of_nonneg h1,abs_of_nonneg h2] using h21)
    (by simpa only [abs_of_nonneg h1] using hratio)
  have he := HlawkaSchatten.DiagonalRealBundle.lpNorm_eq3 p (pair X i)
    (i := orders i 0) (j := orders i 1) (k := orders i 2)
    ((hX.permutation i).1.ne (by decide)) ((hX.permutation i).1.ne (by decide))
    ((hX.permutation i).1.ne (by decide))
  rw [he]
  calc
    _ ≤ signedPair X signs i (orders i 0)+alpha*|signedPair X signs i (orders i 1)|+
        beta*|signedPair X signs i (orders i 2)| := by
      simpa only [abs_signedPair] using hh
    _ = _ := by rw [abs_of_nonneg h1,abs_of_nonneg h2]

end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
namespace HlawkaSchatten.DiagonalCutoff4

theorem rational_powers_le (a b c d m n : ℕ) (hb : 0 < b) (hd : 0 < d)
    (h : a^m*d^n ≤ c^n*b^m) :
    ((a : ℝ)/b)^m ≤ ((c : ℝ)/d)^n := by
  rw [div_pow,div_pow]
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  apply (div_le_div_iff₀ (pow_pos hb' m) (pow_pos hd' n)).mpr
  exact_mod_cast h

theorem rectangle_budgets {a lo hi c alpha pl ph : ℝ}
    (hl : lo^a ≤ pl) (hh : hi^a ≤ ph)
    (h00 : 1+2*pl ≤ (c+2*alpha*lo)^a)
    (h10 : 1+ph+pl ≤ (c+alpha*(hi+lo))^a)
    (h11 : 1+2*ph ≤ (c+2*alpha*hi)^a) :
    1+2*lo^a ≤ (c+2*alpha*lo)^a ∧
    1+hi^a+lo^a ≤ (c+alpha*(hi+lo))^a ∧
    1+2*hi^a ≤ (c+2*alpha*hi)^a := by
  constructor
  · linarith only [hl,h00]
  constructor
  · linarith only [hl,hh,h10]
  · linarith only [hh,h11]

theorem sum_two_bounds {x y X Y z : ℝ} (hx : x ≤ X) (hy : y ≤ Y)
    (hz : X+2*Y ≤ z) : x+2*y ≤ z := by
  linarith only [hx,hy,hz]

theorem three_bounds {x X : ℝ} (hx : x ≤ X) (hX : 3*X ≤ 1) : x+x+x ≤ 1 := by
  linarith only [hx,hX]

end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalCutoff4
namespace HlawkaSchatten.DiagonalConstruction
variable {ι : Type*} [Fintype ι]
theorem hlawkaDeficit_eq (p K : ℝ) (x y z : ι → ℝ) :
    hlawkaDeficit p K x y z =
      K * pairGapSum (lpNorm p) x y z - tripleGap (lpNorm p) x y z := by
  unfold hlawkaDeficit pairGapSum pairGap tripleGap
  ring
end HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.DiagonalFailureBundle.Failure
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
section Deficit
variable {ι : Type*} [Fintype ι]

theorem hlawkaDeficit_eq (p K : ℝ) (x y z : ι → ℝ) :
    hlawkaDeficit p K x y z =
      K * pairGapSum (lpNorm p) x y z - tripleGap (lpNorm p) x y z := by
  unfold hlawkaDeficit pairGapSum pairGap tripleGap
  ring

theorem hlawkaDeficit_swap_left (p K : ℝ) (x y z : ι → ℝ) :
    hlawkaDeficit p K y x z = hlawkaDeficit p K x y z := by
  simp only [hlawkaDeficit, add_comm, add_left_comm, add_assoc]

theorem hlawkaDeficit_swap_right (p K : ℝ) (x y z : ι → ℝ) :
    hlawkaDeficit p K x z y = hlawkaDeficit p K x y z := by
  simp only [hlawkaDeficit, add_comm, add_left_comm, add_assoc]

theorem hlawkaDeficit_smul {p : ℝ} (hp : 0 < p) (K c : ℝ) (x y z : ι → ℝ) :
    hlawkaDeficit p K (c • x) (c • y) (c • z) = |c| * hlawkaDeficit p K x y z := by
  simp only [hlawkaDeficit, ← smul_add, lpNorm_smul hp]
  ring

theorem scalarEnvelopeRoot_lt_one {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (hq1 : q < 1) :
    scalarEnvelopeRoot p q < 1 := by
  have hpow : q ^ p < 1 := by
    simpa only [Real.one_rpow] using Real.rpow_lt_rpow hq hq1 hp
  have hbase : 0 ≤ (1 + q ^ p) / 2 := by positivity
  have hroot := Real.rpow_lt_rpow hbase (show (1 + q ^ p) / 2 < 1 by linarith)
    (one_div_pos.mpr hp)
  simpa only [Real.one_rpow, scalarEnvelopeRoot] using hroot

theorem scalarEnvelope_denominator_pos {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (hq1 : q < 1) :
    0 < 2 * (1 - scalarEnvelopeRoot p q) := by
  have h := scalarEnvelopeRoot_lt_one hp hq hq1
  linarith

theorem failure_ne_zero {p K : ℝ} (hp : 1 ≤ p) (hK : 1 ≤ K)
    (x y z : ι → ℝ) (hf : hlawkaDeficit p K x y z < 0) :
    x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 := by
  have hfirst (u v w : ι → ℝ) (h : hlawkaDeficit p K u v w < 0) : u ≠ 0 := by
    intro hu
    subst u
    simp only [hlawkaDeficit, lpNorm_zero (zero_lt_one.trans_le hp), zero_add] at h
    have ht := lpNorm_add hp v w
    have hm := mul_nonneg (sub_nonneg.mpr hK)
      (show 0 ≤ lpNorm p v + lpNorm p w - lpNorm p (v + w) by linarith)
    nlinarith
  refine ⟨hfirst x y z hf, hfirst y x z ?_, hfirst z x y ?_⟩
  · rwa [hlawkaDeficit_swap_left]
  · rwa [hlawkaDeficit_swap_left, hlawkaDeficit_swap_right]

theorem normalized_failure_total_lt_one {p K : ℝ} (hp : 1 ≤ p) (hK : 0 ≤ K)
    (x y z : ι → ℝ) (hS : lpNorm p x + lpNorm p y + lpNorm p z = 1)
    (hf : hlawkaDeficit p K x y z < 0) : lpNorm p (x + y + z) < 1 := by
  rw [hlawkaDeficit_eq, tripleGap, hS] at hf
  have hprod := mul_nonneg hK (pairGapSum_nonneg hp x y z)
  linarith

theorem normalized_failure_ratio_lt_envelope {p K : ℝ} (hp : 1 < p) (hK : 1 ≤ K)
    (x y z : ι → ℝ) (hS : lpNorm p x + lpNorm p y + lpNorm p z = 1)
    (hf : hlawkaDeficit p K x y z < 0) :
    K < scalarEnvelope p (lpNorm p (x + y + z)) := by
  have hp0 := zero_lt_one.trans hp
  have hn := failure_ne_zero hp.le hK x y z hf
  have hq0 := lpNorm_nonneg p (x + y + z)
  have hq1 := normalized_failure_total_lt_one hp.le (by linarith) x y z hS hf
  have hP := normalized_pair_sum_le hp x y z hn.1 hn.2.1 hn.2.2 hS
  have hden := scalarEnvelope_denominator_pos hp0 hq0 hq1
  have hgap : 2 * (1 - scalarEnvelopeRoot p (lpNorm p (x + y + z))) ≤
      pairGapSum (lpNorm p) x y z := by
    dsimp only [pairGapSum, pairGap]
    linarith
  have hgap0 : 0 < pairGapSum (lpNorm p) x y z := hden.trans_le hgap
  have hR : K < (1 - lpNorm p (x + y + z)) / pairGapSum (lpNorm p) x y z := by
    rw [lt_div_iff₀ hgap0]
    rw [hlawkaDeficit_eq, tripleGap, hS] at hf
    linarith
  exact hR.trans_le (div_le_div_of_nonneg_left (by linarith) hden hgap)

/-- The envelope hypothesis at `q` confines the normalized total below `q`. -/
theorem normalized_failure_total_lt_q {p K q : ℝ} (hp : 1 < p) (hK : 1 ≤ K)
    (hq0 : 0 < q) (hq1 : q < 1) (henvelope : scalarEnvelope p q < K)
    (x y z : ι → ℝ) (hS : lpNorm p x + lpNorm p y + lpNorm p z = 1)
    (hf : hlawkaDeficit p K x y z < 0) :
    lpNorm p (x + y + z) < q := by
  have hT1 := normalized_failure_total_lt_one hp.le (by linarith) x y z hS hf
  have henv := normalized_failure_ratio_lt_envelope hp hK x y z hS hf
  by_contra hn
  have hle : q ≤ lpNorm p (x + y + z) := le_of_not_gt hn
  have hm := antitoneOn_scalarEnvelope hp.le
    (show q ∈ Set.Ico 0 1 from ⟨hq0.le, hq1⟩)
    (show lpNorm p (x + y + z) ∈ Set.Ico 0 1 from ⟨lpNorm_nonneg p _, hT1⟩) hle
  linarith

end Deficit

/-- Scaled normalization: singleton norms sum to 3, each at most the total,
and the total is below `3q`. -/
theorem scaled_failure {p K q : ℝ} (hp : 1 < p) (hK : 1 ≤ K)
    (hq0 : 0 < q) (hq1 : q < 1) (henvelope : scalarEnvelope p q < K)
    (x y z : Fin 3 → ℝ) (hf : hlawkaDeficit p K x y z < 0) :
    ∃ x y z : Fin 3 → ℝ, hlawkaDeficit p K x y z < 0 ∧
      lpNorm p x + lpNorm p y + lpNorm p z = 3 ∧
      lpNorm p x ≤ lpNorm p (x + y + z) ∧
      lpNorm p y ≤ lpNorm p (x + y + z) ∧
      lpNorm p z ≤ lpNorm p (x + y + z) ∧
      lpNorm p (x + y + z) < 3 * q := by
  have hp0 : 0 < p := by linarith
  obtain ⟨x, y, z, hf, hS, hxT, hyT, hzT⟩ := exists_normalized_failure hp0 hK x y z hf
  have hT := normalized_failure_total_lt_q hp hK hq0 hq1 henvelope x y z hS hf
  have h3 : |(3 : ℝ)| = 3 := abs_of_pos (by norm_num)
  have hsum : (3 : ℝ) • x + (3 : ℝ) • y + (3 : ℝ) • z = (3 : ℝ) • (x + y + z) := by
    rw [smul_add, smul_add]
  refine ⟨(3 : ℝ) • x, (3 : ℝ) • y, (3 : ℝ) • z, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hlawkaDeficit_smul hp0, h3]
    linarith
  · rw [lpNorm_smul hp0, lpNorm_smul hp0, lpNorm_smul hp0, h3]
    linarith
  · rw [hsum, lpNorm_smul hp0, lpNorm_smul hp0, h3]
    linarith
  · rw [hsum, lpNorm_smul hp0, lpNorm_smul hp0, h3]
    linarith
  · rw [hsum, lpNorm_smul hp0, lpNorm_smul hp0, h3]
    linarith
  · rw [hsum, lpNorm_smul hp0, h3]
    linarith


end HlawkaSchatten.DiagonalFailureBundle.Failure
namespace HlawkaSchatten.DiagonalFailureBundle
theorem orient_add (e : Equiv.Perm (Fin 3)) (s x y : Fin 3 → ℝ) :
    orient e s (x + y) = orient e s x + orient e s y := by
  ext i
  exact mul_add _ _ _
theorem lpNorm_orient (p : ℝ) (e : Equiv.Perm (Fin 3)) (s x : Fin 3 → ℝ)
    (hs : ∀ i, |s i| = 1) : lpNorm p (orient e s x) = lpNorm p x := by
  calc
    _ = lpNorm p (x ∘ e) := by simp [lpNorm, orient, hs, Real.norm_eq_abs]
    _ = _ := lpNorm_comp_equiv p x e
theorem hlawkaDeficit_orient (p K : ℝ) (e : Equiv.Perm (Fin 3)) (s x y z : Fin 3 → ℝ)
    (hs : ∀ i, |s i| = 1) :
    hlawkaDeficit p K (orient e s x) (orient e s y) (orient e s z) =
      hlawkaDeficit p K x y z := by
  simp only [hlawkaDeficit, ← orient_add, lpNorm_orient p e s _ hs]
end HlawkaSchatten.DiagonalFailureBundle
namespace HlawkaSchatten.DiagonalCutoff8
theorem norm_le_three_root_max {p : ℝ} (hp : 0 < p) (x : Fin 3 → ℝ)
    (i : Fin 3) (hi : ∀ j, |x j| ≤ |x i|) :
    lpNorm p x ≤ (3 : ℝ) ^ (1 / p) * |x i| := by
  have hsum : (∑ j, |x j| ^ p) ≤ 3 * |x i| ^ p := by
    calc
      _ ≤ ∑ _ : Fin 3, |x i| ^ p :=
        Finset.sum_le_sum fun j _ ↦ Real.rpow_le_rpow (abs_nonneg _) (hi j) hp.le
      _ = _ := by simp
  have h := Real.rpow_le_rpow
    (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg (x j)) p)
    hsum (one_div_nonneg.mpr hp.le)
  rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul (abs_nonneg (x i)), mul_one_div_cancel hp.ne', Real.rpow_one] at h
  simpa only [lpNorm, Real.norm_eq_abs] using h
end HlawkaSchatten.DiagonalCutoff8
namespace HlawkaSchatten.DiagonalRealBundle
theorem exists_ordered_indices (a : Fin 3 → ℝ) :
    ∃ j k l : Fin 3, j ≠ k ∧ j ≠ l ∧ k ≠ l ∧ a k ≤ a l ∧ a l ≤ a j := by
  by_cases h01 : a 0 ≤ a 1
  · by_cases h12 : a 1 ≤ a 2
    · exact ⟨2, 0, 1, by decide, by decide, by decide, h01, h12⟩
    · by_cases h02 : a 0 ≤ a 2
      · exact ⟨1, 0, 2, by decide, by decide, by decide, h02, le_of_not_ge h12⟩
      · exact ⟨1, 2, 0, by decide, by decide, by decide, le_of_not_ge h02, h01⟩
  · by_cases h02 : a 0 ≤ a 2
    · exact ⟨2, 1, 0, by decide, by decide, by decide, le_of_not_ge h01, h02⟩
    · by_cases h12 : a 1 ≤ a 2
      · exact ⟨0, 1, 2, by decide, by decide, by decide, h12, le_of_not_ge h02⟩
      · exact ⟨0, 2, 1, by decide, by decide, by decide, le_of_not_ge h12, le_of_not_ge h01⟩
end HlawkaSchatten.DiagonalRealBundle

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalRealBundle
open HlawkaSchatten.DiagonalFailureBundle
namespace HlawkaSchatten.DiagonalCutoff4

theorem exists_raw_failure {p q k : ℝ} (hp : 1 < p)
    (hq0 : 0 < q) (hq1 : q < 1) (hk : 1 ≤ k)
    (hlinear : k < cyclicConstant p) (henvelope : scalarEnvelope p q < cyclicConstant p)
    (x y z : Fin 3 → ℝ) (hf : hlawkaDeficit p (cyclicConstant p) x y z < 0) :
    ∃ X : Fin 3 → Fin 3 → ℝ, RawFrame p k (3*q) X ∧
      tripleDeficit p (cyclicConstant p) X < 0 := by
  obtain ⟨x,y,z,hf,hS,hxT,hyT,hzT,hTq⟩ :=
    Failure.scaled_failure hp (by linarith) hq0 (by linarith) henvelope x y z hf
  have hG0 := pairGapSum_nonneg hp.le x y z
  have hG : k*pairGapSum (lpNorm p) x y z+lpNorm p (x+y+z) < 3 := by
    have h := hf
    rw [hlawkaDeficit_eq,tripleGap,hS] at h
    have hmul := mul_le_mul_of_nonneg_right hlinear.le hG0
    linarith
  have hfail : lpNorm p (x+y+z)-k*(lpNorm p (y+z)+lpNorm p (x+z)+lpNorm p (x+y)) ≤ 3-6*k := by
    dsimp only [pairGapSum,pairGap] at hG
    nlinarith only [hG,congrArg (fun s : ℝ => k*s) hS]
  refine ⟨![x,y,z],?_,?_⟩
  · constructor
    · simpa [Fin.sum_univ_three] using hS
    · intro i
      fin_cases i
      · simpa [total_eq] using hxT
      · simpa [total_eq] using hyT
      · simpa [total_eq] using hzT
    · simp [total_eq]
      linarith only [hxT,hyT,hzT,hS]
    · simpa [total_eq] using hTq.le
    · simpa [total_eq,pair0,pair1,pair2,Fin.sum_univ_three] using hfail
  · exact hf

theorem signedPair_choose (X : Fin 3 → Fin 3 → ℝ) (i h : Fin 3) :
    signedPair X (fun i h => decide (0 ≤ pair X i h)) i h = |pair X i h| := by
  by_cases hh : 0 ≤ pair X i h
  · simp [signedPair,signValue,hh,abs_of_nonneg hh]
  · simp [signedPair,signValue,hh,abs_of_neg (lt_of_not_ge hh)]

theorem exists_ordered_chart {p k A d : ℝ} (hp : 0 < p) (hd : 0 ≤ d)
    (hdroot : d*(3 : ℝ)^(1/p) ≤ 1)
    (X : Fin 3 → Fin 3 → ℝ) (hX : RawFrame p k A X) :
    ∃ orders signs, OrderedChart p k A d X orders signs := by
  classical
  have hsort (i : Fin 3) : ∃ o : Fin 3 → Fin 3, Function.Bijective o ∧
      |pair X i (o 2)| ≤ |pair X i (o 1)| ∧ |pair X i (o 1)| ≤ |pair X i (o 0)| := by
    obtain ⟨j,k,l,hjk,hjl,hkl,hlo,hhi⟩ := exists_ordered_indices (fun h => |pair X i h|)
    let o : Fin 3 → Fin 3 := ![j,l,k]
    have hinj : Function.Injective o := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [o,Ne.symm hjk,Ne.symm hjl,Ne.symm hkl]
    exact ⟨o,hinj.bijective_of_finite,hlo,hhi⟩
  choose orders hperm hsmall hbig using hsort
  let signs : Fin 3 → Fin 3 → Bool := fun i h => decide (0 ≤ pair X i h)
  refine ⟨orders,signs,hX,hperm,?_,?_⟩
  · intro i
    have hmax (h : Fin 3) : |pair X i h| ≤ |pair X i (orders i 0)| := by
      obtain ⟨j,rfl⟩ := (hperm i).2 h
      fin_cases j
      · exact le_rfl
      · exact hbig i
      · exact (hsmall i).trans (hbig i)
    have hn := HlawkaSchatten.DiagonalCutoff8.norm_le_three_root_max hp (pair X i) (orders i 0) hmax
    have h1 := mul_le_mul_of_nonneg_left hn hd
    have h2 := mul_le_mul_of_nonneg_right hdroot (abs_nonneg (pair X i (orders i 0)))
    change d*lpNorm p (pair X i) ≤ signedPair X (fun i h => decide (0 ≤ pair X i h)) i (orders i 0)
    rw [signedPair_choose]
    nlinarith only [h1,h2]
  · intro i
    simp only [signs,signedPair_choose]
    exact ⟨abs_nonneg _,hsmall i,hbig i⟩

def transform (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (X : Fin 3 → Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ :=
  fun j h => signValue (s h)*X (r j) (c h)

theorem total_transform (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (X : Fin 3 → Fin 3 → ℝ) :
    total (transform r c s X) = fun h => signValue (s h)*total X (c h) := by
  ext h
  simp only [total,Finset.sum_apply,transform,← Finset.mul_sum]
  rw [Equiv.sum_comp r (fun j => X j (c h))]

theorem pair_transform (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (X : Fin 3 → Fin 3 → ℝ) (i : Fin 3) :
    pair (transform r c s X) i = fun h => signValue (s h)*pair X (r i) (c h) := by
  ext h
  simp only [pair,Pi.sub_apply,total_transform,transform]
  ring

theorem norm_transform (p : ℝ) (c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (x : Fin 3 → ℝ) :
    lpNorm p (fun h => signValue (s h)*x (c h)) = lpNorm p x := by
  calc
    _ = lpNorm p (x ∘ c) := by simp [lpNorm, Real.norm_eq_abs, abs_mul, abs_signValue]
    _ = _ := lpNorm_comp_equiv p x c

theorem rawFrame_transform {p k A : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    (hX : RawFrame p k A X) (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) :
    RawFrame p k A (transform r c s X) := by
  have hr (j : Fin 3) : lpNorm p (transform r c s X j)=lpNorm p (X (r j)) := norm_transform p c s _
  have ht : lpNorm p (total (transform r c s X))=lpNorm p (total X) := by
    rw [total_transform,norm_transform]
  have hp (i : Fin 3) : lpNorm p (pair (transform r c s X) i)=lpNorm p (pair X (r i)) := by
    rw [pair_transform,norm_transform]
  constructor
  · simp_rw [hr]
    rw [Equiv.sum_comp r (fun j => lpNorm p (X j))]
    exact hX.sum
  · intro j; rw [hr,ht]; exact hX.row_total (r j)
  · rw [ht]; exact hX.total_one
  · rw [ht]; exact hX.total_cap
  · simp_rw [ht,hp]
    rw [Equiv.sum_comp r (fun j => lpNorm p (pair X j))]
    exact hX.linear_failure

theorem signValue_beq_mul (a b : Bool) : signValue (a==b)*signValue b=signValue a := by
  cases a <;> cases b <;> norm_num [signValue]

theorem signedPair_transform (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (X : Fin 3 → Fin 3 → ℝ) (signs : Fin 3 → Fin 3 → Bool) (i h : Fin 3) :
    signedPair (transform r c s X) (fun i h => signs (r i) (c h)==s h) i h =
      signedPair X signs (r i) (c h) := by
  simp only [signedPair,pair_transform]
  rw [← mul_assoc,signValue_beq_mul]

theorem orderedChart_transform {p k A d : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    {orders : Fin 3 → Fin 3 → Fin 3} {signs : Fin 3 → Fin 3 → Bool}
    (hX : OrderedChart p k A d X orders signs)
    (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) :
    OrderedChart p k A d (transform r c s X)
      (fun i h => c.symm (orders (r i) h)) (fun i h => signs (r i) (c h)==s h) := by
  constructor
  · exact rawFrame_transform hX.raw r c s
  · intro i; exact c.symm.bijective.comp (hX.permutation (r i))
  · intro i
    rw [signedPair_transform,c.apply_symm_apply,pair_transform,norm_transform]
    exact hX.main (r i)
  · intro i
    simp only [signedPair_transform,c.apply_symm_apply]
    exact hX.ordered (r i)


def permutation3 : Fin 6 → Equiv.Perm (Fin 3) := ![
  Equiv.refl _, Equiv.swap 1 2, Equiv.swap 0 1,
  (Equiv.swap 1 2).trans (Equiv.swap 0 1),
  (Equiv.swap 0 1).trans (Equiv.swap 1 2), Equiv.swap 0 2]

theorem permutation_main_0 (o : Fin 3 → Fin 3) (ho : Function.Bijective o)
    (h0 : o 0=0) : o=![0,1,2] ∨ o=![0,2,1] := by
  revert o
  decide

theorem permutation_main_1 (o : Fin 3 → Fin 3) (ho : Function.Bijective o)
    (h0 : o 0=1) : o=![1,0,2] ∨ o=![1,2,0] := by
  revert o
  decide

theorem permutation_main_2 (o : Fin 3 → Fin 3) (ho : Function.Bijective o)
    (h0 : o 0=2) : o=![2,0,1] ∨ o=![2,1,0] := by
  revert o
  decide

theorem normalize_repeated_main (d : Fin 3 → Fin 3) (hd : ¬ Function.Injective d) :
    ∃ ri ci : Fin 6,
      (permutation3 ci).symm (d (permutation3 ri 0)) = 0 ∧
      (permutation3 ci).symm (d (permutation3 ri 1)) = 0 ∧
      ((permutation3 ci).symm (d (permutation3 ri 2)) = 0 ∨
        (permutation3 ci).symm (d (permutation3 ri 2)) = 1) := by
  revert d
  decide


end HlawkaSchatten.DiagonalCutoff4
namespace HlawkaSchatten.DiagonalCutoff4
theorem chart_maximal {p k A d : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    {orders : Fin 3 → Fin 3 → Fin 3} {signs : Fin 3 → Fin 3 → Bool}
    (hX : OrderedChart p k A d X orders signs) (i h : Fin 3) :
    |pair X i h| ≤ signedPair X signs i (orders i 0) := by
  obtain ⟨j,rfl⟩ := (hX.permutation i).2 h
  obtain ⟨h0,h1,h2⟩ := hX.ordered i
  rw [← abs_signedPair X signs i (orders i j)]
  fin_cases j
  · change |signedPair X signs i (orders i 0)| ≤ signedPair X signs i (orders i 0)
    rw [abs_of_nonneg ((h0.trans h1).trans h2)]
  · change |signedPair X signs i (orders i 1)| ≤ signedPair X signs i (orders i 0)
    rw [abs_of_nonneg (h0.trans h1)]
    exact h2
  · change |signedPair X signs i (orders i 2)| ≤ signedPair X signs i (orders i 0)
    rw [abs_of_nonneg h0]
    exact h1.trans h2
end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4

theorem positive_chart_nonnegative {p k A d : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    {orders : Fin 3 → Fin 3 → Fin 3}
    (hX : OrderedChart p k A d X orders (fun _ _ => true)) :
    ∀ i h, 0 ≤ pair X i h := by
  intro i h
  obtain ⟨j,rfl⟩ := (hX.permutation i).2 h
  have hh := hX.ordered i
  simp only [signedPair,signValue,Bool.true_eq,if_true,one_mul] at hh
  fin_cases j
  · exact (hh.1.trans hh.2.1).trans hh.2.2
  · exact hh.1.trans hh.2.1
  · exact hh.1

theorem positive_chart_tailratio {p k A d rho : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    {orders : Fin 3 → Fin 3 → Fin 3}
    (hX : OrderedChart p k A d X orders (fun _ _ => true))
    (hm : ∀ i, orders i 0=i)
    (hbig : ∀ i, pair X i (orders i 1) ≤ rho*pair X i i) :
    ∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i := by
  intro i h hih
  rw [abs_of_nonneg (positive_chart_nonnegative hX i h)]
  obtain ⟨j,rfl⟩ := (hX.permutation i).2 h
  have hh := hX.ordered i
  simp only [signedPair,signValue,Bool.true_eq,if_true,one_mul] at hh
  fin_cases j
  · exact (hih (hm i).symm).elim
  · exact hbig i
  · exact hh.2.1.trans (hbig i)

theorem positive_chart_frame {p k k' A d : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    {orders : Fin 3 → Fin 3 → Fin 3}
    (hX : OrderedChart p k A d X orders (fun _ _ => true))
    (hfine : RawFrame p k' A X) (hm : ∀ i, orders i 0=i) :
    Frame p k' A d X := by
  refine ⟨hfine.sum,hfine.row_total,hfine.total_one,hfine.total_cap,?_,?_,hfine.linear_failure⟩
  · intro i
    simpa only [signedPair,signValue,Bool.true_eq,if_true,one_mul,hm] using hX.main i
  · intro i h
    simpa only [signedPair,signValue,Bool.true_eq,if_true,one_mul,hm] using chart_maximal hX i h

theorem positive_tailratio_transform_back {rho : ℝ} (r : Equiv.Perm (Fin 3))
    (X : Fin 3 → Fin 3 → ℝ)
    (hh : ∀ i h, i ≠ h → |pair (transform r r (fun _ => true) X) i h| ≤
      rho*pair (transform r r (fun _ => true) X) i i) :
    ∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i := by
  intro i h hih
  have hne : r.symm i ≠ r.symm h := fun he => hih (r.symm.injective he)
  have hh := hh (r.symm i) (r.symm h) hne
  simpa only [pair_transform,signValue,Bool.true_eq,if_true,one_mul,r.apply_symm_apply] using hh

theorem rawFrame_weaken_k {p k k' A : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    (hp : 1 ≤ p) (hX : RawFrame p k A X) (hk : k' ≤ k) : RawFrame p k' A X := by
  have f := raw_linear_data hp X hX
  have hs : (∑ i, lpNorm p (pair X i)) ≤ 6 := by
    rw [Fin.sum_univ_three]
    have hh := f.sum
    linarith only [f.Ptriangle 0,f.Ptriangle 1,f.Ptriangle 2,hh]
  refine ⟨hX.sum,hX.row_total,hX.total_one,hX.total_cap,?_⟩
  have hh := mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hs)
  linarith only [hh,hX.linear_failure]

end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
open HlawkaSchatten.DiagonalFailureBundle HlawkaSchatten.DiagonalRealBundle
namespace HlawkaSchatten.DiagonalCutoff4

theorem first_main_root {p : ℝ} (hp : 4 ≤ p) :
    (37991/50000:ℝ)*(3:ℝ)^(1/p) ≤ 1 := by
  have hcap : (3:ℝ)^(1/4:ℝ) ≤ (50000/37991:ℝ) := by
    have h := rpow_le_of_pow_le (x := (3:ℝ)) (X := (50000/37991:ℝ))
      (by norm_num) (by norm_num) 1 4 (by norm_num) (by norm_num)
    simpa using h
  have hmono := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<4) hp)
  nlinarith only [hcap,hmono]

end HlawkaSchatten.DiagonalCutoff4


namespace HlawkaSchatten.DiagonalCutoff12
theorem norm_cap_of_power_budget {p a U : ℝ} (hp : 0 < p) (ha : 0 ≤ a)
    (hap : a ≤ p) (hU : 0 ≤ U) (b x : Fin 3 → ℝ)
    (hb0 : ∀ i, 0 ≤ b i) (hb1 : ∀ i, b i ≤ 1)
    (hx : ∀ i, |x i| ≤ U*b i) (hbudget : (∑ i, (b i)^a) ≤ 1) :
    lpNorm p x ≤ U := by
  have hs : (∑ i, (b i)^p) ≤ 1 :=
    (Finset.sum_le_sum fun i _ => Real.rpow_le_rpow_of_exponent_ge'
      (hb0 i) (hb1 i) ha hap).trans hbudget
  have hsum : (∑ i, ‖x i‖^p) ≤ U^p := by
    calc
      _ ≤ ∑ i, U^p*(b i)^p := by
        apply Finset.sum_le_sum
        intro i _
        rw [Real.norm_eq_abs, ← Real.mul_rpow hU (hb0 i)]
        exact Real.rpow_le_rpow (abs_nonneg _) (hx i) hp.le
      _ = U^p*(∑ i, (b i)^p) := by rw [Finset.mul_sum]
      _ ≤ U^p*1 := mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg hU p)
      _ = U^p := mul_one _
  have h := Real.rpow_le_rpow
    (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg (x i)) p)
    hsum (one_div_nonneg.mpr hp.le)
  rw [one_div, Real.rpow_rpow_inv hU hp.ne'] at h
  simpa only [lpNorm, one_div] using h
end HlawkaSchatten.DiagonalCutoff12
namespace HlawkaSchatten.DiagonalCutoff6
theorem norm_cap_power_sum {p a C : ℝ} (hp : 0 < p) (ha : 0 ≤ a)
    (hap : a ≤ p) (hC : 0 < C) (x : Fin 3 → ℝ)
    (hx : ∀ i, |x i| ≤ C) (hbudget : (∑ i, |x i|^a) ≤ C^a) :
    lpNorm p x ≤ C := by
  apply HlawkaSchatten.DiagonalCutoff12.norm_cap_of_power_budget hp ha hap hC.le
    (fun i => |x i|/C) x
  · intro i; positivity
  · intro i; exact (div_le_one hC).mpr (hx i)
  · intro i; rw [mul_div_cancel₀ _ hC.ne']
  · simp_rw [Real.div_rpow (abs_nonneg _) hC.le]
    rw [← Finset.sum_div]
    exact (div_le_one (Real.rpow_pos_of_pos hC a)).mpr hbudget
end HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.DiagonalConstruction
theorem cyclicA_pos {p t : ℝ} (ht : 0 ≤ t) : 0 < cyclicA p t := by
  unfold cyclicA
  exact Real.rpow_pos_of_pos (by positivity) _

/-- The cyclic pair-sum norm is nonneg. -/
theorem cyclicB_nonneg (p t : ℝ) : 0 ≤ cyclicB p t := by
  unfold cyclicB
  positivity

/-- Raising `cyclicA` to the `p`-th power recovers `t^p + 2`. -/
theorem cyclicA_rpow {p t : ℝ} (hp : 0 < p) (ht : 0 ≤ t) :
    cyclicA p t ^ p = t ^ p + 2 := by
  rw [cyclicA, ← Real.rpow_mul (by positivity : 0 ≤ t ^ p + 2),
    one_div_mul_cancel hp.ne', Real.rpow_one]

/-- Raising `cyclicB` to the `p`-th power recovers `2|1-t|^p + 2^p`. -/
theorem cyclicB_rpow {p : ℝ} (hp : 0 < p) (t : ℝ) :
    cyclicB p t ^ p = 2 * |1 - t| ^ p + (2 : ℝ) ^ p := by
  rw [cyclicB, ← Real.rpow_mul (by positivity :
    0 ≤ 2 * |1 - t| ^ p + (2 : ℝ) ^ p), one_div_mul_cancel hp.ne', Real.rpow_one]

/-- The denominator of the cyclic ratio is strictly positive for `p > 1`. -/
theorem cyclic_denominator_pos {p t : ℝ} (hp : 1 < p) (ht : 0 ≤ t) :
    0 < 6 * cyclicA p t - 3 * cyclicB p t := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have habs : |1 - t| ^ p ≤ 1 + t ^ p := by
    rcases le_total t 1 with h | h
    · have hpow := Real.rpow_le_rpow (abs_nonneg (1 - t))
        (show |1 - t| ≤ 1 by rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith) hp0.le
      rw [Real.one_rpow] at hpow
      linarith [Real.rpow_nonneg ht p]
    · have hpow := Real.rpow_le_rpow (abs_nonneg (1 - t))
        (show |1 - t| ≤ t by rw [abs_of_nonpos (sub_nonpos.mpr h)]; linarith) hp0.le
      linarith
  have htwo : (2 : ℝ) < (2 : ℝ) ^ p := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hp
  have hlt : cyclicB p t ^ p < (2 * cyclicA p t) ^ p := by
    rw [cyclicB_rpow hp0, Real.mul_rpow (by norm_num) (cyclicA_pos ht).le,
      cyclicA_rpow hp0 ht]
    nlinarith [Real.rpow_nonneg ht p]
  have h := (Real.rpow_lt_rpow_iff (cyclicB_nonneg p t)
    (mul_nonneg (by norm_num) (cyclicA_pos ht).le) hp0).mp hlt
  linarith

/-- `cyclicA p` is continuous in `t`. -/
theorem continuous_cyclicA {p : ℝ} (hp : 0 < p) : Continuous (cyclicA p) := by
  exact ((Real.continuous_rpow_const hp.le).add continuous_const).rpow_const
    (fun _ ↦ Or.inr (one_div_nonneg.mpr hp.le))

/-- `cyclicB p` is continuous in `t`. -/
theorem continuous_cyclicB {p : ℝ} (hp : 0 < p) : Continuous (cyclicB p) := by
  apply Continuous.rpow_const _ (fun _ ↦ Or.inr (one_div_nonneg.mpr hp.le))
  exact (continuous_const.mul
    ((continuous_const.sub continuous_id).abs.rpow_const
      (fun _ ↦ Or.inr hp.le))).add continuous_const

/-- `cyclicRatio p` is continuous on `[0, ∞)`. -/
theorem continuousOn_cyclicRatio {p : ℝ} (hp : 1 < p) :
    ContinuousOn (cyclicRatio p) (Set.Ici 0) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  apply ContinuousOn.div
  · exact ((continuous_const.mul (continuous_cyclicA hp0)).sub
      (continuous_const.mul (continuous_const.sub continuous_id).abs)).continuousOn
  · exact ((continuous_const.mul (continuous_cyclicA hp0)).sub
      (continuous_const.mul (continuous_cyclicB hp0))).continuousOn
  · intro t ht
    exact (cyclic_denominator_pos hp ht).ne'

/-- The cyclic constant is attained at some `t ∈ [1/2, 2]`. -/
theorem cyclic_maximum_attained {p : ℝ} (hp : 1 < p) :
    ∃ t ∈ Set.Icc (1 / 2 : ℝ) 2, cyclicRatio p t = cyclicConstant p := by
  have hc := (continuousOn_cyclicRatio hp).mono
    (show Set.Icc (1 / 2 : ℝ) 2 ⊆ Set.Ici 0 from fun t ht ↦ by
      simp only [Set.mem_Ici]; linarith [ht.1])
  obtain ⟨t, ht, heq⟩ := isCompact_Icc.exists_sSup_image_eq
    (Set.nonempty_Icc.mpr (by norm_num : (1 / 2 : ℝ) ≤ 2)) hc
  exact ⟨t, ht, heq.symm⟩

/-- Every cyclic ratio on `[1/2, 2]` is at most `cyclicConstant p`. -/
theorem cyclicRatio_le_constant {p t : ℝ} (hp : 1 < p)
    (ht : t ∈ Set.Icc (1 / 2 : ℝ) 2) : cyclicRatio p t ≤ cyclicConstant p := by
  have hc := (continuousOn_cyclicRatio hp).mono
    (show Set.Icc (1 / 2 : ℝ) 2 ⊆ Set.Ici 0 from fun s hs ↦ by
      simp only [Set.mem_Ici]; linarith [hs.1])
  exact le_csSup (isCompact_Icc.image_of_continuousOn hc).bddAbove
    (Set.mem_image_of_mem (cyclicRatio p) ht)

/-- At `t = 2`, the cyclic ratio equals 1. -/
theorem cyclicRatio_two (p : ℝ) : cyclicRatio p 2 = 1 := by
  have hA : 0 < cyclicA p 2 := cyclicA_pos (by norm_num)
  have hB : cyclicB p 2 = cyclicA p 2 := by
    norm_num [cyclicA, cyclicB, add_comm]
  rw [cyclicRatio, hB]
  norm_num only [sub_self, abs_zero, mul_zero, sub_zero]
  have hden : 6 * cyclicA p 2 - 3 * cyclicA p 2 = 3 * cyclicA p 2 := by ring
  rw [hden, div_self (by positivity)]

/-- The cyclic constant is at least 1. -/
theorem one_le_cyclicConstant {p : ℝ} (hp : 1 < p) : 1 ≤ cyclicConstant p := by
  rw [← cyclicRatio_two p]
  exact cyclicRatio_le_constant hp (by norm_num)


end HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.DiagonalCutoff4

theorem cyclicA_eq_norm {p t : ℝ} (ht : 0 ≤ t) :
    cyclicA p t = lpNorm p ![t,1,1] := by
  simp only [cyclicA,lpNorm,Fin.sum_univ_three]
  congr 1
  change t^p+2=‖t‖^p+‖(1:ℝ)‖^p+‖(1:ℝ)‖^p
  simp [Real.norm_eq_abs,abs_of_nonneg ht]
  ring

theorem cyclicB_eq_norm (p t : ℝ) :
    cyclicB p t = lpNorm p ![2,1-t,1-t] := by
  simp only [cyclicB,lpNorm,Fin.sum_univ_three]
  congr 1
  change 2*|1-t|^p+2^p=‖(2:ℝ)‖^p+‖1-t‖^p+‖1-t‖^p
  norm_num only [Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
  ring

/-- A witness bound retaining the small positive tails in the pair norm. -/
theorem cyclicConstant_lower_from_bounds {p k t AU CU BL : ℝ}
    (hp : 1 < p) (ht : t ∈ Set.Icc (1/2 : ℝ) 2) (hk : 1/2 ≤ k)
    (hA : cyclicA p t ≤ AU) (hC : (3 : ℝ)^(1/p) ≤ CU) (hB : BL ≤ cyclicB p t)
    (hmargin : (6*k-3)*AU+CU*(2-t) < 3*k*BL) :
    k < cyclicConstant p := by
  have hden := cyclic_denominator_pos hp (show 0 ≤ t by linarith [ht.1])
  have h1 := mul_le_mul_of_nonneg_left hA (show 0 ≤ 6*k-3 by linarith)
  have h2 := mul_le_mul_of_nonneg_right hC (show 0 ≤ 2-t by linarith [ht.2])
  have h3 := mul_le_mul_of_nonneg_left hB (show 0 ≤ 3*k by linarith)
  have hratio : k < cyclicRatio p t := by
    rw [cyclicRatio,abs_of_nonneg (show 0 ≤ 2-t by linarith [ht.2]),lt_div_iff₀ hden]
    nlinarith only [h1,h2,h3,hmargin]
  exact hratio.trans_le (cyclicRatio_le_constant hp ht)

/-- An affine supporting line for the singleton norm and a uniform pair cap
give a one-dimensional interval bound for the cyclic quotient. -/
theorem cyclicRatio_upper_from_affine {p t K alpha beta CL BU : ℝ}
    (hp : 1 < p) (ht : t ∈ Set.Icc (1/2 : ℝ) 2) (hK : 1/2 ≤ K)
    (hA : alpha*t+beta ≤ cyclicA p t) (hC : CL ≤ (3 : ℝ)^(1/p))
    (hB : cyclicB p t ≤ BU)
    (hmargin : 3*K*BU ≤ (6*K-3)*(alpha*t+beta)+CL*(2-t)) :
    cyclicRatio p t ≤ K := by
  have hden := cyclic_denominator_pos hp (show 0 ≤ t by linarith [ht.1])
  have h1 := mul_le_mul_of_nonneg_left hA (show 0 ≤ 6*K-3 by linarith)
  have h2 := mul_le_mul_of_nonneg_right hC (show 0 ≤ 2-t by linarith [ht.2])
  have h3 := mul_le_mul_of_nonneg_left hB (show 0 ≤ 3*K by linarith)
  rw [cyclicRatio,abs_of_nonneg (show 0 ≤ 2-t by linarith [ht.2]),div_le_iff₀ hden]
  nlinarith only [h1,h2,h3,hmargin]

theorem cyclicConstant_upper_of_ratios {p K : ℝ} (hp : 1 < p)
    (h : ∀ t ∈ Set.Icc (1/2 : ℝ) 2, cyclicRatio p t ≤ K) :
    cyclicConstant p ≤ K := by
  obtain ⟨t,ht,he⟩ := cyclic_maximum_attained hp
  rw [← he]
  exact h t ht

theorem cyclicA_cap_from_power {p a t C : ℝ}
    (hp : 0 < p) (ha : 0 ≤ a) (hap : a ≤ p)
    (ht : 0 ≤ t) (htC : t ≤ C) (hC : 1 ≤ C)
    (hbudget : t^a+2 ≤ C^a) : cyclicA p t ≤ C := by
  rw [cyclicA_eq_norm ht]
  apply norm_cap_power_sum hp ha hap (by linarith)
  · intro i; fin_cases i <;> simp [abs_of_nonneg ht] <;> linarith
  · simp [Fin.sum_univ_three,abs_of_nonneg ht]
    nlinarith only [hbudget]

theorem cyclicB_cap_from_power {p a t H C : ℝ}
    (hp : 0 < p) (ha : 0 ≤ a) (hap : a ≤ p)
    (hH : 0 ≤ H) (hHC : H ≤ C) (hC : 2 ≤ C) (ht : |1-t| ≤ H)
    (hbudget : (2 : ℝ)^a+2*H^a ≤ C^a) : cyclicB p t ≤ C := by
  rw [cyclicB_eq_norm]
  apply norm_cap_power_sum hp ha hap (by linarith)
  · intro i; fin_cases i <;> simp <;> linarith
  · have htail := Real.rpow_le_rpow (abs_nonneg (1-t)) ht ha
    simp [Fin.sum_univ_three]
    nlinarith only [htail,hbudget]

end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option exponentiation.threshold 40000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle
namespace HlawkaSchatten.DiagonalCutoff4
abbrev Matrix3 := Fin 3 → Fin 3 → ℝ
end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4
theorem lpNorm_antitone_exponent_three {p q : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (X : Fin 3 → ℝ) : lpNorm q X ≤ lpNorm p X := by
  by_cases hX : X = 0
  · simp [hX,lpNorm_zero (show 0 < p by linarith),lpNorm_zero (show 0 < q by linarith)]
  have hp₀ : 0 < p := by linarith
  have hN := lpNorm_pos hp₀ hX
  apply HlawkaSchatten.DiagonalCutoff12.norm_cap_of_power_budget (a := p)
    (hp₀.trans_le hpq) hp₀.le hpq hN.le (fun i => |X i| / lpNorm p X) X
  · intro i; positivity
  · intro i; apply (div_le_one hN).mpr
    simpa only [Real.norm_eq_abs] using norm_apply_le_lpNorm hp X i
  · intro i; rw [mul_div_cancel₀ _ hN.ne']
  · simp_rw [Real.div_rpow (abs_nonneg _) hN.le, ← Finset.sum_div]
    rw [lpNorm_rpow hp₀]
    simp only [Real.norm_eq_abs]
    have hm : (∑ i : Fin 3, |X i| ^ p) ≠ 0 := by
      rw [← show lpNorm p X ^ p = ∑ i : Fin 3, |X i| ^ p by simpa [Real.norm_eq_abs] using lpNorm_rpow hp₀ X]
      positivity
    rw [div_self hm]


end HlawkaSchatten.DiagonalCutoff4

end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false

private theorem rpow_chord_upper {m M x r : ℝ} (hm : 0≤m) (hx : m≤x) (hX : x≤M)
    (hmm : m<M) (hr : 1≤r) :
    (M-m)*x^r≤(M-x)*m^r+(x-m)*M^r := by
  let a := (M-x)/(M-m)
  let b := (x-m)/(M-m)
  have hpos := sub_pos.mpr hmm
  have ha : 0≤a := div_nonneg (sub_nonneg.mpr hX) hpos.le
  have hb : 0≤b := div_nonneg (sub_nonneg.mpr hx) hpos.le
  have hab : a+b=1 := by
    dsimp [a,b]
    field_simp
    ring
  have hmix : a • m+b • M=x := by
    simp only [smul_eq_mul,a,b]
    field_simp
    ring
  have H := (convexOn_rpow hr).2 (show m∈Set.Ici 0 from hm)
    (show M∈Set.Ici 0 from hm.trans hmm.le) ha hb hab
  rw [hmix] at H
  simp only [smul_eq_mul] at H
  calc
    (M-m)*x^r ≤ (M-m)*(a*m^r+b*M^r) := mul_le_mul_of_nonneg_left H hpos.le
    _ = (M-x)*m^r+(x-m)*M^r := by
      dsimp [a,b]
      field_simp

private theorem replicated_moment_upper {m M x y r : ℝ} (hm : 0≤m)
    (hx : m≤x) (hX : x≤M) (hy : m≤y) (hY : y≤M)
    (hmm : m<M) (hr : 1≤r) (hS : x+2*y=1) (hT : M+2*m=1) :
    x^r+2*y^r≤M^r+2*m^r := by
  have hpos := sub_pos.mpr hmm
  have hc := rpow_chord_upper hm hx hX hmm hr
  have hd := rpow_chord_upper hm hy hY hmm hr
  suffices (M-m)*(x^r+2*y^r)≤(M-m)*(M^r+2*m^r) by
    exact le_of_mul_le_mul_left this hpos
  have h1 : (M-x)+2*(M-y)=2*(M-m) := by linarith only [hS,hT]
  have h2 : (x-m)+2*(y-m)=M-m := by linarith only [hS,hT]
  calc
    (M-m)*(x^r+2*y^r) ≤ ((M-x)*m^r+(x-m)*M^r)+2*((M-y)*m^r+(y-m)*M^r) := by
      nlinarith only [hc,hd]
    _ = ((M-x)+2*(M-y))*m^r+((x-m)+2*(y-m))*M^r := by ring
    _ = (M-m)*(M^r+2*m^r) := by rw [h1,h2]; ring

private theorem replicated_moment_lower {x y r : ℝ} (hx : 0≤x) (hy : 0≤y)
    (hr : 1≤r) (hS : x+2*y=1) : 3*(1/3:ℝ)^r≤x^r+2*y^r := by
  have H := (convexOn_rpow hr).2 (show x∈Set.Ici 0 from hx)
    (show y∈Set.Ici 0 from hy) (by norm_num : (0:ℝ)≤1/3) (by norm_num : (0:ℝ)≤2/3)
    (by norm_num : (1/3:ℝ)+2/3=1)
  have hmix : (1/3:ℝ) • x+(2/3:ℝ) • y=(1/3:ℝ) := by
    simp only [smul_eq_mul]
    linarith only [hS]
  rw [hmix] at H
  simp only [smul_eq_mul] at H
  linarith only [H]

private theorem cyclic_power_ratios {a b t : ℝ} (ha : 1<a) (hab : a≤b)
    (ht : t∈Set.Icc (1/2:ℝ) 2) :
    (3:ℝ)/((3:ℝ)^(b/a)) ≤ (t^b+2)/(t^a+2)^(b/a) ∧
      (t^b+2)/(t^a+2)^(b/a) ≤ (2*|1-t|^b+(2:ℝ)^b)/(2*|1-t|^a+(2:ℝ)^a)^(b/a) := by
  have ha₀ : 0<a := by linarith only [ha]
  have ht₀ : 0≤t := by linarith only [ht.1]
  let v := t^a
  let w := |1-t|^a
  let u := (2:ℝ)^a
  let A := v+2
  let B := 2*w+u
  have hv : 0≤v := Real.rpow_nonneg ht₀ _
  have hw : 0≤w := Real.rpow_nonneg (abs_nonneg _) _
  have hu₂ : 2≤u := by
    simpa [u] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) ha.le
  have hu : 0≤u := by linarith only [hu₂]
  have hA : 0<A := by dsimp [A]; linarith only [hv]
  have hB : 0<B := by dsimp [B]; linarith only [hw,hu₂]
  have hAbs1 : |1-t|≤1 := abs_le.mpr ⟨by linarith only [ht.2],by linarith only [ht₀]⟩
  have hAbsT : |1-t|≤t := abs_le.mpr ⟨by linarith,by linarith only [ht.1]⟩
  have hw₁ : w≤1 := by simpa [w] using Real.rpow_le_rpow (abs_nonneg _) hAbs1 ha₀.le
  have hwv : w≤v := Real.rpow_le_rpow (abs_nonneg _) hAbsT ha₀.le
  have hwv₂ : w*v≤u := by
    dsimp [w,v,u]
    rw [← Real.mul_rpow (abs_nonneg _) ht₀]
    exact Real.rpow_le_rpow (mul_nonneg (abs_nonneg _) ht₀)
      ((mul_le_mul_of_nonneg_right hAbs1 ht₀).trans (by simpa using ht.2)) ha₀.le
  have h2w : 2*w≤u*v :=
    (mul_le_mul_of_nonneg_left hwv (by norm_num)).trans (mul_le_mul_of_nonneg_right hu₂ hv)
  have hmV : w/B≤v/A := (div_le_div_iff₀ hB hA).2 (by
    dsimp [A,B]
    nlinarith only [h2w,mul_nonneg hw hv])
  have hmOne : w/B≤1/A := (div_le_div_iff₀ hB hA).2 (by
    dsimp [A,B]
    nlinarith only [hwv₂])
  have hMV : v/A≤u/B := (div_le_div_iff₀ hA hB).2 (by
    dsimp [A,B]
    nlinarith only [hwv₂])
  have hMOne : 1/A≤u/B := (div_le_div_iff₀ hA hB).2 (by
    dsimp [A,B]
    nlinarith only [hw₁,hu₂,mul_nonneg hu hv])
  have hr : 1≤b/a := (le_div_iff₀ ha₀).2 (by simpa using hab)
  have hmeet : w/B<u/B := (div_lt_div_iff_of_pos_right hB).2 (by linarith only [hw₁,hu₂])
  have hS : v/A+2*(1/A)=1 := by dsimp [A]; field_simp
  have hT : u/B+2*(w/B)=1 := by dsimp [B]; field_simp; ring
  have hL := replicated_moment_lower (div_nonneg hv hA.le)
    (one_div_nonneg.mpr hA.le) hr hS
  have hU := replicated_moment_upper (div_nonneg hw hB.le) hmV hMV hmOne hMOne hmeet hr hS hT
  have hMul : a*(b/a)=b := by field_simp
  have hv' : v^(b/a)=t^b := by dsimp [v]; rw [← Real.rpow_mul ht₀,hMul]
  have hw' : w^(b/a)=|1-t|^b := by dsimp [w]; rw [← Real.rpow_mul (abs_nonneg _),hMul]
  have hu' : u^(b/a)=(2:ℝ)^b := by dsimp [u]; rw [← Real.rpow_mul (by norm_num : (0:ℝ)≤2),hMul]
  rw [Real.div_rpow (by norm_num : (0:ℝ)≤1) (by norm_num : (0:ℝ)≤3),Real.one_rpow] at hL
  rw [Real.div_rpow hv hA.le, Real.div_rpow (by norm_num : (0:ℝ)≤1) hA.le, Real.one_rpow,hv'] at hL hU
  rw [Real.div_rpow hu hB.le,Real.div_rpow hw hB.le,hw',hu'] at hU
  constructor
  · simpa only [← mul_div_assoc,mul_one,← add_div] using hL
  · simpa only [← mul_div_assoc,mul_one,← add_div,add_comm ((2:ℝ)^b)] using hU

private theorem rpow_from_exponent {a b x : ℝ} (ha : a≠0) (hx : 0≤x) :
    x^b=(x^a)^(b/a) := by
  rw [← Real.rpow_mul hx]
  congr 1
  field_simp

private theorem cyclic_uniform_power {p : ℝ} (hp : 0<p) : ((3:ℝ)^(1/p))^p=3 := by
  rw [← Real.rpow_mul (by norm_num : (0:ℝ)≤3),one_div_mul_cancel hp.ne',Real.rpow_one]

private theorem cyclic_pair_pos (p t : ℝ) : 0<cyclicB p t := by
  unfold cyclicB
  positivity

private theorem cyclic_normalized_comparisons {a b t : ℝ} (ha : 1<a) (hab : a≤b)
    (ht : t∈Set.Icc (1/2:ℝ) 2) :
    (3:ℝ)^(1/b)/cyclicA b t≤(3:ℝ)^(1/a)/cyclicA a t ∧
      cyclicB a t/cyclicA a t≤cyclicB b t/cyclicA b t := by
  have ha₀ : 0<a := by linarith only [ha]
  have hb₀ : 0<b := ha₀.trans_le hab
  have ht₀ : 0≤t := by linarith only [ht.1]
  have hAa := cyclicA_pos (p:=a) ht₀
  have hAb := cyclicA_pos (p:=b) ht₀
  have hBa := cyclic_pair_pos a t
  have hBb := cyclic_pair_pos b t
  have hCa : 0<(3:ℝ)^(1/a) := by positivity
  have hCb : 0<(3:ℝ)^(1/b) := by positivity
  have hARow : (cyclicA b t/cyclicA a t)^b=(t^b+2)/(t^a+2)^(b/a) := by
    have hAden : (cyclicA a t)^b=(t^a+2)^(b/a) := by
      rw [rpow_from_exponent ha₀.ne' hAa.le,cyclicA_rpow ha₀ ht₀]
    rw [Real.div_rpow hAb.le hAa.le,cyclicA_rpow hb₀ ht₀,hAden]
  have hBPair : (cyclicB b t/cyclicB a t)^b=
      (2*|1-t|^b+(2:ℝ)^b)/(2*|1-t|^a+(2:ℝ)^a)^(b/a) := by
    have hBden : (cyclicB a t)^b=(2*|1-t|^a+(2:ℝ)^a)^(b/a) := by
      rw [rpow_from_exponent ha₀.ne' hBa.le,cyclicB_rpow ha₀]
    rw [Real.div_rpow hBb.le hBa.le,cyclicB_rpow hb₀,hBden]
  have hCUniform : ((3:ℝ)^(1/b)/(3:ℝ)^(1/a))^b=3/(3:ℝ)^(b/a) := by
    have hCden : ((3:ℝ)^(1/a))^b=(3:ℝ)^(b/a) := by
      rw [rpow_from_exponent ha₀.ne' hCa.le,cyclic_uniform_power ha₀]
    rw [Real.div_rpow hCb.le hCa.le,cyclic_uniform_power hb₀,hCden]
  have hP := cyclic_power_ratios ha hab ht
  have hCtoA := (Real.rpow_le_rpow_iff (div_nonneg hCb.le hCa.le)
    (div_nonneg hAb.le hAa.le) hb₀).1 (by rw [hCUniform,hARow]; exact hP.1)
  have hAtoB := (Real.rpow_le_rpow_iff (div_nonneg hAb.le hAa.le)
    (div_nonneg hBb.le hBa.le) hb₀).1 (by rw [hARow,hBPair]; exact hP.2)
  constructor
  · apply (div_le_div_iff₀ hAb hAa).2
    have H := (div_le_div_iff₀ hCa hAa).1 hCtoA
    simpa only [mul_comm] using H
  · apply (div_le_div_iff₀ hAa hAb).2
    have H := (div_le_div_iff₀ hAa hBa).1 hAtoB
    simpa only [mul_comm] using H

private theorem cyclic_normalized_denominator {p t : ℝ} (hp : 1<p) (ht : 0≤t) :
    0<2-cyclicB p t/cyclicA p t :=
  sub_pos.mpr ((div_lt_iff₀ (cyclicA_pos ht)).2 (by linarith only [cyclic_denominator_pos hp ht]))

private theorem cyclic_normalized_numerator {p t : ℝ} (hp : 1<p) (ht : t∈Set.Icc (1/2:ℝ) 2) :
    0≤1-((3:ℝ)^(1/p)/cyclicA p t)*(|2-t|/3) := by
  have hp₀ : 0<p := by linarith only [hp]
  have ht₀ : 0≤t := by linarith only [ht.1]
  have hA := cyclicA_pos (p:=p) ht₀
  have hPow : (2:ℝ)≤(2:ℝ)^p := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) hp.le
  have hMain : (3:ℝ)^(1/p)≤2*cyclicA p t := by
    apply (Real.rpow_le_rpow_iff (by positivity) (by positivity) hp₀).1
    rw [cyclic_uniform_power hp₀,Real.mul_rpow (by norm_num : (0:ℝ)≤2) hA.le,cyclicA_rpow hp₀ ht₀]
    calc
      (3:ℝ)≤2*2 := by norm_num
      _≤(2:ℝ)^p*(t^p+2) := mul_le_mul hPow
        (by linarith only [Real.rpow_nonneg ht₀ p]) (by norm_num) (by positivity)
  have hDist : |2-t|≤3/2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr ht.2)]
    linarith only [ht.1]
  apply sub_nonneg.mpr
  rw [div_mul_div_comm]
  apply (div_le_iff₀ (by positivity)).2
  have H := mul_le_mul hMain hDist (abs_nonneg _) (by positivity)
  linarith only [H]

private theorem cyclic_normalized_ratio {p t : ℝ} (hp : 1<p) (ht : 0≤t) :
    cyclicRatio p t=
      (1-((3:ℝ)^(1/p)/cyclicA p t)*(|2-t|/3))/(2-cyclicB p t/cyclicA p t) := by
  have hA := cyclicA_pos (p:=p) ht
  have hD := cyclic_denominator_pos hp ht
  have hD' : 0<2*cyclicA p t-cyclicB p t := by linarith only [hD]
  have hDEq : 6*cyclicA p t-3*cyclicB p t=3*(2*cyclicA p t-cyclicB p t) := by ring
  have hNormD : 2-cyclicB p t/cyclicA p t=(2*cyclicA p t-cyclicB p t)/cyclicA p t := by
    field_simp [hA.ne'] <;> ring
  have hNormN : 1-((3:ℝ)^(1/p)/cyclicA p t)*(|2-t|/3)=
      (3*cyclicA p t-(3:ℝ)^(1/p)*|2-t|)/(3*cyclicA p t) := by
    field_simp [hA.ne'] <;> ring
  rw [cyclicRatio,hDEq,hNormD,hNormN]
  field_simp [hA.ne',hD'.ne'] <;> ring

theorem cyclicRatio_monotone_exponent {a b t : ℝ} (ha : 1<a) (hab : a≤b)
    (ht : t∈Set.Icc (1/2:ℝ) 2) : cyclicRatio a t≤cyclicRatio b t := by
  have hb := ha.trans_le hab
  have ht₀ : 0≤t := by linarith only [ht.1]
  obtain ⟨hC,hB⟩ := cyclic_normalized_comparisons ha hab ht
  rw [cyclic_normalized_ratio ha ht₀,cyclic_normalized_ratio hb ht₀]
  have hDist : 0≤|2-t|/3 := by positivity
  have hNum := sub_le_sub_left (mul_le_mul_of_nonneg_right hC hDist) (1:ℝ)
  have hDen := sub_le_sub_left hB (2:ℝ)
  exact (div_le_div_of_nonneg_right hNum (cyclic_normalized_denominator ha ht₀).le).trans
    (div_le_div_of_nonneg_left ((cyclic_normalized_numerator ha ht).trans hNum)
      (cyclic_normalized_denominator hb ht₀) hDen)

theorem cyclicConstant_monotone_exponent {a b : ℝ} (ha : 1<a) (hab : a≤b) :
    cyclicConstant a≤cyclicConstant b := by
  obtain ⟨t,ht,he⟩ := cyclic_maximum_attained ha
  rw [← he]
  exact (cyclicRatio_monotone_exponent ha hab ht).trans (cyclicRatio_le_constant (ha.trans_le hab) ht)


end HlawkaSchatten.MiddlePrimal

end

section

open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def logScale : ℕ := 10^32

private theorem logScale_pos : 0<logScale := by decide

private theorem logScale_real_pos : 0<(logScale:ℝ) := by exact_mod_cast logScale_pos

def ceilDiv (a b : ℕ) : ℕ := (a+b-1)/b

private theorem le_ceilDiv_mul (a b : ℕ) (hb : 0<b) : a≤ceilDiv a b*b := by
  have h₁ := Nat.mod_lt (a+b-1) hb
  have h₂ := Nat.mod_add_div' (a+b-1) b
  unfold ceilDiv
  omega

private theorem floorDiv_real (a b : ℕ) (hb : 0<b) :
    ((a/b:ℕ):ℝ)≤(a:ℝ)/b := by
  rw [le_div_iff₀ (show (0:ℝ)<b by exact_mod_cast hb)]
  exact_mod_cast Nat.div_mul_le_self a b

private theorem ceilDiv_real (a b : ℕ) (hb : 0<b) :
    (a:ℝ)/b≤(ceilDiv a b:ℝ) := by
  rw [div_le_iff₀ (show (0:ℝ)<b by exact_mod_cast hb)]
  exact_mod_cast le_ceilDiv_mul a b hb

private noncomputable abbrev logScaled (a : ℕ) : ℝ := (a:ℝ)/logScale

private theorem scaledFloor (a b : ℕ) (hb : 0<b) :
    logScaled (a*logScale/b)≤(a:ℝ)/b := by
  calc
    _ ≤ (((a*logScale:ℕ):ℝ)/b)/logScale :=
      div_le_div_of_nonneg_right (floorDiv_real (a*logScale) b hb) logScale_real_pos.le
    _ = _ := by push_cast; field_simp [logScale_real_pos.ne']

private theorem scaledCeil (a b : ℕ) (hb : 0<b) :
    (a:ℝ)/b≤logScaled (ceilDiv (a*logScale) b) := by
  calc
    _ = (((a*logScale:ℕ):ℝ)/b)/logScale := by
      push_cast
      field_simp [logScale_real_pos.ne']
    _ ≤ _ := div_le_div_of_nonneg_right (ceilDiv_real (a*logScale) b hb) logScale_real_pos.le

private theorem scaledFloorMul (a b : ℕ) :
    logScaled (a*b/logScale)≤logScaled a*logScaled b := by
  calc
    _ ≤ (((a*b:ℕ):ℝ)/logScale)/logScale :=
      div_le_div_of_nonneg_right (floorDiv_real (a*b) logScale logScale_pos) logScale_real_pos.le
    _ = _ := by push_cast; ring

private theorem scaledCeilMul (a b : ℕ) :
    logScaled a*logScaled b≤logScaled (ceilDiv (a*b) logScale) := by
  calc
    _ = (((a*b:ℕ):ℝ)/logScale)/logScale := by push_cast; ring
    _ ≤ _ := div_le_div_of_nonneg_right (ceilDiv_real (a*b) logScale logScale_pos) logScale_real_pos.le

def lowerLogPower (a b : ℕ) : ℕ → ℕ
  | 0 => a
  | n+1 => lowerLogPower a b n*b/logScale

def upperLogPower (a b : ℕ) : ℕ → ℕ
  | 0 => a
  | n+1 => ceilDiv (upperLogPower a b n*b) logScale

private theorem lowerLogPower_sound {a b : ℕ} {r : ℝ} (hr : 0≤r)
    (ha : logScaled a≤r) (hb : logScaled b≤r^2) (j : ℕ) :
    logScaled (lowerLogPower a b j)≤r^(2*j+1) := by
  induction j with
  | zero => simpa [lowerLogPower] using ha
  | succ j ih =>
    rw [lowerLogPower,show 2*(j+1)+1=(2*j+1)+2 by omega,pow_add]
    exact (scaledFloorMul _ _).trans (mul_le_mul ih hb (by positivity) (by positivity))

private theorem upperLogPower_sound {a b : ℕ} {r : ℝ} (hr : 0≤r)
    (ha : r≤logScaled a) (hb : r^2≤logScaled b) (j : ℕ) :
    r^(2*j+1)≤logScaled (upperLogPower a b j) := by
  induction j with
  | zero => simpa [upperLogPower] using ha
  | succ j ih =>
    rw [upperLogPower,show 2*(j+1)+1=(2*j+1)+2 by omega,pow_add]
    exact (mul_le_mul ih hb (by positivity) (by positivity)).trans (scaledCeilMul _ _)

private theorem logTerm_floor (a b : ℕ) (hb : 0<b) :
    logScaled (2*a/b)≤2*logScaled a/b := by
  calc
    _ ≤ (((2*a:ℕ):ℝ)/b)/logScale :=
      div_le_div_of_nonneg_right (floorDiv_real (2*a) b hb) logScale_real_pos.le
    _ = _ := by push_cast; ring

private theorem logTerm_ceil (m a b : ℕ) (hb : 0<b) :
    (m:ℝ)*logScaled a/b≤logScaled (ceilDiv (m*a) b) := by
  calc
    _ = (((m*a:ℕ):ℝ)/b)/logScale := by push_cast; ring
    _ ≤ _ := div_le_div_of_nonneg_right (ceilDiv_real (m*a) b hb) logScale_real_pos.le

def normalizedLogBoundsWithTerms (n a b : ℕ) : ℕ × ℕ :=
  let lo := (a-b)*logScale/(a+b)
  let hi := ceilDiv ((a-b)*logScale) (a+b)
  let loSq := lo*lo/logScale
  let hiSq := ceilDiv (hi*hi) logScale
  (∑ j ∈ Finset.range n, 2*lowerLogPower lo loSq j/(2*j+1),
   (∑ j ∈ Finset.range n, ceilDiv (2*upperLogPower hi hiSq j) (2*j+1))+
           ceilDiv (9*upperLogPower hi hiSq n) 4)

theorem normalizedLogBoundsWithTerms_sound (n a b : ℕ) (hb : 0<b) (hba : b≤a) (hab : a≤2*b) :
    logScaled (normalizedLogBoundsWithTerms n a b).1≤Real.log ((a:ℝ)/b) ∧
      Real.log ((a:ℝ)/b)≤logScaled (normalizedLogBoundsWithTerms n a b).2 := by
  let r := ((a-b:ℕ):ℝ)/((a+b:ℕ):ℝ)
  let lo := (a-b)*logScale/(a+b)
  let hi := ceilDiv ((a-b)*logScale) (a+b)
  let ls := lo*lo/logScale
  let us := ceilDiv (hi*hi) logScale
  have hab_pos : 0<a+b := by omega
  have hr : 0≤r := by dsimp [r]; positivity
  have hA : (a:ℝ)≤2*(b:ℝ) := by exact_mod_cast hab
  have hB : (0:ℝ)<b := by exact_mod_cast hb
  have hA₀ : 0<(a:ℝ) := by exact_mod_cast (hb.trans_le hba)
  have hr₃ : r≤1/3 := by
    dsimp [r]
    rw [Nat.cast_sub hba,Nat.cast_add,div_le_iff₀ (add_pos hA₀ hB)]
    linarith only [hA]
  have hr₁ : r<1 := hr₃.trans_lt (by norm_num)
  have hratio : (1+r)/(1-r)=(a:ℝ)/b := by
    dsimp [r]
    rw [Nat.cast_sub hba,Nat.cast_add]
    field_simp [hB.ne']
    <;> ring
  have hlo : logScaled lo≤r := scaledFloor _ _ hab_pos
  have hhi : r≤logScaled hi := scaledCeil _ _ hab_pos
  have hls : logScaled ls≤r^2 := by
    rw [pow_two]
    exact (scaledFloorMul lo lo).trans (mul_le_mul hlo hlo (by positivity) hr)
  have hus : r^2≤logScaled us := by
    rw [pow_two]
    exact (mul_le_mul hhi hhi hr (by positivity)).trans (scaledCeilMul hi hi)
  have hLo (j : ℕ) : logScaled (2*lowerLogPower lo ls j/(2*j+1))≤
      2*(r^(2*j+1))/((2*j+1:ℕ):ℝ) := by
    exact (logTerm_floor _ _ (by omega)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (lowerLogPower_sound hr hlo hls j)
        (by norm_num)) (by positivity))
  have hHi (j : ℕ) : 2*(r^(2*j+1))/((2*j+1:ℕ):ℝ)≤
      logScaled (ceilDiv (2*upperLogPower hi us j) (2*j+1)) := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (upperLogPower_sound hr hhi hus j) (by norm_num)) (by positivity)).trans ?_
    exact logTerm_ceil 2 _ _ (by omega)
  have hmainder : 2*(r^(2*n+1)/(1-r^2))≤logScaled (ceilDiv (9*upperLogPower hi us n) 4) := by
    have hrsq : r^2≤(1/3:ℝ)^2 := by gcongr
    have hn : 0<1-r^2 := by linarith only [hrsq]
    have hp : 0≤r^(2*n+1) := pow_nonneg hr _
    have hf : (2:ℝ)/(1-r^2)≤9/4 := by
      rw [div_le_iff₀ hn]
      linarith only [hrsq]
    have hrat : 2*(r^(2*n+1)/(1-r^2)) ≤ 9*r^(2*n+1)/4 := by
      calc
        _ = (2/(1-r^2))*r^(2*n+1) := by ring
        _ ≤ (9/4)*r^(2*n+1) := mul_le_mul_of_nonneg_right hf hp
        _ = _ := by ring
    refine hrat.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (upperLogPower_sound hr hhi hus n) (by norm_num)) (by norm_num)).trans ?_)
    exact logTerm_ceil 9 _ 4 (by decide)
  have C₁ := Real.sum_range_le_log_div hr hr₁ n
  have C₂ := Real.log_div_le_sum_range_add hr hr₁ n
  rw [hratio] at C₁ C₂
  have H₁ := Finset.sum_le_sum (s:=Finset.range n) fun j _ => hLo j
  have H₂ := Finset.sum_le_sum (s:=Finset.range n) fun j _ => hHi j
  simp only [logScaled,← Finset.sum_div,← Nat.cast_sum] at H₁ H₂
  push_cast at H₁ H₂
  have C (j : ℕ) : 2*r^(2*j+1)/(2*(j:ℝ)+1)=2*(r^(2*j+1)/(2*(j:ℝ)+1)) := by ring
  simp_rw [C,← Finset.mul_sum] at H₁ H₂
  constructor
  · change logScaled (∑ j ∈ Finset.range n,2*lowerLogPower lo ls j/(2*j+1))≤_
    simp only [logScaled,Nat.cast_sum]
    linarith only [H₁,C₁]
  · change _≤logScaled ((∑ j ∈ Finset.range n,ceilDiv (2*upperLogPower hi us j) (2*j+1))+
        ceilDiv (9*upperLogPower hi us n) 4)
    simp only [logScaled,Nat.cast_add,add_div,Nat.cast_sum] at hmainder ⊢
    linarith only [H₂,C₂,hmainder]

def normalizedLogBounds : ℕ → ℕ → ℕ × ℕ := normalizedLogBoundsWithTerms 22

theorem normalizedLogBounds_sound (a b : ℕ) (hb : 0<b) (hba : b≤a) (hab : a≤2*b) :
    logScaled (normalizedLogBounds a b).1≤Real.log ((a:ℝ)/b) ∧
      Real.log ((a:ℝ)/b)≤logScaled (normalizedLogBounds a b).2 :=
  normalizedLogBoundsWithTerms_sound 22 a b hb hba hab


end HlawkaSchatten.Threshold

end

section

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

structure LogWitness where
  num : ℕ
  den : ℕ
  shift : ℤ

def LogWitness.rational (a : LogWitness) : ℚ := (a.num:ℚ)/a.den*(2:ℚ)^a.shift

def LogWitness.Valid (a : LogWitness) (x : ℚ) : Prop :=
  0<a.den ∧ a.den≤a.num ∧ a.num≤2*a.den ∧ x=a.rational

instance (a : LogWitness) (x : ℚ) : Decidable (a.Valid x) := by
  unfold LogWitness.Valid
  infer_instance

private def logTwoIntegerBounds : ℕ × ℕ :=
  (69314718055994530941721528616600,69314718055994530941797688462369)

private theorem exact_log_two_bounds : normalizedLogBounds 2 1=logTwoIntegerBounds := by
  decide +kernel

def LogWitness.bounds (a : LogWitness) : ℤ × ℤ :=
  let l := normalizedLogBounds a.num a.den
  let base := logTwoIntegerBounds
  if 0≤a.shift then
    (l.1+a.shift*base.1,l.2+a.shift*base.2)
  else (l.1+a.shift*base.2,l.2+a.shift*base.1)

private theorem LogWitness.real_eq {a : LogWitness} {x : ℚ} (ha : a.Valid x) :
    (x:ℝ)=(a.num:ℝ)/a.den*(2:ℝ)^a.shift := by
  rw [ha.2.2.2]
  simp [LogWitness.rational]

theorem LogWitness.real_pos {a : LogWitness} {x : ℚ} (ha : a.Valid x) : 0<(x:ℝ) := by
  rw [LogWitness.real_eq ha]
  have hn : 0<a.num := ha.1.trans_le ha.2.1
  have hn' : 0<(a.num:ℝ) := by exact_mod_cast hn
  have hd' : 0<(a.den:ℝ) := by exact_mod_cast ha.1
  exact mul_pos (div_pos hn' hd') (zpow_pos (by norm_num) _)

theorem LogWitness.sound {a : LogWitness} {x : ℚ} (ha : a.Valid x) :
    (a.bounds.1:ℝ)/logScale≤Real.log (x:ℝ) ∧
      Real.log (x:ℝ)≤(a.bounds.2:ℝ)/logScale := by
  have hb := normalizedLogBounds_sound a.num a.den ha.1 ha.2.1 ha.2.2.1
  have ht := normalizedLogBounds_sound 2 1 (by decide) (by decide) (by decide)
  rw [exact_log_two_bounds] at ht
  norm_num at ht
  have hn : (0:ℝ)<a.num := by exact_mod_cast (ha.1.trans_le ha.2.1)
  have hd : (0:ℝ)<a.den := by exact_mod_cast ha.1
  rw [LogWitness.real_eq ha,Real.log_mul (div_pos hn hd).ne' (zpow_pos (by norm_num : (0:ℝ)<2) _).ne',
    Real.log_zpow]
  by_cases h : 0≤a.shift
  · rw [LogWitness.bounds,if_pos h]
    push_cast
    simp only [add_div,mul_div_assoc]
    have hE : (0:ℝ)≤a.shift := by exact_mod_cast h
    exact ⟨add_le_add hb.1 (mul_le_mul_of_nonneg_left ht.1 hE),
      add_le_add hb.2 (mul_le_mul_of_nonneg_left ht.2 hE)⟩
  · rw [LogWitness.bounds,if_neg h]
    push_cast
    simp only [add_div,mul_div_assoc]
    have hE : (a.shift:ℝ)≤0 := by exact_mod_cast (le_of_not_ge h)
    exact ⟨add_le_add hb.1 (mul_le_mul_of_nonpos_left ht.2 hE),
      add_le_add hb.2 (mul_le_mul_of_nonpos_left ht.1 hE)⟩

private theorem scale_pos : (0:ℝ)<logScale := by norm_num [logScale]

theorem rational_rpow_upper {x y p : ℚ} (a b : LogWitness)
    (ha : a.Valid x) (hb : b.Valid y) (hp : 0≤p)
    (test : (p:ℚ)*(a.bounds.2:ℚ)≤(b.bounds.1:ℚ)) :
    (x:ℝ)^(p:ℝ)≤(y:ℝ) := by
  have hp' : (0:ℝ)≤p := by exact_mod_cast hp
  have htest : (p:ℝ)*(a.bounds.2:ℝ)≤(b.bounds.1:ℝ) := by exact_mod_cast test
  have hs := div_le_div_of_nonneg_right htest scale_pos.le
  rw [mul_div_assoc] at hs
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos (LogWitness.real_pos ha) _) (LogWitness.real_pos hb)).mp
  rw [Real.log_rpow (LogWitness.real_pos ha)]
  exact ((mul_le_mul_of_nonneg_left (LogWitness.sound ha).2 hp').trans hs).trans (LogWitness.sound hb).1

theorem rational_rpow_lower {x y p : ℚ} (a b : LogWitness)
    (ha : a.Valid x) (hb : b.Valid y) (hp : 0≤p)
    (test : (b.bounds.2:ℚ)≤(p:ℚ)*(a.bounds.1:ℚ)) :
    (y:ℝ)≤(x:ℝ)^(p:ℝ) := by
  have hp' : (0:ℝ)≤p := by exact_mod_cast hp
  have htest : (b.bounds.2:ℝ)≤(p:ℝ)*(a.bounds.1:ℝ) := by exact_mod_cast test
  have hs := div_le_div_of_nonneg_right htest scale_pos.le
  rw [mul_div_assoc] at hs
  apply (Real.log_le_log_iff (LogWitness.real_pos hb) (Real.rpow_pos_of_pos (LogWitness.real_pos ha) _)).mp
  rw [Real.log_rpow (LogWitness.real_pos ha)]
  exact ((LogWitness.sound hb).2.trans hs).trans (mul_le_mul_of_nonneg_left (LogWitness.sound ha).1 hp')


end HlawkaSchatten.Threshold

end

section

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option exponentiation.threshold 40000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option Elab.async false

namespace HlawkaSchatten.DiagonalCutoff4
private theorem windowEnvelopeRoot_mono {p b : ℝ} (hp : 0 < p) (hpb : p ≤ b)
    {q : ℝ} (hq : 0 ≤ q) : scalarEnvelopeRoot p q ≤ scalarEnvelopeRoot b q := by
  have hb : 0 < b := hp.trans_le hpb
  have hj := (Real.concaveOn_rpow (p := p/b) (by positivity) ((div_le_one hb).2 hpb)).2
    (show (1:ℝ) ∈ Set.Ici 0 by norm_num)
    (show q^(b:ℝ) ∈ Set.Ici 0 from Real.rpow_nonneg hq _)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ)+1/2=1)
  simp only [smul_eq_mul,mul_one,Real.one_rpow,← Real.rpow_mul hq] at hj
  have he : (b:ℝ)*(p/b)=p := by field_simp
  rw [he] at hj
  have hj' : (1+q^p)/2 ≤ ((1+q^(b:ℝ))/2)^(p/b) := by
    rw [show (1+q^p)/2 = (1/2:ℝ)+1/2*q^p by ring,
      show (1+q^(b:ℝ))/2 = (1/2:ℝ)+1/2*q^(b:ℝ) by ring]
    exact hj
  unfold scalarEnvelopeRoot
  have hh := Real.rpow_le_rpow (show 0 ≤ (1+q^p)/2 by positivity) hj' (one_div_nonneg.mpr hp.le)
  rw [← Real.rpow_mul (show 0 ≤ (1+q^(b:ℝ))/2 by positivity)] at hh
  have ht : (p/b)*(1/p)=1/b := by field_simp
  rwa [ht] at hh


private theorem lp_mono_coordinatewise (p : ℝ) (hp : 0 ≤ p)
    (x y : Fin 3 → ℝ) (h : ∀ i, ‖x i‖ ≤ ‖y i‖) : lpNorm p x ≤ lpNorm p y := by
  unfold lpNorm
  exact Real.rpow_le_rpow (by positivity)
    (Finset.sum_le_sum (fun i _ => Real.rpow_le_rpow (norm_nonneg _) (h i) hp)) (by positivity)

end HlawkaSchatten.DiagonalCutoff4



namespace HlawkaSchatten.DiagonalCutoff4

private theorem window_ratio_0 (p t : ℝ) (ha : (199/50 : ℝ) ≤ p) (hb : p ≤ (199/50 : ℝ))
    (ht : t ∈ Set.Icc (1/2:ℝ) 2) (hl : (1/2 : ℝ) ≤ t) (hu : t ≤ (35/64 : ℝ)) :
    cyclicRatio p t ≤ (147/100 : ℝ) := by
  have hp : 1 < p := by linarith only [ha]
  have hpt : 0 ≤ t := by linarith only [ht.1]
  have hnormA : (2999021743663/2500000000000 : ℝ) ≤ lpNorm (199/50 : ℝ) ![(1/2 : ℝ),1,1] := by
    have h0 : (1/2 : ℝ)^(199/50 : ℝ) ≥ (158431168717/2500000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1/2:ℚ)) (y:=(158431168717/2500000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, -1⟩ ⟨158431168717, 156250000000, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (1 : ℝ)^(199/50 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have h2 : (1 : ℝ)^(199/50 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have hroot : (5158431168717/2500000000000 : ℝ)^(50/199 : ℝ) ≥ (2999021743663/2500000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(5158431168717/2500000000000:ℚ)) (y:=(2999021743663/2500000000000:ℚ)) (p:=(50/199:ℚ)) ⟨5158431168717, 5000000000000, 1⟩ ⟨2999021743663, 2500000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (1/2 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ))]
    linarith only [h0,h1,h2]
  have hnormB : lpNorm (199/50 : ℝ) ![2,(1/2 : ℝ),(1/2 : ℝ)] ≤ (200402417037/100000000000 : ℝ) := by
    have h0 : (2 : ℝ)^(199/50 : ℝ) ≤ (78898616359469/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(78898616359469/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, 1⟩ ⟨78898616359469, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (1/2 : ℝ)^(199/50 : ℝ) ≤ (633724674869/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(1/2:ℚ)) (y:=(633724674869/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, -1⟩ ⟨633724674869, 625000000000, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h2 : (1/2 : ℝ)^(199/50 : ℝ) ≤ (633724674869/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(1/2:ℚ)) (y:=(633724674869/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, -1⟩ ⟨633724674869, 625000000000, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hroot : (39766170517169/2500000000000 : ℝ)^(50/199 : ℝ) ≤ (200402417037/100000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(39766170517169/2500000000000:ℚ)) (y:=(200402417037/100000000000:ℚ)) (p:=(50/199:ℚ)) ⟨39766170517169, 20000000000000, 3⟩ ⟨200402417037, 200000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans _ hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1/2 : ℝ))]
    linarith only [h0,h1,h2]
  have hAA : (2999021743663/2500000000000 : ℝ) ≤ cyclicA p t := by
    rw [cyclicA_eq_norm hpt]
    apply hnormA.trans
    apply (lpNorm_antitone_exponent_three hp.le hb _).trans
    apply lp_mono_coordinatewise p (by linarith only [hp])
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,abs_of_nonneg hpt] <;> exact hl
  have hBB : cyclicB p t ≤ (200402417037/100000000000 : ℝ) := by
    rw [cyclicB_eq_norm]
    refine (lpNorm_antitone_exponent_three (by norm_num) ha _).trans (?_ : _ ≤ _)
    apply le_trans _ hnormB
    apply lp_mono_coordinatewise _ (by norm_num)
    have hh : |1-t| ≤ (1/2 : ℝ) := abs_le.mpr ⟨by linarith only [hu],by linarith only [hl]⟩
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;> exact hh
  have hC : (6589458339277/5000000000000 : ℝ) ≤ (3:ℝ)^(50/199 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3:ℚ)) (y:=(6589458339277/5000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨3, 2, 1⟩ ⟨6589458339277, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hc := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by linarith only [hp]) hb)
  rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num] at hc
  have hAA' : (0:ℝ)*t+(2999021743663/2500000000000 : ℝ) ≤ cyclicA p t := by simpa only [zero_mul,zero_add] using hAA
  exact cyclicRatio_upper_from_affine hp ht (by norm_num) hAA' (hC.trans hc) hBB
    (by linarith only [hu])

private theorem window_ratio_1 (p t : ℝ) (ha : (199/50 : ℝ) ≤ p) (hb : p ≤ (199/50 : ℝ))
    (ht : t ∈ Set.Icc (1/2:ℝ) 2) (hl : (35/64 : ℝ) ≤ t) (hu : t ≤ (19/32 : ℝ)) :
    cyclicRatio p t ≤ (147/100 : ℝ) := by
  have hp : 1 < p := by linarith only [ha]
  have hpt : 0 ≤ t := by linarith only [ht.1]
  have hnormA : (1504445528999/1250000000000 : ℝ) ≤ lpNorm (199/50 : ℝ) ![(35/64 : ℝ),1,1] := by
    have h0 : (35/64 : ℝ)^(199/50 : ℝ) ≥ (905304168419/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(35/64:ℚ)) (y:=(905304168419/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨35, 32, -1⟩ ⟨905304168419, 625000000000, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (1 : ℝ)^(199/50 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have h2 : (1 : ℝ)^(199/50 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have hroot : (20905304168419/10000000000000 : ℝ)^(50/199 : ℝ) ≥ (1504445528999/1250000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(20905304168419/10000000000000:ℚ)) (y:=(1504445528999/1250000000000:ℚ)) (p:=(50/199:ℚ)) ⟨20905304168419, 20000000000000, 1⟩ ⟨1504445528999, 1250000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (35/64 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ))]
    linarith only [h0,h1,h2]
  have hnormB : lpNorm (199/50 : ℝ) ![2,(29/64 : ℝ),(29/64 : ℝ)] ≤ (4005444707499/2000000000000 : ℝ) := by
    have h0 : (2 : ℝ)^(199/50 : ℝ) ≤ (78898616359469/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(78898616359469/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, 1⟩ ⟨78898616359469, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (29/64 : ℝ)^(199/50 : ℝ) ≤ (107074916367/2500000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(29/64:ℚ)) (y:=(107074916367/2500000000000:ℚ)) (p:=(199/50:ℚ)) ⟨29, 16, -2⟩ ⟨107074916367, 78125000000, -5⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h2 : (29/64 : ℝ)^(199/50 : ℝ) ≤ (107074916367/2500000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(29/64:ℚ)) (y:=(107074916367/2500000000000:ℚ)) (p:=(199/50:ℚ)) ⟨29, 16, -2⟩ ⟨107074916367, 78125000000, -5⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hroot : (79326916024937/5000000000000 : ℝ)^(50/199 : ℝ) ≤ (4005444707499/2000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(79326916024937/5000000000000:ℚ)) (y:=(4005444707499/2000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨79326916024937, 40000000000000, 3⟩ ⟨4005444707499, 4000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans _ hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (29/64 : ℝ))]
    linarith only [h0,h1,h2]
  have hAA : (1504445528999/1250000000000 : ℝ) ≤ cyclicA p t := by
    rw [cyclicA_eq_norm hpt]
    apply hnormA.trans
    apply (lpNorm_antitone_exponent_three hp.le hb _).trans
    apply lp_mono_coordinatewise p (by linarith only [hp])
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,abs_of_nonneg hpt] <;> exact hl
  have hBB : cyclicB p t ≤ (4005444707499/2000000000000 : ℝ) := by
    rw [cyclicB_eq_norm]
    refine (lpNorm_antitone_exponent_three (by norm_num) ha _).trans (?_ : _ ≤ _)
    apply le_trans _ hnormB
    apply lp_mono_coordinatewise _ (by norm_num)
    have hh : |1-t| ≤ (29/64 : ℝ) := abs_le.mpr ⟨by linarith only [hu],by linarith only [hl]⟩
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;> exact hh
  have hC : (6589458339277/5000000000000 : ℝ) ≤ (3:ℝ)^(50/199 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3:ℚ)) (y:=(6589458339277/5000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨3, 2, 1⟩ ⟨6589458339277, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hc := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by linarith only [hp]) hb)
  rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num] at hc
  have hAA' : (0:ℝ)*t+(1504445528999/1250000000000 : ℝ) ≤ cyclicA p t := by simpa only [zero_mul,zero_add] using hAA
  exact cyclicRatio_upper_from_affine hp ht (by norm_num) hAA' (hC.trans hc) hBB
    (by linarith only [hu])

private theorem window_ratio_2 (p t : ℝ) (ha : (199/50 : ℝ) ≤ p) (hb : p ≤ (199/50 : ℝ))
    (ht : t ∈ Set.Icc (1/2:ℝ) 2) (hl : (19/32 : ℝ) ≤ t) (hu : t ≤ (79/128 : ℝ)) :
    cyclicRatio p t ≤ (147/100 : ℝ) := by
  have hp : 1 < p := by linarith only [ha]
  have hpt : 0 ≤ t := by linarith only [ht.1]
  have hnormA : (2417191670073/2000000000000 : ℝ) ≤ lpNorm (199/50 : ℝ) ![(19/32 : ℝ),1,1] := by
    have h0 : (19/32 : ℝ)^(199/50 : ℝ) ≥ (1255863441147/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(19/32:ℚ)) (y:=(1255863441147/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨19, 16, -1⟩ ⟨1255863441147, 1250000000000, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (1 : ℝ)^(199/50 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have h2 : (1 : ℝ)^(199/50 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have hroot : (21255863441147/10000000000000 : ℝ)^(50/199 : ℝ) ≥ (2417191670073/2000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(21255863441147/10000000000000:ℚ)) (y:=(2417191670073/2000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨21255863441147, 20000000000000, 1⟩ ⟨2417191670073, 2000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (19/32 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ))]
    linarith only [h0,h1,h2]
  have hnormB : lpNorm (199/50 : ℝ) ![2,(13/32 : ℝ),(13/32 : ℝ)] ≤ (20017640238759/10000000000000 : ℝ) := by
    have h0 : (2 : ℝ)^(199/50 : ℝ) ≤ (78898616359469/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(78898616359469/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, 1⟩ ⟨78898616359469, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (13/32 : ℝ)^(199/50 : ℝ) ≤ (34666312007/1250000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(13/32:ℚ)) (y:=(34666312007/1250000000000:ℚ)) (p:=(199/50:ℚ)) ⟨13, 8, -2⟩ ⟨34666312007, 19531250000, -6⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h2 : (13/32 : ℝ)^(199/50 : ℝ) ≤ (34666312007/1250000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(13/32:ℚ)) (y:=(34666312007/1250000000000:ℚ)) (p:=(199/50:ℚ)) ⟨13, 8, -2⟩ ⟨34666312007, 19531250000, -6⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hroot : (3167037874221/200000000000 : ℝ)^(50/199 : ℝ) ≤ (20017640238759/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3167037874221/200000000000:ℚ)) (y:=(20017640238759/10000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨3167037874221, 1600000000000, 3⟩ ⟨20017640238759, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans _ hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (13/32 : ℝ))]
    linarith only [h0,h1,h2]
  have hAA : (2417191670073/2000000000000 : ℝ) ≤ cyclicA p t := by
    rw [cyclicA_eq_norm hpt]
    apply hnormA.trans
    apply (lpNorm_antitone_exponent_three hp.le hb _).trans
    apply lp_mono_coordinatewise p (by linarith only [hp])
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,abs_of_nonneg hpt] <;> exact hl
  have hBB : cyclicB p t ≤ (20017640238759/10000000000000 : ℝ) := by
    rw [cyclicB_eq_norm]
    refine (lpNorm_antitone_exponent_three (by norm_num) ha _).trans (?_ : _ ≤ _)
    apply le_trans _ hnormB
    apply lp_mono_coordinatewise _ (by norm_num)
    have hh : |1-t| ≤ (13/32 : ℝ) := abs_le.mpr ⟨by linarith only [hu],by linarith only [hl]⟩
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;> exact hh
  have hC : (6589458339277/5000000000000 : ℝ) ≤ (3:ℝ)^(50/199 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3:ℚ)) (y:=(6589458339277/5000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨3, 2, 1⟩ ⟨6589458339277, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hc := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by linarith only [hp]) hb)
  rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num] at hc
  have hAA' : (0:ℝ)*t+(2417191670073/2000000000000 : ℝ) ≤ cyclicA p t := by simpa only [zero_mul,zero_add] using hAA
  exact cyclicRatio_upper_from_affine hp ht (by norm_num) hAA' (hC.trans hc) hBB
    (by linarith only [hu])

private theorem window_ratio_3 (p t : ℝ) (ha : (199/50 : ℝ) ≤ p) (hb : p ≤ (199/50 : ℝ))
    (ht : t ∈ Set.Icc (1/2:ℝ) 2) (hl : (79/128 : ℝ) ≤ t) (hu : t ≤ (41/64 : ℝ)) :
    cyclicRatio p t ≤ (147/100 : ℝ) := by
  have hp : 1 < p := by linarith only [ha]
  have hpt : 0 ≤ t := by linarith only [ht.1]
  have hnormA : (378616798109/312500000000 : ℝ) ≤ lpNorm (199/50 : ℝ) ![(79/128 : ℝ),1,1] := by
    have h0 : (79/128 : ℝ)^(199/50 : ℝ) ≥ (366268991633/2500000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(79/128:ℚ)) (y:=(366268991633/2500000000000:ℚ)) (p:=(199/50:ℚ)) ⟨79, 64, -1⟩ ⟨366268991633, 312500000000, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (1 : ℝ)^(199/50 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have h2 : (1 : ℝ)^(199/50 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have hroot : (5366268991633/2500000000000 : ℝ)^(50/199 : ℝ) ≥ (378616798109/312500000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(5366268991633/2500000000000:ℚ)) (y:=(378616798109/312500000000:ℚ)) (p:=(50/199:ℚ)) ⟨5366268991633, 5000000000000, 1⟩ ⟨378616798109, 312500000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (79/128 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ))]
    linarith only [h0,h1,h2]
  have hnormB : lpNorm (199/50 : ℝ) ![2,(49/128 : ℝ),(49/128 : ℝ)] ≤ (4002785746637/2000000000000 : ℝ) := by
    have h0 : (2 : ℝ)^(199/50 : ℝ) ≤ (78898616359469/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(78898616359469/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, 1⟩ ⟨78898616359469, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (49/128 : ℝ)^(199/50 : ℝ) ≤ (218919636983/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(49/128:ℚ)) (y:=(218919636983/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨49, 32, -2⟩ ⟨218919636983, 156250000000, -6⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h2 : (49/128 : ℝ)^(199/50 : ℝ) ≤ (218919636983/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(49/128:ℚ)) (y:=(218919636983/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨49, 32, -2⟩ ⟨218919636983, 156250000000, -6⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hroot : (19779383999113/1250000000000 : ℝ)^(50/199 : ℝ) ≤ (4002785746637/2000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(19779383999113/1250000000000:ℚ)) (y:=(4002785746637/2000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨19779383999113, 10000000000000, 3⟩ ⟨4002785746637, 4000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans _ hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (49/128 : ℝ))]
    linarith only [h0,h1,h2]
  have hAA : (378616798109/312500000000 : ℝ) ≤ cyclicA p t := by
    rw [cyclicA_eq_norm hpt]
    apply hnormA.trans
    apply (lpNorm_antitone_exponent_three hp.le hb _).trans
    apply lp_mono_coordinatewise p (by linarith only [hp])
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,abs_of_nonneg hpt] <;> exact hl
  have hBB : cyclicB p t ≤ (4002785746637/2000000000000 : ℝ) := by
    rw [cyclicB_eq_norm]
    refine (lpNorm_antitone_exponent_three (by norm_num) ha _).trans (?_ : _ ≤ _)
    apply le_trans _ hnormB
    apply lp_mono_coordinatewise _ (by norm_num)
    have hh : |1-t| ≤ (49/128 : ℝ) := abs_le.mpr ⟨by linarith only [hu],by linarith only [hl]⟩
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;> exact hh
  have hC : (6589458339277/5000000000000 : ℝ) ≤ (3:ℝ)^(50/199 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3:ℚ)) (y:=(6589458339277/5000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨3, 2, 1⟩ ⟨6589458339277, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hc := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by linarith only [hp]) hb)
  rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num] at hc
  have hAA' : (0:ℝ)*t+(378616798109/312500000000 : ℝ) ≤ cyclicA p t := by simpa only [zero_mul,zero_add] using hAA
  exact cyclicRatio_upper_from_affine hp ht (by norm_num) hAA' (hC.trans hc) hBB
    (by linarith only [hu])

private theorem window_ratio_4 (p t : ℝ) (ha : (199/50 : ℝ) ≤ p) (hb : p ≤ (199/50 : ℝ))
    (ht : t ∈ Set.Icc (1/2:ℝ) 2) (hl : (41/64 : ℝ) ≤ t) (hu : t ≤ (85/128 : ℝ)) :
    cyclicRatio p t ≤ (147/100 : ℝ) := by
  have hp : 1 < p := by linarith only [ha]
  have hpt : 0 ≤ t := by linarith only [ht.1]
  have hnormA : (12148827486609/10000000000000 : ℝ) ≤ lpNorm (199/50 : ℝ) ![(41/64 : ℝ),1,1] := by
    have h0 : (41/64 : ℝ)^(199/50 : ℝ) ≥ (1699352415967/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(41/64:ℚ)) (y:=(1699352415967/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨41, 32, -1⟩ ⟨1699352415967, 1250000000000, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (1 : ℝ)^(199/50 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have h2 : (1 : ℝ)^(199/50 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have hroot : (21699352415967/10000000000000 : ℝ)^(50/199 : ℝ) ≥ (12148827486609/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(21699352415967/10000000000000:ℚ)) (y:=(12148827486609/10000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨21699352415967, 20000000000000, 1⟩ ⟨12148827486609, 10000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (41/64 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ))]
    linarith only [h0,h1,h2]
  have hnormB : lpNorm (199/50 : ℝ) ![2,(23/64 : ℝ),(23/64 : ℝ)] ≤ (10005417232801/5000000000000 : ℝ) := by
    have h0 : (2 : ℝ)^(199/50 : ℝ) ≤ (78898616359469/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(78898616359469/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, 1⟩ ⟨78898616359469, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (23/64 : ℝ)^(199/50 : ℝ) ≤ (170247401081/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(23/64:ℚ)) (y:=(170247401081/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨23, 16, -2⟩ ⟨170247401081, 156250000000, -6⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h2 : (23/64 : ℝ)^(199/50 : ℝ) ≤ (170247401081/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(23/64:ℚ)) (y:=(170247401081/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨23, 16, -2⟩ ⟨170247401081, 156250000000, -6⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hroot : (1581377275211/100000000000 : ℝ)^(50/199 : ℝ) ≤ (10005417232801/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(1581377275211/100000000000:ℚ)) (y:=(10005417232801/5000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨1581377275211, 800000000000, 3⟩ ⟨10005417232801, 10000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans _ hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (23/64 : ℝ))]
    linarith only [h0,h1,h2]
  have hAA : (12148827486609/10000000000000 : ℝ) ≤ cyclicA p t := by
    rw [cyclicA_eq_norm hpt]
    apply hnormA.trans
    apply (lpNorm_antitone_exponent_three hp.le hb _).trans
    apply lp_mono_coordinatewise p (by linarith only [hp])
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,abs_of_nonneg hpt] <;> exact hl
  have hBB : cyclicB p t ≤ (10005417232801/5000000000000 : ℝ) := by
    rw [cyclicB_eq_norm]
    refine (lpNorm_antitone_exponent_three (by norm_num) ha _).trans (?_ : _ ≤ _)
    apply le_trans _ hnormB
    apply lp_mono_coordinatewise _ (by norm_num)
    have hh : |1-t| ≤ (23/64 : ℝ) := abs_le.mpr ⟨by linarith only [hu],by linarith only [hl]⟩
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;> exact hh
  have hC : (6589458339277/5000000000000 : ℝ) ≤ (3:ℝ)^(50/199 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3:ℚ)) (y:=(6589458339277/5000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨3, 2, 1⟩ ⟨6589458339277, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hc := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by linarith only [hp]) hb)
  rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num] at hc
  have hAA' : (0:ℝ)*t+(12148827486609/10000000000000 : ℝ) ≤ cyclicA p t := by simpa only [zero_mul,zero_add] using hAA
  exact cyclicRatio_upper_from_affine hp ht (by norm_num) hAA' (hC.trans hc) hBB
    (by linarith only [hu])

private theorem window_ratio_5 (p t : ℝ) (ha : (199/50 : ℝ) ≤ p) (hb : p ≤ (199/50 : ℝ))
    (ht : t ∈ Set.Icc (1/2:ℝ) 2) (hl : (85/128 : ℝ) ≤ t) (hu : t ≤ (173/256 : ℝ)) :
    cyclicRatio p t ≤ (147/100 : ℝ) := by
  have hp : 1 < p := by linarith only [ha]
  have hpt : 0 ≤ t := by linarith only [ht.1]
  have hnormA : (6092707309781/5000000000000 : ℝ) ≤ lpNorm (199/50 : ℝ) ![(85/128 : ℝ),1,1] := by
    have h0 : (85/128 : ℝ)^(199/50 : ℝ) ≥ (1960611949069/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(85/128:ℚ)) (y:=(1960611949069/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨85, 64, -1⟩ ⟨1960611949069, 1250000000000, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (1 : ℝ)^(199/50 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have h2 : (1 : ℝ)^(199/50 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have hroot : (21960611949069/10000000000000 : ℝ)^(50/199 : ℝ) ≥ (6092707309781/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(21960611949069/10000000000000:ℚ)) (y:=(6092707309781/5000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨21960611949069, 20000000000000, 1⟩ ⟨6092707309781, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (85/128 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ))]
    linarith only [h0,h1,h2]
  have hnormB : lpNorm (199/50 : ℝ) ![2,(43/128 : ℝ),(43/128 : ℝ)] ≤ (20008285490877/10000000000000 : ℝ) := by
    have h0 : (2 : ℝ)^(199/50 : ℝ) ≤ (78898616359469/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(78898616359469/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, 1⟩ ⟨78898616359469, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (43/128 : ℝ)^(199/50 : ℝ) ≤ (130169361331/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(43/128:ℚ)) (y:=(130169361331/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨43, 32, -2⟩ ⟨130169361331, 78125000000, -7⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h2 : (43/128 : ℝ)^(199/50 : ℝ) ≤ (130169361331/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(43/128:ℚ)) (y:=(130169361331/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨43, 32, -2⟩ ⟨130169361331, 78125000000, -7⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hroot : (98785982151/6250000000 : ℝ)^(50/199 : ℝ) ≤ (20008285490877/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(98785982151/6250000000:ℚ)) (y:=(20008285490877/10000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨98785982151, 50000000000, 3⟩ ⟨20008285490877, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans _ hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (43/128 : ℝ))]
    linarith only [h0,h1,h2]
  have hAA : (6092707309781/5000000000000 : ℝ) ≤ cyclicA p t := by
    rw [cyclicA_eq_norm hpt]
    apply hnormA.trans
    apply (lpNorm_antitone_exponent_three hp.le hb _).trans
    apply lp_mono_coordinatewise p (by linarith only [hp])
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,abs_of_nonneg hpt] <;> exact hl
  have hBB : cyclicB p t ≤ (20008285490877/10000000000000 : ℝ) := by
    rw [cyclicB_eq_norm]
    refine (lpNorm_antitone_exponent_three (by norm_num) ha _).trans (?_ : _ ≤ _)
    apply le_trans _ hnormB
    apply lp_mono_coordinatewise _ (by norm_num)
    have hh : |1-t| ≤ (43/128 : ℝ) := abs_le.mpr ⟨by linarith only [hu],by linarith only [hl]⟩
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;> exact hh
  have hC : (6589458339277/5000000000000 : ℝ) ≤ (3:ℝ)^(50/199 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3:ℚ)) (y:=(6589458339277/5000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨3, 2, 1⟩ ⟨6589458339277, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hc := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by linarith only [hp]) hb)
  rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num] at hc
  have hAA' : (0:ℝ)*t+(6092707309781/5000000000000 : ℝ) ≤ cyclicA p t := by simpa only [zero_mul,zero_add] using hAA
  exact cyclicRatio_upper_from_affine hp ht (by norm_num) hAA' (hC.trans hc) hBB
    (by linarith only [hu])

private theorem window_ratio_6 (p t : ℝ) (ha : (199/50 : ℝ) ≤ p) (hb : p ≤ (199/50 : ℝ))
    (ht : t ∈ Set.Icc (1/2:ℝ) 2) (hl : (173/256 : ℝ) ≤ t) (hu : t ≤ (11/16 : ℝ)) :
    cyclicRatio p t ≤ (147/100 : ℝ) := by
  have hp : 1 < p := by linarith only [ha]
  have hpt : 0 ≤ t := by linarith only [ht.1]
  have hnormA : (12205076174257/10000000000000 : ℝ) ≤ lpNorm (199/50 : ℝ) ![(173/256 : ℝ),1,1] := by
    have h0 : (173/256 : ℝ)^(199/50 : ℝ) ≥ (1050989634681/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(173/256:ℚ)) (y:=(1050989634681/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨173, 128, -1⟩ ⟨1050989634681, 625000000000, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (1 : ℝ)^(199/50 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have h2 : (1 : ℝ)^(199/50 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have hroot : (11050989634681/5000000000000 : ℝ)^(50/199 : ℝ) ≥ (12205076174257/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(11050989634681/5000000000000:ℚ)) (y:=(12205076174257/10000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨11050989634681, 10000000000000, 1⟩ ⟨12205076174257, 10000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (173/256 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ))]
    linarith only [h0,h1,h2]
  have hnormB : lpNorm (199/50 : ℝ) ![2,(83/256 : ℝ),(83/256 : ℝ)] ≤ (160057553337/80000000000 : ℝ) := by
    have h0 : (2 : ℝ)^(199/50 : ℝ) ≤ (78898616359469/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(78898616359469/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, 1⟩ ⟨78898616359469, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (83/256 : ℝ)^(199/50 : ℝ) ≤ (113014910573/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(83/256:ℚ)) (y:=(113014910573/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨83, 64, -2⟩ ⟨113014910573, 78125000000, -7⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h2 : (83/256 : ℝ)^(199/50 : ℝ) ≤ (113014910573/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(83/256:ℚ)) (y:=(113014910573/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨83, 64, -2⟩ ⟨113014910573, 78125000000, -7⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hroot : (39505815635021/2500000000000 : ℝ)^(50/199 : ℝ) ≤ (160057553337/80000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(39505815635021/2500000000000:ℚ)) (y:=(160057553337/80000000000:ℚ)) (p:=(50/199:ℚ)) ⟨39505815635021, 20000000000000, 3⟩ ⟨160057553337, 160000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans _ hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (83/256 : ℝ))]
    linarith only [h0,h1,h2]
  have hAA : (12205076174257/10000000000000 : ℝ) ≤ cyclicA p t := by
    rw [cyclicA_eq_norm hpt]
    apply hnormA.trans
    apply (lpNorm_antitone_exponent_three hp.le hb _).trans
    apply lp_mono_coordinatewise p (by linarith only [hp])
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,abs_of_nonneg hpt] <;> exact hl
  have hBB : cyclicB p t ≤ (160057553337/80000000000 : ℝ) := by
    rw [cyclicB_eq_norm]
    refine (lpNorm_antitone_exponent_three (by norm_num) ha _).trans (?_ : _ ≤ _)
    apply le_trans _ hnormB
    apply lp_mono_coordinatewise _ (by norm_num)
    have hh : |1-t| ≤ (83/256 : ℝ) := abs_le.mpr ⟨by linarith only [hu],by linarith only [hl]⟩
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;> exact hh
  have hC : (6589458339277/5000000000000 : ℝ) ≤ (3:ℝ)^(50/199 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3:ℚ)) (y:=(6589458339277/5000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨3, 2, 1⟩ ⟨6589458339277, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hc := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by linarith only [hp]) hb)
  rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num] at hc
  have hAA' : (0:ℝ)*t+(12205076174257/10000000000000 : ℝ) ≤ cyclicA p t := by simpa only [zero_mul,zero_add] using hAA
  exact cyclicRatio_upper_from_affine hp ht (by norm_num) hAA' (hC.trans hc) hBB
    (by linarith only [hu])

private theorem window_ratio_7 (p t : ℝ) (ha : (199/50 : ℝ) ≤ p) (hb : p ≤ (199/50 : ℝ))
    (ht : t ∈ Set.Icc (1/2:ℝ) 2) (hl : (11/16 : ℝ) ≤ t) (hu : t ≤ (179/256 : ℝ)) :
    cyclicRatio p t ≤ (147/100 : ℝ) := by
  have hp : 1 < p := by linarith only [ha]
  have hpt : 0 ≤ t := by linarith only [ht.1]
  have hnormA : (1222567892863/1000000000000 : ℝ) ≤ lpNorm (199/50 : ℝ) ![(11/16 : ℝ),1,1] := by
    have h0 : (11/16 : ℝ)^(199/50 : ℝ) ≥ (2250843791181/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(11/16:ℚ)) (y:=(2250843791181/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨11, 8, -1⟩ ⟨2250843791181, 1250000000000, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (1 : ℝ)^(199/50 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have h2 : (1 : ℝ)^(199/50 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have hroot : (22250843791181/10000000000000 : ℝ)^(50/199 : ℝ) ≥ (1222567892863/1000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(22250843791181/10000000000000:ℚ)) (y:=(1222567892863/1000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨22250843791181, 20000000000000, 1⟩ ⟨1222567892863, 1000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (11/16 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ))]
    linarith only [h0,h1,h2]
  have hnormB : lpNorm (199/50 : ℝ) ![2,(5/16 : ℝ),(5/16 : ℝ)] ≤ (20006214119071/10000000000000 : ℝ) := by
    have h0 : (2 : ℝ)^(199/50 : ℝ) ≤ (78898616359469/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(78898616359469/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, 1⟩ ⟨78898616359469, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (5/16 : ℝ)^(199/50 : ℝ) ≤ (48805985957/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(5/16:ℚ)) (y:=(48805985957/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨5, 4, -2⟩ ⟨48805985957, 39062500000, -7⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h2 : (5/16 : ℝ)^(199/50 : ℝ) ≤ (48805985957/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(5/16:ℚ)) (y:=(48805985957/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨5, 4, -2⟩ ⟨48805985957, 39062500000, -7⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hroot : (78996228331383/5000000000000 : ℝ)^(50/199 : ℝ) ≤ (20006214119071/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(78996228331383/5000000000000:ℚ)) (y:=(20006214119071/10000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨78996228331383, 40000000000000, 3⟩ ⟨20006214119071, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans _ hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (5/16 : ℝ))]
    linarith only [h0,h1,h2]
  have hAA : (1222567892863/1000000000000 : ℝ) ≤ cyclicA p t := by
    rw [cyclicA_eq_norm hpt]
    apply hnormA.trans
    apply (lpNorm_antitone_exponent_three hp.le hb _).trans
    apply lp_mono_coordinatewise p (by linarith only [hp])
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,abs_of_nonneg hpt] <;> exact hl
  have hBB : cyclicB p t ≤ (20006214119071/10000000000000 : ℝ) := by
    rw [cyclicB_eq_norm]
    refine (lpNorm_antitone_exponent_three (by norm_num) ha _).trans (?_ : _ ≤ _)
    apply le_trans _ hnormB
    apply lp_mono_coordinatewise _ (by norm_num)
    have hh : |1-t| ≤ (5/16 : ℝ) := abs_le.mpr ⟨by linarith only [hu],by linarith only [hl]⟩
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;> exact hh
  have hC : (6589458339277/5000000000000 : ℝ) ≤ (3:ℝ)^(50/199 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3:ℚ)) (y:=(6589458339277/5000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨3, 2, 1⟩ ⟨6589458339277, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hc := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by linarith only [hp]) hb)
  rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num] at hc
  have hAA' : (0:ℝ)*t+(1222567892863/1000000000000 : ℝ) ≤ cyclicA p t := by simpa only [zero_mul,zero_add] using hAA
  exact cyclicRatio_upper_from_affine hp ht (by norm_num) hAA' (hC.trans hc) hBB
    (by linarith only [hu])

private theorem window_ratio_8 (p t : ℝ) (ha : (199/50 : ℝ) ≤ p) (hb : p ≤ (199/50 : ℝ))
    (ht : t ∈ Set.Icc (1/2:ℝ) 2) (hl : (179/256 : ℝ) ≤ t) (hu : t ≤ (91/128 : ℝ)) :
    cyclicRatio p t ≤ (147/100 : ℝ) := by
  have hp : 1 < p := by linarith only [ha]
  have hpt : 0 ≤ t := by linarith only [ht.1]
  have hnormA : (1530905513259/1250000000000 : ℝ) ≤ lpNorm (199/50 : ℝ) ![(179/256 : ℝ),1,1] := by
    have h0 : (179/256 : ℝ)^(199/50 : ℝ) ≥ (2407465107203/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(179/256:ℚ)) (y:=(2407465107203/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨179, 128, -1⟩ ⟨2407465107203, 1250000000000, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (1 : ℝ)^(199/50 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have h2 : (1 : ℝ)^(199/50 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have hroot : (22407465107203/10000000000000 : ℝ)^(50/199 : ℝ) ≥ (1530905513259/1250000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(22407465107203/10000000000000:ℚ)) (y:=(1530905513259/1250000000000:ℚ)) (p:=(50/199:ℚ)) ⟨22407465107203, 20000000000000, 1⟩ ⟨1530905513259, 1250000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (179/256 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ))]
    linarith only [h0,h1,h2]
  have hnormB : lpNorm (199/50 : ℝ) ![2,(77/256 : ℝ),(77/256 : ℝ)] ≤ (2500667195151/1250000000000 : ℝ) := by
    have h0 : (2 : ℝ)^(199/50 : ℝ) ≤ (78898616359469/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(78898616359469/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, 1⟩ ⟨78898616359469, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (77/256 : ℝ)^(199/50 : ℝ) ≤ (83837443033/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(77/256:ℚ)) (y:=(83837443033/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨77, 64, -2⟩ ⟨83837443033, 78125000000, -7⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h2 : (77/256 : ℝ)^(199/50 : ℝ) ≤ (83837443033/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(77/256:ℚ)) (y:=(83837443033/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨77, 64, -2⟩ ⟨83837443033, 78125000000, -7⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hroot : (39491226901251/2500000000000 : ℝ)^(50/199 : ℝ) ≤ (2500667195151/1250000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(39491226901251/2500000000000:ℚ)) (y:=(2500667195151/1250000000000:ℚ)) (p:=(50/199:ℚ)) ⟨39491226901251, 20000000000000, 3⟩ ⟨2500667195151, 2500000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans _ hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (77/256 : ℝ))]
    linarith only [h0,h1,h2]
  have hAA : (1530905513259/1250000000000 : ℝ) ≤ cyclicA p t := by
    rw [cyclicA_eq_norm hpt]
    apply hnormA.trans
    apply (lpNorm_antitone_exponent_three hp.le hb _).trans
    apply lp_mono_coordinatewise p (by linarith only [hp])
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,abs_of_nonneg hpt] <;> exact hl
  have hBB : cyclicB p t ≤ (2500667195151/1250000000000 : ℝ) := by
    rw [cyclicB_eq_norm]
    refine (lpNorm_antitone_exponent_three (by norm_num) ha _).trans (?_ : _ ≤ _)
    apply le_trans _ hnormB
    apply lp_mono_coordinatewise _ (by norm_num)
    have hh : |1-t| ≤ (77/256 : ℝ) := abs_le.mpr ⟨by linarith only [hu],by linarith only [hl]⟩
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;> exact hh
  have hC : (6589458339277/5000000000000 : ℝ) ≤ (3:ℝ)^(50/199 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3:ℚ)) (y:=(6589458339277/5000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨3, 2, 1⟩ ⟨6589458339277, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hc := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by linarith only [hp]) hb)
  rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num] at hc
  have hAA' : (0:ℝ)*t+(1530905513259/1250000000000 : ℝ) ≤ cyclicA p t := by simpa only [zero_mul,zero_add] using hAA
  exact cyclicRatio_upper_from_affine hp ht (by norm_num) hAA' (hC.trans hc) hBB
    (by linarith only [hu])

private theorem window_ratio_9 (p t : ℝ) (ha : (199/50 : ℝ) ≤ p) (hb : p ≤ (199/50 : ℝ))
    (ht : t ∈ Set.Icc (1/2:ℝ) 2) (hl : (91/128 : ℝ) ≤ t) (hu : t ≤ (185/256 : ℝ)) :
    cyclicRatio p t ≤ (147/100 : ℝ) := by
  have hp : 1 < p := by linarith only [ha]
  have hpt : 0 ≤ t := by linarith only [ht.1]
  have hnormA : (6134896162143/5000000000000 : ℝ) ≤ lpNorm (199/50 : ℝ) ![(91/128 : ℝ),1,1] := by
    have h0 : (91/128 : ℝ)^(199/50 : ℝ) ≥ (2572107183017/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(91/128:ℚ)) (y:=(2572107183017/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨91, 64, -1⟩ ⟨2572107183017, 2500000000000, -2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (1 : ℝ)^(199/50 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have h2 : (1 : ℝ)^(199/50 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have hroot : (22572107183017/10000000000000 : ℝ)^(50/199 : ℝ) ≥ (6134896162143/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(22572107183017/10000000000000:ℚ)) (y:=(6134896162143/5000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨22572107183017, 20000000000000, 1⟩ ⟨6134896162143, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (91/128 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ))]
    linarith only [h0,h1,h2]
  have hnormB : lpNorm (199/50 : ℝ) ![2,(37/128 : ℝ),(37/128 : ℝ)] ≤ (625142405677/312500000000 : ℝ) := by
    have h0 : (2 : ℝ)^(199/50 : ℝ) ≤ (78898616359469/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(78898616359469/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, 1⟩ ⟨78898616359469, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (37/128 : ℝ)^(199/50 : ℝ) ≤ (71572664039/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(37/128:ℚ)) (y:=(71572664039/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨37, 32, -2⟩ ⟨71572664039, 39062500000, -8⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h2 : (37/128 : ℝ)^(199/50 : ℝ) ≤ (71572664039/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(37/128:ℚ)) (y:=(71572664039/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨37, 32, -2⟩ ⟨71572664039, 39062500000, -8⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hroot : (19742547255877/1250000000000 : ℝ)^(50/199 : ℝ) ≤ (625142405677/312500000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(19742547255877/1250000000000:ℚ)) (y:=(625142405677/312500000000:ℚ)) (p:=(50/199:ℚ)) ⟨19742547255877, 10000000000000, 3⟩ ⟨625142405677, 625000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans _ hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (37/128 : ℝ))]
    linarith only [h0,h1,h2]
  have hAA : (6134896162143/5000000000000 : ℝ) ≤ cyclicA p t := by
    rw [cyclicA_eq_norm hpt]
    apply hnormA.trans
    apply (lpNorm_antitone_exponent_three hp.le hb _).trans
    apply lp_mono_coordinatewise p (by linarith only [hp])
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,abs_of_nonneg hpt] <;> exact hl
  have hBB : cyclicB p t ≤ (625142405677/312500000000 : ℝ) := by
    rw [cyclicB_eq_norm]
    refine (lpNorm_antitone_exponent_three (by norm_num) ha _).trans (?_ : _ ≤ _)
    apply le_trans _ hnormB
    apply lp_mono_coordinatewise _ (by norm_num)
    have hh : |1-t| ≤ (37/128 : ℝ) := abs_le.mpr ⟨by linarith only [hu],by linarith only [hl]⟩
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;> exact hh
  have hC : (6589458339277/5000000000000 : ℝ) ≤ (3:ℝ)^(50/199 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3:ℚ)) (y:=(6589458339277/5000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨3, 2, 1⟩ ⟨6589458339277, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hc := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by linarith only [hp]) hb)
  rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num] at hc
  have hAA' : (0:ℝ)*t+(6134896162143/5000000000000 : ℝ) ≤ cyclicA p t := by simpa only [zero_mul,zero_add] using hAA
  exact cyclicRatio_upper_from_affine hp ht (by norm_num) hAA' (hC.trans hc) hBB
    (by linarith only [hu])

private theorem window_ratio_10 (p t : ℝ) (ha : (199/50 : ℝ) ≤ p) (hb : p ≤ (199/50 : ℝ))
    (ht : t ∈ Set.Icc (1/2:ℝ) 2) (hl : (185/256 : ℝ) ≤ t) (hu : t ≤ (47/64 : ℝ)) :
    cyclicRatio p t ≤ (147/100 : ℝ) := by
  have hp : 1 < p := by linarith only [ha]
  have hpt : 0 ≤ t := by linarith only [ht.1]
  have hnormA : (12293343546673/10000000000000 : ℝ) ≤ lpNorm (199/50 : ℝ) ![(185/256 : ℝ),1,1] := by
    have h0 : (185/256 : ℝ)^(199/50 : ℝ) ≥ (1372519177823/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(185/256:ℚ)) (y:=(1372519177823/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨185, 128, -1⟩ ⟨1372519177823, 1250000000000, -2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (1 : ℝ)^(199/50 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have h2 : (1 : ℝ)^(199/50 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have hroot : (11372519177823/5000000000000 : ℝ)^(50/199 : ℝ) ≥ (12293343546673/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(11372519177823/5000000000000:ℚ)) (y:=(12293343546673/10000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨11372519177823, 10000000000000, 1⟩ ⟨12293343546673, 10000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (185/256 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ))]
    linarith only [h0,h1,h2]
  have hnormB : lpNorm (199/50 : ℝ) ![2,(71/256 : ℝ),(71/256 : ℝ)] ≤ (1250241571483/625000000000 : ℝ) := by
    have h0 : (2 : ℝ)^(199/50 : ℝ) ≤ (78898616359469/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(78898616359469/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, 1⟩ ⟨78898616359469, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (71/256 : ℝ)^(199/50 : ℝ) ≤ (15175855219/2500000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(71/256:ℚ)) (y:=(15175855219/2500000000000:ℚ)) (p:=(199/50:ℚ)) ⟨71, 64, -2⟩ ⟨15175855219, 9765625000, -8⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h2 : (71/256 : ℝ)^(199/50 : ℝ) ≤ (15175855219/2500000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(71/256:ℚ)) (y:=(15175855219/2500000000000:ℚ)) (p:=(199/50:ℚ)) ⟨71, 64, -2⟩ ⟨15175855219, 9765625000, -8⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hroot : (15791863956069/1000000000000 : ℝ)^(50/199 : ℝ) ≤ (1250241571483/625000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(15791863956069/1000000000000:ℚ)) (y:=(1250241571483/625000000000:ℚ)) (p:=(50/199:ℚ)) ⟨15791863956069, 8000000000000, 3⟩ ⟨1250241571483, 1250000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans _ hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (71/256 : ℝ))]
    linarith only [h0,h1,h2]
  have hAA : (12293343546673/10000000000000 : ℝ) ≤ cyclicA p t := by
    rw [cyclicA_eq_norm hpt]
    apply hnormA.trans
    apply (lpNorm_antitone_exponent_three hp.le hb _).trans
    apply lp_mono_coordinatewise p (by linarith only [hp])
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,abs_of_nonneg hpt] <;> exact hl
  have hBB : cyclicB p t ≤ (1250241571483/625000000000 : ℝ) := by
    rw [cyclicB_eq_norm]
    refine (lpNorm_antitone_exponent_three (by norm_num) ha _).trans (?_ : _ ≤ _)
    apply le_trans _ hnormB
    apply lp_mono_coordinatewise _ (by norm_num)
    have hh : |1-t| ≤ (71/256 : ℝ) := abs_le.mpr ⟨by linarith only [hu],by linarith only [hl]⟩
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;> exact hh
  have hC : (6589458339277/5000000000000 : ℝ) ≤ (3:ℝ)^(50/199 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3:ℚ)) (y:=(6589458339277/5000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨3, 2, 1⟩ ⟨6589458339277, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hc := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by linarith only [hp]) hb)
  rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num] at hc
  have hAA' : (0:ℝ)*t+(12293343546673/10000000000000 : ℝ) ≤ cyclicA p t := by simpa only [zero_mul,zero_add] using hAA
  exact cyclicRatio_upper_from_affine hp ht (by norm_num) hAA' (hC.trans hc) hBB
    (by linarith only [hu])

private theorem window_ratio_11 (p t : ℝ) (ha : (199/50 : ℝ) ≤ p) (hb : p ≤ (199/50 : ℝ))
    (ht : t ∈ Set.Icc (1/2:ℝ) 2) (hl : (47/64 : ℝ) ≤ t) (hu : t ≤ (191/256 : ℝ)) :
    cyclicRatio p t ≤ (147/100 : ℝ) := by
  have hp : 1 < p := by linarith only [ha]
  have hpt : 0 ≤ t := by linarith only [ht.1]
  have hnormA : (6158958517563/5000000000000 : ℝ) ≤ lpNorm (199/50 : ℝ) ![(47/64 : ℝ),1,1] := by
    have h0 : (47/64 : ℝ)^(199/50 : ℝ) ≥ (1463265666047/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(47/64:ℚ)) (y:=(1463265666047/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨47, 32, -1⟩ ⟨1463265666047, 1250000000000, -2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (1 : ℝ)^(199/50 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have h2 : (1 : ℝ)^(199/50 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have hroot : (11463265666047/5000000000000 : ℝ)^(50/199 : ℝ) ≥ (6158958517563/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(11463265666047/5000000000000:ℚ)) (y:=(6158958517563/5000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨11463265666047, 10000000000000, 1⟩ ⟨6158958517563, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (47/64 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ))]
    linarith only [h0,h1,h2]
  have hnormB : lpNorm (199/50 : ℝ) ![2,(17/64 : ℝ),(17/64 : ℝ)] ≤ (2500406885903/1250000000000 : ℝ) := by
    have h0 : (2 : ℝ)^(199/50 : ℝ) ≤ (78898616359469/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(78898616359469/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, 1⟩ ⟨78898616359469, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (17/64 : ℝ)^(199/50 : ℝ) ≤ (25559974427/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(17/64:ℚ)) (y:=(25559974427/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨17, 16, -2⟩ ⟨25559974427, 19531250000, -8⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h2 : (17/64 : ℝ)^(199/50 : ℝ) ≤ (25559974427/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(17/64:ℚ)) (y:=(25559974427/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨17, 16, -2⟩ ⟨25559974427, 19531250000, -8⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hroot : (78949736308323/5000000000000 : ℝ)^(50/199 : ℝ) ≤ (2500406885903/1250000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(78949736308323/5000000000000:ℚ)) (y:=(2500406885903/1250000000000:ℚ)) (p:=(50/199:ℚ)) ⟨78949736308323, 40000000000000, 3⟩ ⟨2500406885903, 2500000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans _ hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (17/64 : ℝ))]
    linarith only [h0,h1,h2]
  have hAA : (6158958517563/5000000000000 : ℝ) ≤ cyclicA p t := by
    rw [cyclicA_eq_norm hpt]
    apply hnormA.trans
    apply (lpNorm_antitone_exponent_three hp.le hb _).trans
    apply lp_mono_coordinatewise p (by linarith only [hp])
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,abs_of_nonneg hpt] <;> exact hl
  have hBB : cyclicB p t ≤ (2500406885903/1250000000000 : ℝ) := by
    rw [cyclicB_eq_norm]
    refine (lpNorm_antitone_exponent_three (by norm_num) ha _).trans (?_ : _ ≤ _)
    apply le_trans _ hnormB
    apply lp_mono_coordinatewise _ (by norm_num)
    have hh : |1-t| ≤ (17/64 : ℝ) := abs_le.mpr ⟨by linarith only [hu],by linarith only [hl]⟩
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;> exact hh
  have hC : (6589458339277/5000000000000 : ℝ) ≤ (3:ℝ)^(50/199 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3:ℚ)) (y:=(6589458339277/5000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨3, 2, 1⟩ ⟨6589458339277, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hc := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by linarith only [hp]) hb)
  rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num] at hc
  have hAA' : (0:ℝ)*t+(6158958517563/5000000000000 : ℝ) ≤ cyclicA p t := by simpa only [zero_mul,zero_add] using hAA
  exact cyclicRatio_upper_from_affine hp ht (by norm_num) hAA' (hC.trans hc) hBB
    (by linarith only [hu])

private theorem window_ratio_12 (p t : ℝ) (ha : (199/50 : ℝ) ≤ p) (hb : p ≤ (199/50 : ℝ))
    (ht : t ∈ Set.Icc (1/2:ℝ) 2) (hl : (191/256 : ℝ) ≤ t) (hu : t ≤ (385/512 : ℝ)) :
    cyclicRatio p t ≤ (147/100 : ℝ) := by
  have hp : 1 < p := by linarith only [ha]
  have hpt : 0 ≤ t := by linarith only [ht.1]
  have hnormA : (12343531304477/10000000000000 : ℝ) ≤ lpNorm (199/50 : ℝ) ![(191/256 : ℝ),1,1] := by
    have h0 : (191/256 : ℝ)^(199/50 : ℝ) ≥ (779215796979/2500000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(191/256:ℚ)) (y:=(779215796979/2500000000000:ℚ)) (p:=(199/50:ℚ)) ⟨191, 128, -1⟩ ⟨779215796979, 625000000000, -2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (1 : ℝ)^(199/50 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have h2 : (1 : ℝ)^(199/50 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have hroot : (5779215796979/2500000000000 : ℝ)^(50/199 : ℝ) ≥ (12343531304477/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(5779215796979/2500000000000:ℚ)) (y:=(12343531304477/10000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨5779215796979, 5000000000000, 1⟩ ⟨12343531304477, 10000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (191/256 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ))]
    linarith only [h0,h1,h2]
  have hnormB : lpNorm (199/50 : ℝ) ![2,(65/256 : ℝ),(65/256 : ℝ)] ≤ (10001360064891/5000000000000 : ℝ) := by
    have h0 : (2 : ℝ)^(199/50 : ℝ) ≤ (78898616359469/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(78898616359469/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, 1⟩ ⟨78898616359469, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (65/256 : ℝ)^(199/50 : ℝ) ≤ (21358468169/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(65/256:ℚ)) (y:=(21358468169/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨65, 64, -2⟩ ⟨21358468169, 19531250000, -8⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h2 : (65/256 : ℝ)^(199/50 : ℝ) ≤ (21358468169/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(65/256:ℚ)) (y:=(21358468169/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨65, 64, -2⟩ ⟨21358468169, 19531250000, -8⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hroot : (78941333295807/5000000000000 : ℝ)^(50/199 : ℝ) ≤ (10001360064891/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(78941333295807/5000000000000:ℚ)) (y:=(10001360064891/5000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨78941333295807, 40000000000000, 3⟩ ⟨10001360064891, 10000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans _ hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (65/256 : ℝ))]
    linarith only [h0,h1,h2]
  have hAA : (12343531304477/10000000000000 : ℝ) ≤ cyclicA p t := by
    rw [cyclicA_eq_norm hpt]
    apply hnormA.trans
    apply (lpNorm_antitone_exponent_three hp.le hb _).trans
    apply lp_mono_coordinatewise p (by linarith only [hp])
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,abs_of_nonneg hpt] <;> exact hl
  have hBB : cyclicB p t ≤ (10001360064891/5000000000000 : ℝ) := by
    rw [cyclicB_eq_norm]
    refine (lpNorm_antitone_exponent_three (by norm_num) ha _).trans (?_ : _ ≤ _)
    apply le_trans _ hnormB
    apply lp_mono_coordinatewise _ (by norm_num)
    have hh : |1-t| ≤ (65/256 : ℝ) := abs_le.mpr ⟨by linarith only [hu],by linarith only [hl]⟩
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;> exact hh
  have hC : (6589458339277/5000000000000 : ℝ) ≤ (3:ℝ)^(50/199 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3:ℚ)) (y:=(6589458339277/5000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨3, 2, 1⟩ ⟨6589458339277, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hc := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by linarith only [hp]) hb)
  rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num] at hc
  have hAA' : (0:ℝ)*t+(12343531304477/10000000000000 : ℝ) ≤ cyclicA p t := by simpa only [zero_mul,zero_add] using hAA
  exact cyclicRatio_upper_from_affine hp ht (by norm_num) hAA' (hC.trans hc) hBB
    (by linarith only [hu])

private theorem window_ratio_13 (p t : ℝ) (ha : (199/50 : ℝ) ≤ p) (hb : p ≤ (199/50 : ℝ))
    (ht : t ∈ Set.Icc (1/2:ℝ) 2) (hl : (385/512 : ℝ) ≤ t) (hu : t ≤ (97/128 : ℝ)) :
    cyclicRatio p t ≤ (147/100 : ℝ) := by
  have hp : 1 < p := by linarith only [ha]
  have hpt : 0 ≤ t := by linarith only [ht.1]
  have hnormA : (12356734302819/10000000000000 : ℝ) ≤ lpNorm (199/50 : ℝ) ![(385/512 : ℝ),1,1] := by
    have h0 : (385/512 : ℝ)^(199/50 : ℝ) ≥ (1607715737941/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(385/512:ℚ)) (y:=(1607715737941/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨385, 256, -1⟩ ⟨1607715737941, 1250000000000, -2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (1 : ℝ)^(199/50 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have h2 : (1 : ℝ)^(199/50 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have hroot : (11607715737941/5000000000000 : ℝ)^(50/199 : ℝ) ≥ (12356734302819/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(11607715737941/5000000000000:ℚ)) (y:=(12356734302819/10000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨11607715737941, 10000000000000, 1⟩ ⟨12356734302819, 10000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (385/512 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ))]
    linarith only [h0,h1,h2]
  have hnormB : lpNorm (199/50 : ℝ) ![2,(127/512 : ℝ),(127/512 : ℝ)] ≤ (20002478801217/10000000000000 : ℝ) := by
    have h0 : (2 : ℝ)^(199/50 : ℝ) ≤ (78898616359469/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(78898616359469/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, 1⟩ ⟨78898616359469, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (127/512 : ℝ)^(199/50 : ℝ) ≤ (7785282217/2000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(127/512:ℚ)) (y:=(7785282217/2000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨127, 64, -3⟩ ⟨7785282217, 3906250000, -9⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h2 : (127/512 : ℝ)^(199/50 : ℝ) ≤ (7785282217/2000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(127/512:ℚ)) (y:=(7785282217/2000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨127, 64, -3⟩ ⟨7785282217, 3906250000, -9⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hroot : (39468771385277/2500000000000 : ℝ)^(50/199 : ℝ) ≤ (20002478801217/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(39468771385277/2500000000000:ℚ)) (y:=(20002478801217/10000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨39468771385277, 20000000000000, 3⟩ ⟨20002478801217, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans _ hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (127/512 : ℝ))]
    linarith only [h0,h1,h2]
  have hAA : (12356734302819/10000000000000 : ℝ) ≤ cyclicA p t := by
    rw [cyclicA_eq_norm hpt]
    apply hnormA.trans
    apply (lpNorm_antitone_exponent_three hp.le hb _).trans
    apply lp_mono_coordinatewise p (by linarith only [hp])
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,abs_of_nonneg hpt] <;> exact hl
  have hBB : cyclicB p t ≤ (20002478801217/10000000000000 : ℝ) := by
    rw [cyclicB_eq_norm]
    refine (lpNorm_antitone_exponent_three (by norm_num) ha _).trans (?_ : _ ≤ _)
    apply le_trans _ hnormB
    apply lp_mono_coordinatewise _ (by norm_num)
    have hh : |1-t| ≤ (127/512 : ℝ) := abs_le.mpr ⟨by linarith only [hu],by linarith only [hl]⟩
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;> exact hh
  have hC : (6589458339277/5000000000000 : ℝ) ≤ (3:ℝ)^(50/199 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3:ℚ)) (y:=(6589458339277/5000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨3, 2, 1⟩ ⟨6589458339277, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hc := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by linarith only [hp]) hb)
  rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num] at hc
  have hAA' : (0:ℝ)*t+(12356734302819/10000000000000 : ℝ) ≤ cyclicA p t := by simpa only [zero_mul,zero_add] using hAA
  exact cyclicRatio_upper_from_affine hp ht (by norm_num) hAA' (hC.trans hc) hBB
    (by linarith only [hu])

private theorem window_ratio_14 (p t : ℝ) (ha : (199/50 : ℝ) ≤ p) (hb : p ≤ (199/50 : ℝ))
    (ht : t ∈ Set.Icc (1/2:ℝ) 2) (hl : (97/128 : ℝ) ≤ t) (hu : t ≤ (197/256 : ℝ)) :
    cyclicRatio p t ≤ (147/100 : ℝ) := by
  have hp : 1 < p := by linarith only [ha]
  have hpt : 0 ≤ t := by linarith only [ht.1]
  have hnormA : (6185102039433/5000000000000 : ℝ) ≤ lpNorm (199/50 : ℝ) ![(97/128 : ℝ),1,1] := by
    have h0 : (97/128 : ℝ)^(199/50 : ℝ) ≥ (1658157682907/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(97/128:ℚ)) (y:=(1658157682907/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨97, 64, -1⟩ ⟨1658157682907, 1250000000000, -2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (1 : ℝ)^(199/50 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have h2 : (1 : ℝ)^(199/50 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have hroot : (11658157682907/5000000000000 : ℝ)^(50/199 : ℝ) ≥ (6185102039433/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(11658157682907/5000000000000:ℚ)) (y:=(6185102039433/5000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨11658157682907, 10000000000000, 1⟩ ⟨6185102039433, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (97/128 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ))]
    linarith only [h0,h1,h2]
  have hnormB : lpNorm (199/50 : ℝ) ![2,(31/128 : ℝ),(31/128 : ℝ)] ≤ (20002253867991/10000000000000 : ℝ) := by
    have h0 : (2 : ℝ)^(199/50 : ℝ) ≤ (78898616359469/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(78898616359469/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, 1⟩ ⟨78898616359469, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (31/128 : ℝ)^(199/50 : ℝ) ≤ (35393528597/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(31/128:ℚ)) (y:=(35393528597/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨31, 16, -3⟩ ⟨35393528597, 19531250000, -9⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h2 : (31/128 : ℝ)^(199/50 : ℝ) ≤ (35393528597/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(31/128:ℚ)) (y:=(35393528597/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨31, 16, -3⟩ ⟨35393528597, 19531250000, -9⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hroot : (39467004944033/2500000000000 : ℝ)^(50/199 : ℝ) ≤ (20002253867991/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(39467004944033/2500000000000:ℚ)) (y:=(20002253867991/10000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨39467004944033, 20000000000000, 3⟩ ⟨20002253867991, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans _ hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (31/128 : ℝ))]
    linarith only [h0,h1,h2]
  have hAA : (6185102039433/5000000000000 : ℝ) ≤ cyclicA p t := by
    rw [cyclicA_eq_norm hpt]
    apply hnormA.trans
    apply (lpNorm_antitone_exponent_three hp.le hb _).trans
    apply lp_mono_coordinatewise p (by linarith only [hp])
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,abs_of_nonneg hpt] <;> exact hl
  have hBB : cyclicB p t ≤ (20002253867991/10000000000000 : ℝ) := by
    rw [cyclicB_eq_norm]
    refine (lpNorm_antitone_exponent_three (by norm_num) ha _).trans (?_ : _ ≤ _)
    apply le_trans _ hnormB
    apply lp_mono_coordinatewise _ (by norm_num)
    have hh : |1-t| ≤ (31/128 : ℝ) := abs_le.mpr ⟨by linarith only [hu],by linarith only [hl]⟩
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;> exact hh
  have hC : (6589458339277/5000000000000 : ℝ) ≤ (3:ℝ)^(50/199 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3:ℚ)) (y:=(6589458339277/5000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨3, 2, 1⟩ ⟨6589458339277, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hc := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by linarith only [hp]) hb)
  rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num] at hc
  have hAA' : (0:ℝ)*t+(6185102039433/5000000000000 : ℝ) ≤ cyclicA p t := by simpa only [zero_mul,zero_add] using hAA
  exact cyclicRatio_upper_from_affine hp ht (by norm_num) hAA' (hC.trans hc) hBB
    (by linarith only [hu])

private theorem window_ratio_15 (p t : ℝ) (ha : (199/50 : ℝ) ≤ p) (hb : p ≤ (199/50 : ℝ))
    (ht : t ∈ Set.Icc (1/2:ℝ) 2) (hl : (197/256 : ℝ) ≤ t) (hu : t ≤ (25/32 : ℝ)) :
    cyclicRatio p t ≤ (147/100 : ℝ) := by
  have hp : 1 < p := by linarith only [ha]
  have hpt : 0 ≤ t := by linarith only [ht.1]
  have hnormA : (12397952250263/10000000000000 : ℝ) ≤ lpNorm (199/50 : ℝ) ![(197/256 : ℝ),1,1] := by
    have h0 : (197/256 : ℝ)^(199/50 : ℝ) ≥ (1762586837127/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(197/256:ℚ)) (y:=(1762586837127/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨197, 128, -1⟩ ⟨1762586837127, 1250000000000, -2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (1 : ℝ)^(199/50 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have h2 : (1 : ℝ)^(199/50 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have hroot : (11762586837127/5000000000000 : ℝ)^(50/199 : ℝ) ≥ (12397952250263/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(11762586837127/5000000000000:ℚ)) (y:=(12397952250263/10000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨11762586837127, 10000000000000, 1⟩ ⟨12397952250263, 10000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (197/256 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ))]
    linarith only [h0,h1,h2]
  have hnormB : lpNorm (199/50 : ℝ) ![2,(59/256 : ℝ),(59/256 : ℝ)] ≤ (10000925089227/5000000000000 : ℝ) := by
    have h0 : (2 : ℝ)^(199/50 : ℝ) ≤ (78898616359469/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(78898616359469/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, 1⟩ ⟨78898616359469, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (59/256 : ℝ)^(199/50 : ℝ) ≤ (29053331831/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(59/256:ℚ)) (y:=(29053331831/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨59, 32, -3⟩ ⟨29053331831, 19531250000, -9⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h2 : (59/256 : ℝ)^(199/50 : ℝ) ≤ (29053331831/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(59/256:ℚ)) (y:=(29053331831/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨59, 32, -3⟩ ⟨29053331831, 19531250000, -9⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hroot : (789276696913/50000000000 : ℝ)^(50/199 : ℝ) ≤ (10000925089227/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(789276696913/50000000000:ℚ)) (y:=(10000925089227/5000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨789276696913, 400000000000, 3⟩ ⟨10000925089227, 10000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans _ hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (59/256 : ℝ))]
    linarith only [h0,h1,h2]
  have hAA : (12397952250263/10000000000000 : ℝ) ≤ cyclicA p t := by
    rw [cyclicA_eq_norm hpt]
    apply hnormA.trans
    apply (lpNorm_antitone_exponent_three hp.le hb _).trans
    apply lp_mono_coordinatewise p (by linarith only [hp])
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,abs_of_nonneg hpt] <;> exact hl
  have hBB : cyclicB p t ≤ (10000925089227/5000000000000 : ℝ) := by
    rw [cyclicB_eq_norm]
    refine (lpNorm_antitone_exponent_three (by norm_num) ha _).trans (?_ : _ ≤ _)
    apply le_trans _ hnormB
    apply lp_mono_coordinatewise _ (by norm_num)
    have hh : |1-t| ≤ (59/256 : ℝ) := abs_le.mpr ⟨by linarith only [hu],by linarith only [hl]⟩
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;> exact hh
  have hC : (6589458339277/5000000000000 : ℝ) ≤ (3:ℝ)^(50/199 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3:ℚ)) (y:=(6589458339277/5000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨3, 2, 1⟩ ⟨6589458339277, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hc := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by linarith only [hp]) hb)
  rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num] at hc
  have hAA' : (0:ℝ)*t+(12397952250263/10000000000000 : ℝ) ≤ cyclicA p t := by simpa only [zero_mul,zero_add] using hAA
  exact cyclicRatio_upper_from_affine hp ht (by norm_num) hAA' (hC.trans hc) hBB
    (by linarith only [hu])

private theorem window_ratio_16 (p t : ℝ) (ha : (199/50 : ℝ) ≤ p) (hb : p ≤ (199/50 : ℝ))
    (ht : t ∈ Set.Icc (1/2:ℝ) 2) (hl : (25/32 : ℝ) ≤ t) (hu : t ≤ (203/256 : ℝ)) :
    cyclicRatio p t ≤ (147/100 : ℝ) := by
  have hp : 1 < p := by linarith only [ha]
  have hpt : 0 ≤ t := by linarith only [ht.1]
  have hnormA : (6213395919699/5000000000000 : ℝ) ≤ lpNorm (199/50 : ℝ) ![(25/32 : ℝ),1,1] := by
    have h0 : (25/32 : ℝ)^(199/50 : ℝ) ≥ (1871864143053/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(25/32:ℚ)) (y:=(1871864143053/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨25, 16, -1⟩ ⟨1871864143053, 1250000000000, -2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (1 : ℝ)^(199/50 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have h2 : (1 : ℝ)^(199/50 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have hroot : (11871864143053/5000000000000 : ℝ)^(50/199 : ℝ) ≥ (6213395919699/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(11871864143053/5000000000000:ℚ)) (y:=(6213395919699/5000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨11871864143053, 10000000000000, 1⟩ ⟨6213395919699, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (25/32 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ))]
    linarith only [h0,h1,h2]
  have hnormB : lpNorm (199/50 : ℝ) ![2,(7/32 : ℝ),(7/32 : ℝ)] ≤ (5000375804689/2500000000000 : ℝ) := by
    have h0 : (2 : ℝ)^(199/50 : ℝ) ≤ (78898616359469/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(78898616359469/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, 1⟩ ⟨78898616359469, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (7/32 : ℝ)^(199/50 : ℝ) ≤ (23604417391/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(7/32:ℚ)) (y:=(23604417391/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨7, 4, -3⟩ ⟨23604417391, 19531250000, -9⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h2 : (7/32 : ℝ)^(199/50 : ℝ) ≤ (23604417391/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(7/32:ℚ)) (y:=(23604417391/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨7, 4, -3⟩ ⟨23604417391, 19531250000, -9⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hroot : (3946111038843/250000000000 : ℝ)^(50/199 : ℝ) ≤ (5000375804689/2500000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3946111038843/250000000000:ℚ)) (y:=(5000375804689/2500000000000:ℚ)) (p:=(50/199:ℚ)) ⟨3946111038843, 2000000000000, 3⟩ ⟨5000375804689, 5000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans _ hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (7/32 : ℝ))]
    linarith only [h0,h1,h2]
  have hAA : (6213395919699/5000000000000 : ℝ) ≤ cyclicA p t := by
    rw [cyclicA_eq_norm hpt]
    apply hnormA.trans
    apply (lpNorm_antitone_exponent_three hp.le hb _).trans
    apply lp_mono_coordinatewise p (by linarith only [hp])
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,abs_of_nonneg hpt] <;> exact hl
  have hBB : cyclicB p t ≤ (5000375804689/2500000000000 : ℝ) := by
    rw [cyclicB_eq_norm]
    refine (lpNorm_antitone_exponent_three (by norm_num) ha _).trans (?_ : _ ≤ _)
    apply le_trans _ hnormB
    apply lp_mono_coordinatewise _ (by norm_num)
    have hh : |1-t| ≤ (7/32 : ℝ) := abs_le.mpr ⟨by linarith only [hu],by linarith only [hl]⟩
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;> exact hh
  have hC : (6589458339277/5000000000000 : ℝ) ≤ (3:ℝ)^(50/199 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3:ℚ)) (y:=(6589458339277/5000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨3, 2, 1⟩ ⟨6589458339277, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hc := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by linarith only [hp]) hb)
  rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num] at hc
  have hAA' : (0:ℝ)*t+(6213395919699/5000000000000 : ℝ) ≤ cyclicA p t := by simpa only [zero_mul,zero_add] using hAA
  exact cyclicRatio_upper_from_affine hp ht (by norm_num) hAA' (hC.trans hc) hBB
    (by linarith only [hu])

private theorem window_ratio_17 (p t : ℝ) (ha : (199/50 : ℝ) ≤ p) (hb : p ≤ (199/50 : ℝ))
    (ht : t ∈ Set.Icc (1/2:ℝ) 2) (hl : (203/256 : ℝ) ≤ t) (hu : t ≤ (103/128 : ℝ)) :
    cyclicRatio p t ≤ (147/100 : ℝ) := by
  have hp : 1 < p := by linarith only [ha]
  have hpt : 0 ≤ t := by linarith only [ht.1]
  have hnormA : (6228368979651/5000000000000 : ℝ) ≤ lpNorm (199/50 : ℝ) ![(203/256 : ℝ),1,1] := by
    have h0 : (203/256 : ℝ)^(199/50 : ℝ) ≥ (496534217163/1250000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(203/256:ℚ)) (y:=(496534217163/1250000000000:ℚ)) (p:=(199/50:ℚ)) ⟨203, 128, -1⟩ ⟨496534217163, 312500000000, -2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (1 : ℝ)^(199/50 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have h2 : (1 : ℝ)^(199/50 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have hroot : (2996534217163/1250000000000 : ℝ)^(50/199 : ℝ) ≥ (6228368979651/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2996534217163/1250000000000:ℚ)) (y:=(6228368979651/5000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨2996534217163, 2500000000000, 1⟩ ⟨6228368979651, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (203/256 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ))]
    linarith only [h0,h1,h2]
  have hnormB : lpNorm (199/50 : ℝ) ![2,(53/256 : ℝ),(53/256 : ℝ)] ≤ (20001207428353/10000000000000 : ℝ) := by
    have h0 : (2 : ℝ)^(199/50 : ℝ) ≤ (78898616359469/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(78898616359469/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, 1⟩ ⟨78898616359469, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (53/256 : ℝ)^(199/50 : ℝ) ≤ (18959326213/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(53/256:ℚ)) (y:=(18959326213/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨53, 32, -3⟩ ⟨18959326213, 9765625000, -10⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h2 : (53/256 : ℝ)^(199/50 : ℝ) ≤ (18959326213/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(53/256:ℚ)) (y:=(18959326213/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨53, 32, -3⟩ ⟨18959326213, 9765625000, -10⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hroot : (39458787842841/2500000000000 : ℝ)^(50/199 : ℝ) ≤ (20001207428353/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(39458787842841/2500000000000:ℚ)) (y:=(20001207428353/10000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨39458787842841, 20000000000000, 3⟩ ⟨20001207428353, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans _ hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (53/256 : ℝ))]
    linarith only [h0,h1,h2]
  have hAA : (6228368979651/5000000000000 : ℝ) ≤ cyclicA p t := by
    rw [cyclicA_eq_norm hpt]
    apply hnormA.trans
    apply (lpNorm_antitone_exponent_three hp.le hb _).trans
    apply lp_mono_coordinatewise p (by linarith only [hp])
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,abs_of_nonneg hpt] <;> exact hl
  have hBB : cyclicB p t ≤ (20001207428353/10000000000000 : ℝ) := by
    rw [cyclicB_eq_norm]
    refine (lpNorm_antitone_exponent_three (by norm_num) ha _).trans (?_ : _ ≤ _)
    apply le_trans _ hnormB
    apply lp_mono_coordinatewise _ (by norm_num)
    have hh : |1-t| ≤ (53/256 : ℝ) := abs_le.mpr ⟨by linarith only [hu],by linarith only [hl]⟩
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;> exact hh
  have hC : (6589458339277/5000000000000 : ℝ) ≤ (3:ℝ)^(50/199 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3:ℚ)) (y:=(6589458339277/5000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨3, 2, 1⟩ ⟨6589458339277, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hc := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by linarith only [hp]) hb)
  rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num] at hc
  have hAA' : (0:ℝ)*t+(6228368979651/5000000000000 : ℝ) ≤ cyclicA p t := by simpa only [zero_mul,zero_add] using hAA
  exact cyclicRatio_upper_from_affine hp ht (by norm_num) hAA' (hC.trans hc) hBB
    (by linarith only [hu])

private theorem window_ratio_18 (p t : ℝ) (ha : (199/50 : ℝ) ≤ p) (hb : p ≤ (199/50 : ℝ))
    (ht : t ∈ Set.Icc (1/2:ℝ) 2) (hl : (103/128 : ℝ) ≤ t) (hu : t ≤ (209/256 : ℝ)) :
    cyclicRatio p t ≤ (147/100 : ℝ) := by
  have hp : 1 < p := by linarith only [ha]
  have hpt : 0 ≤ t := by linarith only [ht.1]
  have hnormA : (12487804781693/10000000000000 : ℝ) ≤ lpNorm (199/50 : ℝ) ![(103/128 : ℝ),1,1] := by
    have h0 : (103/128 : ℝ)^(199/50 : ℝ) ≥ (4211108925527/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(103/128:ℚ)) (y:=(4211108925527/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨103, 64, -1⟩ ⟨4211108925527, 2500000000000, -2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (1 : ℝ)^(199/50 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have h2 : (1 : ℝ)^(199/50 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have hroot : (24211108925527/10000000000000 : ℝ)^(50/199 : ℝ) ≥ (12487804781693/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(24211108925527/10000000000000:ℚ)) (y:=(12487804781693/10000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨24211108925527, 20000000000000, 1⟩ ⟨12487804781693, 10000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (103/128 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ))]
    linarith only [h0,h1,h2]
  have hnormB : lpNorm (199/50 : ℝ) ![2,(25/128 : ℝ),(25/128 : ℝ)] ≤ (20000957529387/10000000000000 : ℝ) := by
    have h0 : (2 : ℝ)^(199/50 : ℝ) ≤ (78898616359469/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(78898616359469/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, 1⟩ ⟨78898616359469, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (25/128 : ℝ)^(199/50 : ℝ) ≤ (15035073493/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(25/128:ℚ)) (y:=(15035073493/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨25, 16, -3⟩ ⟨15035073493, 9765625000, -10⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h2 : (25/128 : ℝ)^(199/50 : ℝ) ≤ (15035073493/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(25/128:ℚ)) (y:=(15035073493/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨25, 16, -3⟩ ⟨15035073493, 9765625000, -10⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hroot : (39456825716481/2500000000000 : ℝ)^(50/199 : ℝ) ≤ (20000957529387/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(39456825716481/2500000000000:ℚ)) (y:=(20000957529387/10000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨39456825716481, 20000000000000, 3⟩ ⟨20000957529387, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans _ hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (25/128 : ℝ))]
    linarith only [h0,h1,h2]
  have hAA : (12487804781693/10000000000000 : ℝ) ≤ cyclicA p t := by
    rw [cyclicA_eq_norm hpt]
    apply hnormA.trans
    apply (lpNorm_antitone_exponent_three hp.le hb _).trans
    apply lp_mono_coordinatewise p (by linarith only [hp])
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,abs_of_nonneg hpt] <;> exact hl
  have hBB : cyclicB p t ≤ (20000957529387/10000000000000 : ℝ) := by
    rw [cyclicB_eq_norm]
    refine (lpNorm_antitone_exponent_three (by norm_num) ha _).trans (?_ : _ ≤ _)
    apply le_trans _ hnormB
    apply lp_mono_coordinatewise _ (by norm_num)
    have hh : |1-t| ≤ (25/128 : ℝ) := abs_le.mpr ⟨by linarith only [hu],by linarith only [hl]⟩
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;> exact hh
  have hC : (6589458339277/5000000000000 : ℝ) ≤ (3:ℝ)^(50/199 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3:ℚ)) (y:=(6589458339277/5000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨3, 2, 1⟩ ⟨6589458339277, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hc := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by linarith only [hp]) hb)
  rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num] at hc
  have hAA' : (0:ℝ)*t+(12487804781693/10000000000000 : ℝ) ≤ cyclicA p t := by simpa only [zero_mul,zero_add] using hAA
  exact cyclicRatio_upper_from_affine hp ht (by norm_num) hAA' (hC.trans hc) hBB
    (by linarith only [hu])

private theorem window_ratio_19 (p t : ℝ) (ha : (199/50 : ℝ) ≤ p) (hb : p ≤ (199/50 : ℝ))
    (ht : t ∈ Set.Icc (1/2:ℝ) 2) (hl : (209/256 : ℝ) ≤ t) (hu : t ≤ (53/64 : ℝ)) :
    cyclicRatio p t ≤ (147/100 : ℝ) := by
  have hp : 1 < p := by linarith only [ha]
  have hpt : 0 ≤ t := by linarith only [ht.1]
  have hnormA : (100160044051/80000000000 : ℝ) ≤ lpNorm (199/50 : ℝ) ![(209/256 : ℝ),1,1] := by
    have h0 : (209/256 : ℝ)^(199/50 : ℝ) ≥ (2230268554449/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(209/256:ℚ)) (y:=(2230268554449/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨209, 128, -1⟩ ⟨2230268554449, 1250000000000, -2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (1 : ℝ)^(199/50 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have h2 : (1 : ℝ)^(199/50 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have hroot : (12230268554449/5000000000000 : ℝ)^(50/199 : ℝ) ≥ (100160044051/80000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12230268554449/5000000000000:ℚ)) (y:=(100160044051/80000000000:ℚ)) (p:=(50/199:ℚ)) ⟨12230268554449, 10000000000000, 1⟩ ⟨100160044051, 80000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (209/256 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ))]
    linarith only [h0,h1,h2]
  have hnormB : lpNorm (199/50 : ℝ) ![2,(47/256 : ℝ),(47/256 : ℝ)] ≤ (20000748527449/10000000000000 : ℝ) := by
    have h0 : (2 : ℝ)^(199/50 : ℝ) ≤ (78898616359469/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(78898616359469/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, 1⟩ ⟨78898616359469, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (47/256 : ℝ)^(199/50 : ℝ) ≤ (587657681/500000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(47/256:ℚ)) (y:=(587657681/500000000000:ℚ)) (p:=(199/50:ℚ)) ⟨47, 32, -3⟩ ⟨587657681, 488281250, -10⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h2 : (47/256 : ℝ)^(199/50 : ℝ) ≤ (587657681/500000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(47/256:ℚ)) (y:=(587657681/500000000000:ℚ)) (p:=(199/50:ℚ)) ⟨47, 32, -3⟩ ⟨587657681, 488281250, -10⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hroot : (78910369513089/5000000000000 : ℝ)^(50/199 : ℝ) ≤ (20000748527449/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(78910369513089/5000000000000:ℚ)) (y:=(20000748527449/10000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨78910369513089, 40000000000000, 3⟩ ⟨20000748527449, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans _ hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (47/256 : ℝ))]
    linarith only [h0,h1,h2]
  have hAA : (100160044051/80000000000 : ℝ) ≤ cyclicA p t := by
    rw [cyclicA_eq_norm hpt]
    apply hnormA.trans
    apply (lpNorm_antitone_exponent_three hp.le hb _).trans
    apply lp_mono_coordinatewise p (by linarith only [hp])
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,abs_of_nonneg hpt] <;> exact hl
  have hBB : cyclicB p t ≤ (20000748527449/10000000000000 : ℝ) := by
    rw [cyclicB_eq_norm]
    refine (lpNorm_antitone_exponent_three (by norm_num) ha _).trans (?_ : _ ≤ _)
    apply le_trans _ hnormB
    apply lp_mono_coordinatewise _ (by norm_num)
    have hh : |1-t| ≤ (47/256 : ℝ) := abs_le.mpr ⟨by linarith only [hu],by linarith only [hl]⟩
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;> exact hh
  have hC : (6589458339277/5000000000000 : ℝ) ≤ (3:ℝ)^(50/199 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3:ℚ)) (y:=(6589458339277/5000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨3, 2, 1⟩ ⟨6589458339277, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hc := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by linarith only [hp]) hb)
  rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num] at hc
  have hAA' : (0:ℝ)*t+(100160044051/80000000000 : ℝ) ≤ cyclicA p t := by simpa only [zero_mul,zero_add] using hAA
  exact cyclicRatio_upper_from_affine hp ht (by norm_num) hAA' (hC.trans hc) hBB
    (by linarith only [hu])

private theorem window_ratio_20 (p t : ℝ) (ha : (199/50 : ℝ) ≤ p) (hb : p ≤ (199/50 : ℝ))
    (ht : t ∈ Set.Icc (1/2:ℝ) 2) (hl : (53/64 : ℝ) ≤ t) (hu : t ≤ (215/256 : ℝ)) :
    cyclicRatio p t ≤ (147/100 : ℝ) := by
  have hp : 1 < p := by linarith only [ha]
  have hpt : 0 ≤ t := by linarith only [ht.1]
  have hnormA : (6276676166919/5000000000000 : ℝ) ≤ lpNorm (199/50 : ℝ) ![(53/64 : ℝ),1,1] := by
    have h0 : (53/64 : ℝ)^(199/50 : ℝ) ≥ (590108238089/1250000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(53/64:ℚ)) (y:=(590108238089/1250000000000:ℚ)) (p:=(199/50:ℚ)) ⟨53, 32, -1⟩ ⟨590108238089, 312500000000, -2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (1 : ℝ)^(199/50 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have h2 : (1 : ℝ)^(199/50 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have hroot : (3090108238089/1250000000000 : ℝ)^(50/199 : ℝ) ≥ (6276676166919/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3090108238089/1250000000000:ℚ)) (y:=(6276676166919/5000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨3090108238089, 2500000000000, 1⟩ ⟨6276676166919, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (53/64 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ))]
    linarith only [h0,h1,h2]
  have hnormB : lpNorm (199/50 : ℝ) ![2,(11/64 : ℝ),(11/64 : ℝ)] ≤ (2000057571229/1000000000000 : ℝ) := by
    have h0 : (2 : ℝ)^(199/50 : ℝ) ≤ (78898616359469/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(78898616359469/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, 1⟩ ⟨78898616359469, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (11/64 : ℝ)^(199/50 : ℝ) ≤ (2259886351/2500000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(11/64:ℚ)) (y:=(2259886351/2500000000000:ℚ)) (p:=(199/50:ℚ)) ⟨11, 8, -3⟩ ⟨2259886351, 1220703125, -11⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h2 : (11/64 : ℝ)^(199/50 : ℝ) ≤ (2259886351/2500000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(11/64:ℚ)) (y:=(2259886351/2500000000000:ℚ)) (p:=(199/50:ℚ)) ⟨11, 8, -3⟩ ⟨2259886351, 1220703125, -11⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hroot : (78907655904873/5000000000000 : ℝ)^(50/199 : ℝ) ≤ (2000057571229/1000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(78907655904873/5000000000000:ℚ)) (y:=(2000057571229/1000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨78907655904873, 40000000000000, 3⟩ ⟨2000057571229, 2000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans _ hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (11/64 : ℝ))]
    linarith only [h0,h1,h2]
  have hAA : (6276676166919/5000000000000 : ℝ) ≤ cyclicA p t := by
    rw [cyclicA_eq_norm hpt]
    apply hnormA.trans
    apply (lpNorm_antitone_exponent_three hp.le hb _).trans
    apply lp_mono_coordinatewise p (by linarith only [hp])
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,abs_of_nonneg hpt] <;> exact hl
  have hBB : cyclicB p t ≤ (2000057571229/1000000000000 : ℝ) := by
    rw [cyclicB_eq_norm]
    refine (lpNorm_antitone_exponent_three (by norm_num) ha _).trans (?_ : _ ≤ _)
    apply le_trans _ hnormB
    apply lp_mono_coordinatewise _ (by norm_num)
    have hh : |1-t| ≤ (11/64 : ℝ) := abs_le.mpr ⟨by linarith only [hu],by linarith only [hl]⟩
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;> exact hh
  have hC : (6589458339277/5000000000000 : ℝ) ≤ (3:ℝ)^(50/199 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3:ℚ)) (y:=(6589458339277/5000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨3, 2, 1⟩ ⟨6589458339277, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hc := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by linarith only [hp]) hb)
  rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num] at hc
  have hAA' : (0:ℝ)*t+(6276676166919/5000000000000 : ℝ) ≤ cyclicA p t := by simpa only [zero_mul,zero_add] using hAA
  exact cyclicRatio_upper_from_affine hp ht (by norm_num) hAA' (hC.trans hc) hBB
    (by linarith only [hu])

private theorem window_ratio_21 (p t : ℝ) (ha : (199/50 : ℝ) ≤ p) (hb : p ≤ (199/50 : ℝ))
    (ht : t ∈ Set.Icc (1/2:ℝ) 2) (hl : (215/256 : ℝ) ≤ t) (hu : t ≤ (109/128 : ℝ)) :
    cyclicRatio p t ≤ (147/100 : ℝ) := by
  have hp : 1 < p := by linarith only [ha]
  have hpt : 0 ≤ t := by linarith only [ht.1]
  have hnormA : (2517571288241/2000000000000 : ℝ) ≤ lpNorm (199/50 : ℝ) ![(215/256 : ℝ),1,1] := by
    have h0 : (215/256 : ℝ)^(199/50 : ℝ) ≥ (4992407288167/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(215/256:ℚ)) (y:=(4992407288167/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨215, 128, -1⟩ ⟨4992407288167, 2500000000000, -2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (1 : ℝ)^(199/50 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have h2 : (1 : ℝ)^(199/50 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have hroot : (24992407288167/10000000000000 : ℝ)^(50/199 : ℝ) ≥ (2517571288241/2000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(24992407288167/10000000000000:ℚ)) (y:=(2517571288241/2000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨24992407288167, 20000000000000, 1⟩ ⟨2517571288241, 2000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (215/256 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ))]
    linarith only [h0,h1,h2]
  have hnormB : lpNorm (199/50 : ℝ) ![2,(41/256 : ℝ),(41/256 : ℝ)] ≤ (4000086931697/2000000000000 : ℝ) := by
    have h0 : (2 : ℝ)^(199/50 : ℝ) ≤ (78898616359469/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(78898616359469/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, 1⟩ ⟨78898616359469, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (41/256 : ℝ)^(199/50 : ℝ) ≤ (3412358819/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(41/256:ℚ)) (y:=(3412358819/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨41, 32, -3⟩ ⟨3412358819, 2441406250, -11⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h2 : (41/256 : ℝ)^(199/50 : ℝ) ≤ (3412358819/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(41/256:ℚ)) (y:=(3412358819/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨41, 32, -3⟩ ⟨3412358819, 2441406250, -11⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hroot : (78905441077107/5000000000000 : ℝ)^(50/199 : ℝ) ≤ (4000086931697/2000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(78905441077107/5000000000000:ℚ)) (y:=(4000086931697/2000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨78905441077107, 40000000000000, 3⟩ ⟨4000086931697, 4000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans _ hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (41/256 : ℝ))]
    linarith only [h0,h1,h2]
  have hAA : (2517571288241/2000000000000 : ℝ) ≤ cyclicA p t := by
    rw [cyclicA_eq_norm hpt]
    apply hnormA.trans
    apply (lpNorm_antitone_exponent_three hp.le hb _).trans
    apply lp_mono_coordinatewise p (by linarith only [hp])
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,abs_of_nonneg hpt] <;> exact hl
  have hBB : cyclicB p t ≤ (4000086931697/2000000000000 : ℝ) := by
    rw [cyclicB_eq_norm]
    refine (lpNorm_antitone_exponent_three (by norm_num) ha _).trans (?_ : _ ≤ _)
    apply le_trans _ hnormB
    apply lp_mono_coordinatewise _ (by norm_num)
    have hh : |1-t| ≤ (41/256 : ℝ) := abs_le.mpr ⟨by linarith only [hu],by linarith only [hl]⟩
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;> exact hh
  have hC : (6589458339277/5000000000000 : ℝ) ≤ (3:ℝ)^(50/199 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3:ℚ)) (y:=(6589458339277/5000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨3, 2, 1⟩ ⟨6589458339277, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hc := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by linarith only [hp]) hb)
  rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num] at hc
  have hAA' : (0:ℝ)*t+(2517571288241/2000000000000 : ℝ) ≤ cyclicA p t := by simpa only [zero_mul,zero_add] using hAA
  exact cyclicRatio_upper_from_affine hp ht (by norm_num) hAA' (hC.trans hc) hBB
    (by linarith only [hu])

private theorem window_ratio_22 (p t : ℝ) (ha : (199/50 : ℝ) ≤ p) (hb : p ≤ (199/50 : ℝ))
    (ht : t ∈ Set.Icc (1/2:ℝ) 2) (hl : (109/128 : ℝ) ≤ t) (hu : t ≤ (7/8 : ℝ)) :
    cyclicRatio p t ≤ (147/100 : ℝ) := by
  have hp : 1 < p := by linarith only [ha]
  have hpt : 0 ≤ t := by linarith only [ht.1]
  have hnormA : (12623527961653/10000000000000 : ℝ) ≤ lpNorm (199/50 : ℝ) ![(109/128 : ℝ),1,1] := by
    have h0 : (109/128 : ℝ)^(199/50 : ℝ) ≥ (2637738795563/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(109/128:ℚ)) (y:=(2637738795563/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨109, 64, -1⟩ ⟨2637738795563, 2500000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (1 : ℝ)^(199/50 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have h2 : (1 : ℝ)^(199/50 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have hroot : (12637738795563/5000000000000 : ℝ)^(50/199 : ℝ) ≥ (12623527961653/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12637738795563/5000000000000:ℚ)) (y:=(12623527961653/10000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨12637738795563, 10000000000000, 1⟩ ⟨12623527961653, 10000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (109/128 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ))]
    linarith only [h0,h1,h2]
  have hnormB : lpNorm (199/50 : ℝ) ![2,(19/128 : ℝ),(19/128 : ℝ)] ≤ (20000321226079/10000000000000 : ℝ) := by
    have h0 : (2 : ℝ)^(199/50 : ℝ) ≤ (78898616359469/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(78898616359469/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, 1⟩ ⟨78898616359469, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (19/128 : ℝ)^(199/50 : ℝ) ≤ (5043635033/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(19/128:ℚ)) (y:=(5043635033/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨19, 16, -3⟩ ⟨5043635033, 4882812500, -11⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h2 : (19/128 : ℝ)^(199/50 : ℝ) ≤ (5043635033/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(19/128:ℚ)) (y:=(5043635033/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨19, 16, -3⟩ ⟨5043635033, 4882812500, -11⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hroot : (39451829997251/2500000000000 : ℝ)^(50/199 : ℝ) ≤ (20000321226079/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(39451829997251/2500000000000:ℚ)) (y:=(20000321226079/10000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨39451829997251, 20000000000000, 3⟩ ⟨20000321226079, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans _ hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (19/128 : ℝ))]
    linarith only [h0,h1,h2]
  have hAA : (12623527961653/10000000000000 : ℝ) ≤ cyclicA p t := by
    rw [cyclicA_eq_norm hpt]
    apply hnormA.trans
    apply (lpNorm_antitone_exponent_three hp.le hb _).trans
    apply lp_mono_coordinatewise p (by linarith only [hp])
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,abs_of_nonneg hpt] <;> exact hl
  have hBB : cyclicB p t ≤ (20000321226079/10000000000000 : ℝ) := by
    rw [cyclicB_eq_norm]
    refine (lpNorm_antitone_exponent_three (by norm_num) ha _).trans (?_ : _ ≤ _)
    apply le_trans _ hnormB
    apply lp_mono_coordinatewise _ (by norm_num)
    have hh : |1-t| ≤ (19/128 : ℝ) := abs_le.mpr ⟨by linarith only [hu],by linarith only [hl]⟩
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;> exact hh
  have hC : (6589458339277/5000000000000 : ℝ) ≤ (3:ℝ)^(50/199 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3:ℚ)) (y:=(6589458339277/5000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨3, 2, 1⟩ ⟨6589458339277, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hc := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by linarith only [hp]) hb)
  rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num] at hc
  have hAA' : (0:ℝ)*t+(12623527961653/10000000000000 : ℝ) ≤ cyclicA p t := by simpa only [zero_mul,zero_add] using hAA
  exact cyclicRatio_upper_from_affine hp ht (by norm_num) hAA' (hC.trans hc) hBB
    (by linarith only [hu])

private theorem window_ratio_23 (p t : ℝ) (ha : (199/50 : ℝ) ≤ p) (hb : p ≤ (199/50 : ℝ))
    (ht : t ∈ Set.Icc (1/2:ℝ) 2) (hl : (7/8 : ℝ) ≤ t) (hu : t ≤ (115/128 : ℝ)) :
    cyclicRatio p t ≤ (147/100 : ℝ) := by
  have hp : 1 < p := by linarith only [ha]
  have hpt : 0 ≤ t := by linarith only [ht.1]
  have hnormA : (12698408456407/10000000000000 : ℝ) ≤ lpNorm (199/50 : ℝ) ![(7/8 : ℝ),1,1] := by
    have h0 : (7/8 : ℝ)^(199/50 : ℝ) ≥ (5877492059011/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7/8:ℚ)) (y:=(5877492059011/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨7, 4, -1⟩ ⟨5877492059011, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (1 : ℝ)^(199/50 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have h2 : (1 : ℝ)^(199/50 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have hroot : (25877492059011/10000000000000 : ℝ)^(50/199 : ℝ) ≥ (12698408456407/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(25877492059011/10000000000000:ℚ)) (y:=(12698408456407/10000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨25877492059011, 20000000000000, 1⟩ ⟨12698408456407, 10000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (7/8 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ))]
    linarith only [h0,h1,h2]
  have hnormB : lpNorm (199/50 : ℝ) ![2,(1/8 : ℝ),(1/8 : ℝ)] ≤ (20000162096689/10000000000000 : ℝ) := by
    have h0 : (2 : ℝ)^(199/50 : ℝ) ≤ (78898616359469/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(78898616359469/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, 1⟩ ⟨78898616359469, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (1/8 : ℝ)^(199/50 : ℝ) ≤ (318135303/1250000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(1/8:ℚ)) (y:=(318135303/1250000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, -3⟩ ⟨1272541212, 1220703125, -12⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h2 : (1/8 : ℝ)^(199/50 : ℝ) ≤ (318135303/1250000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(1/8:ℚ)) (y:=(318135303/1250000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, -3⟩ ⟨1272541212, 1220703125, -12⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hroot : (78901161441893/5000000000000 : ℝ)^(50/199 : ℝ) ≤ (20000162096689/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(78901161441893/5000000000000:ℚ)) (y:=(20000162096689/10000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨78901161441893, 40000000000000, 3⟩ ⟨20000162096689, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans _ hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1/8 : ℝ))]
    linarith only [h0,h1,h2]
  have hAA : (12698408456407/10000000000000 : ℝ) ≤ cyclicA p t := by
    rw [cyclicA_eq_norm hpt]
    apply hnormA.trans
    apply (lpNorm_antitone_exponent_three hp.le hb _).trans
    apply lp_mono_coordinatewise p (by linarith only [hp])
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,abs_of_nonneg hpt] <;> exact hl
  have hBB : cyclicB p t ≤ (20000162096689/10000000000000 : ℝ) := by
    rw [cyclicB_eq_norm]
    refine (lpNorm_antitone_exponent_three (by norm_num) ha _).trans (?_ : _ ≤ _)
    apply le_trans _ hnormB
    apply lp_mono_coordinatewise _ (by norm_num)
    have hh : |1-t| ≤ (1/8 : ℝ) := abs_le.mpr ⟨by linarith only [hu],by linarith only [hl]⟩
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;> exact hh
  have hC : (6589458339277/5000000000000 : ℝ) ≤ (3:ℝ)^(50/199 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3:ℚ)) (y:=(6589458339277/5000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨3, 2, 1⟩ ⟨6589458339277, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hc := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by linarith only [hp]) hb)
  rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num] at hc
  have hAA' : (0:ℝ)*t+(12698408456407/10000000000000 : ℝ) ≤ cyclicA p t := by simpa only [zero_mul,zero_add] using hAA
  exact cyclicRatio_upper_from_affine hp ht (by norm_num) hAA' (hC.trans hc) hBB
    (by linarith only [hu])

private theorem window_ratio_24 (p t : ℝ) (ha : (199/50 : ℝ) ≤ p) (hb : p ≤ (199/50 : ℝ))
    (ht : t ∈ Set.Icc (1/2:ℝ) 2) (hl : (115/128 : ℝ) ≤ t) (hu : t ≤ (59/64 : ℝ)) :
    cyclicRatio p t ≤ (147/100 : ℝ) := by
  have hp : 1 < p := by linarith only [ha]
  have hpt : 0 ≤ t := by linarith only [ht.1]
  have hnormA : (12778053450247/10000000000000 : ℝ) ≤ lpNorm (199/50 : ℝ) ![(115/128 : ℝ),1,1] := by
    have h0 : (115/128 : ℝ)^(199/50 : ℝ) ≥ (6529527050477/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(115/128:ℚ)) (y:=(6529527050477/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨115, 64, -1⟩ ⟨6529527050477, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (1 : ℝ)^(199/50 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have h2 : (1 : ℝ)^(199/50 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have hroot : (26529527050477/10000000000000 : ℝ)^(50/199 : ℝ) ≥ (12778053450247/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(26529527050477/10000000000000:ℚ)) (y:=(12778053450247/10000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨26529527050477, 20000000000000, 1⟩ ⟨12778053450247, 10000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (115/128 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ))]
    linarith only [h0,h1,h2]
  have hnormB : lpNorm (199/50 : ℝ) ![2,(13/128 : ℝ),(13/128 : ℝ)] ≤ (20000070937211/10000000000000 : ℝ) := by
    have h0 : (2 : ℝ)^(199/50 : ℝ) ≤ (78898616359469/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(78898616359469/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, 1⟩ ⟨78898616359469, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (13/128 : ℝ)^(199/50 : ℝ) ≤ (222755717/2000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(13/128:ℚ)) (y:=(222755717/2000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨13, 8, -4⟩ ⟨445511434, 244140625, -14⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h2 : (13/128 : ℝ)^(199/50 : ℝ) ≤ (222755717/2000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(13/128:ℚ)) (y:=(222755717/2000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨13, 8, -4⟩ ⟨445511434, 244140625, -14⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hroot : (39449865069027/2500000000000 : ℝ)^(50/199 : ℝ) ≤ (20000070937211/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(39449865069027/2500000000000:ℚ)) (y:=(20000070937211/10000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨39449865069027, 20000000000000, 3⟩ ⟨20000070937211, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans _ hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (13/128 : ℝ))]
    linarith only [h0,h1,h2]
  have hAA : (12778053450247/10000000000000 : ℝ) ≤ cyclicA p t := by
    rw [cyclicA_eq_norm hpt]
    apply hnormA.trans
    apply (lpNorm_antitone_exponent_three hp.le hb _).trans
    apply lp_mono_coordinatewise p (by linarith only [hp])
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,abs_of_nonneg hpt] <;> exact hl
  have hBB : cyclicB p t ≤ (20000070937211/10000000000000 : ℝ) := by
    rw [cyclicB_eq_norm]
    refine (lpNorm_antitone_exponent_three (by norm_num) ha _).trans (?_ : _ ≤ _)
    apply le_trans _ hnormB
    apply lp_mono_coordinatewise _ (by norm_num)
    have hh : |1-t| ≤ (13/128 : ℝ) := abs_le.mpr ⟨by linarith only [hu],by linarith only [hl]⟩
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;> exact hh
  have hC : (6589458339277/5000000000000 : ℝ) ≤ (3:ℝ)^(50/199 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3:ℚ)) (y:=(6589458339277/5000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨3, 2, 1⟩ ⟨6589458339277, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hc := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by linarith only [hp]) hb)
  rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num] at hc
  have hAA' : (0:ℝ)*t+(12778053450247/10000000000000 : ℝ) ≤ cyclicA p t := by simpa only [zero_mul,zero_add] using hAA
  exact cyclicRatio_upper_from_affine hp ht (by norm_num) hAA' (hC.trans hc) hBB
    (by linarith only [hu])

private theorem window_ratio_25 (p t : ℝ) (ha : (199/50 : ℝ) ≤ p) (hb : p ≤ (199/50 : ℝ))
    (ht : t ∈ Set.Icc (1/2:ℝ) 2) (hl : (59/64 : ℝ) ≤ t) (hu : t ≤ (31/32 : ℝ)) :
    cyclicRatio p t ≤ (147/100 : ℝ) := by
  have hp : 1 < p := by linarith only [ha]
  have hpt : 0 ≤ t := by linarith only [ht.1]
  have hnormA : (6431252583727/5000000000000 : ℝ) ≤ lpNorm (199/50 : ℝ) ![(59/64 : ℝ),1,1] := by
    have h0 : (59/64 : ℝ)^(199/50 : ℝ) ≥ (1808567484419/2500000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(59/64:ℚ)) (y:=(1808567484419/2500000000000:ℚ)) (p:=(199/50:ℚ)) ⟨59, 32, -1⟩ ⟨1808567484419, 1250000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (1 : ℝ)^(199/50 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have h2 : (1 : ℝ)^(199/50 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have hroot : (6808567484419/2500000000000 : ℝ)^(50/199 : ℝ) ≥ (6431252583727/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6808567484419/2500000000000:ℚ)) (y:=(6431252583727/5000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨6808567484419, 5000000000000, 1⟩ ⟨6431252583727, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (59/64 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ))]
    linarith only [h0,h1,h2]
  have hnormB : lpNorm (199/50 : ℝ) ![2,(5/64 : ℝ),(5/64 : ℝ)] ≤ (4000004993569/2000000000000 : ℝ) := by
    have h0 : (2 : ℝ)^(199/50 : ℝ) ≤ (78898616359469/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(78898616359469/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, 1⟩ ⟨78898616359469, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (5/64 : ℝ)^(199/50 : ℝ) ≤ (392016477/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(5/64:ℚ)) (y:=(392016477/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨5, 4, -4⟩ ⟨1568065908, 1220703125, -15⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h2 : (5/64 : ℝ)^(199/50 : ℝ) ≤ (392016477/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(5/64:ℚ)) (y:=(392016477/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨5, 4, -4⟩ ⟨1568065908, 1220703125, -15⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hroot : (39449504187973/2500000000000 : ℝ)^(50/199 : ℝ) ≤ (4000004993569/2000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(39449504187973/2500000000000:ℚ)) (y:=(4000004993569/2000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨39449504187973, 20000000000000, 3⟩ ⟨4000004993569, 4000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans _ hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (5/64 : ℝ))]
    linarith only [h0,h1,h2]
  have hAA : (6431252583727/5000000000000 : ℝ) ≤ cyclicA p t := by
    rw [cyclicA_eq_norm hpt]
    apply hnormA.trans
    apply (lpNorm_antitone_exponent_three hp.le hb _).trans
    apply lp_mono_coordinatewise p (by linarith only [hp])
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,abs_of_nonneg hpt] <;> exact hl
  have hBB : cyclicB p t ≤ (4000004993569/2000000000000 : ℝ) := by
    rw [cyclicB_eq_norm]
    refine (lpNorm_antitone_exponent_three (by norm_num) ha _).trans (?_ : _ ≤ _)
    apply le_trans _ hnormB
    apply lp_mono_coordinatewise _ (by norm_num)
    have hh : |1-t| ≤ (5/64 : ℝ) := abs_le.mpr ⟨by linarith only [hu],by linarith only [hl]⟩
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;> exact hh
  have hC : (6589458339277/5000000000000 : ℝ) ≤ (3:ℝ)^(50/199 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3:ℚ)) (y:=(6589458339277/5000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨3, 2, 1⟩ ⟨6589458339277, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hc := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by linarith only [hp]) hb)
  rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num] at hc
  have hAA' : (0:ℝ)*t+(6431252583727/5000000000000 : ℝ) ≤ cyclicA p t := by simpa only [zero_mul,zero_add] using hAA
  exact cyclicRatio_upper_from_affine hp ht (by norm_num) hAA' (hC.trans hc) hBB
    (by linarith only [hu])

private theorem window_ratio_26 (p t : ℝ) (ha : (199/50 : ℝ) ≤ p) (hb : p ≤ (199/50 : ℝ))
    (ht : t ∈ Set.Icc (1/2:ℝ) 2) (hl : (31/32 : ℝ) ≤ t) (hu : t ≤ (17/16 : ℝ)) :
    cyclicRatio p t ≤ (147/100 : ℝ) := by
  have hp : 1 < p := by linarith only [ha]
  have hpt : 0 ≤ t := by linarith only [ht.1]
  have hnormA : (13045910791619/10000000000000 : ℝ) ≤ lpNorm (199/50 : ℝ) ![(31/32 : ℝ),1,1] := by
    have h0 : (31/32 : ℝ)^(199/50 : ℝ) ≥ (4406488409089/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(31/32:ℚ)) (y:=(4406488409089/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨31, 16, -1⟩ ⟨4406488409089, 2500000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (1 : ℝ)^(199/50 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have h2 : (1 : ℝ)^(199/50 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have hroot : (14406488409089/5000000000000 : ℝ)^(50/199 : ℝ) ≥ (13045910791619/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14406488409089/5000000000000:ℚ)) (y:=(13045910791619/10000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨14406488409089, 10000000000000, 1⟩ ⟨13045910791619, 10000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (31/32 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ))]
    linarith only [h0,h1,h2]
  have hnormB : lpNorm (199/50 : ℝ) ![2,(1/16 : ℝ),(1/16 : ℝ)] ≤ (2500001284073/1250000000000 : ℝ) := by
    have h0 : (2 : ℝ)^(199/50 : ℝ) ≤ (78898616359469/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(78898616359469/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, 1⟩ ⟨78898616359469, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (1/16 : ℝ)^(199/50 : ℝ) ≤ (80644077/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(1/16:ℚ)) (y:=(80644077/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, -4⟩ ⟨1290305232, 1220703125, -16⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h2 : (1/16 : ℝ)^(199/50 : ℝ) ≤ (80644077/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(1/16:ℚ)) (y:=(80644077/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, -4⟩ ⟨1290305232, 1220703125, -16⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hroot : (78898777647623/5000000000000 : ℝ)^(50/199 : ℝ) ≤ (2500001284073/1250000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(78898777647623/5000000000000:ℚ)) (y:=(2500001284073/1250000000000:ℚ)) (p:=(50/199:ℚ)) ⟨78898777647623, 40000000000000, 3⟩ ⟨2500001284073, 2500000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans _ hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1/16 : ℝ))]
    linarith only [h0,h1,h2]
  have hAA : (13045910791619/10000000000000 : ℝ) ≤ cyclicA p t := by
    rw [cyclicA_eq_norm hpt]
    apply hnormA.trans
    apply (lpNorm_antitone_exponent_three hp.le hb _).trans
    apply lp_mono_coordinatewise p (by linarith only [hp])
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,abs_of_nonneg hpt] <;> exact hl
  have hBB : cyclicB p t ≤ (2500001284073/1250000000000 : ℝ) := by
    rw [cyclicB_eq_norm]
    refine (lpNorm_antitone_exponent_three (by norm_num) ha _).trans (?_ : _ ≤ _)
    apply le_trans _ hnormB
    apply lp_mono_coordinatewise _ (by norm_num)
    have hh : |1-t| ≤ (1/16 : ℝ) := abs_le.mpr ⟨by linarith only [hu],by linarith only [hl]⟩
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;> exact hh
  have hC : (6589458339277/5000000000000 : ℝ) ≤ (3:ℝ)^(50/199 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3:ℚ)) (y:=(6589458339277/5000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨3, 2, 1⟩ ⟨6589458339277, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hc := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by linarith only [hp]) hb)
  rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num] at hc
  have hAA' : (0:ℝ)*t+(13045910791619/10000000000000 : ℝ) ≤ cyclicA p t := by simpa only [zero_mul,zero_add] using hAA
  exact cyclicRatio_upper_from_affine hp ht (by norm_num) hAA' (hC.trans hc) hBB
    (by linarith only [hu])

private theorem window_ratio_27 (p t : ℝ) (ha : (199/50 : ℝ) ≤ p) (hb : p ≤ (199/50 : ℝ))
    (ht : t ∈ Set.Icc (1/2:ℝ) 2) (hl : (17/16 : ℝ) ≤ t) (hu : t ≤ (5/4 : ℝ)) :
    cyclicRatio p t ≤ (147/100 : ℝ) := by
  have hp : 1 < p := by linarith only [ha]
  have hpt : 0 ≤ t := by linarith only [ht.1]
  have hnormA : (1683796483071/1250000000000 : ℝ) ≤ lpNorm (199/50 : ℝ) ![(17/16 : ℝ),1,1] := by
    have h0 : (17/16 : ℝ)^(199/50 : ℝ) ≥ (1591106277239/1250000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(17/16:ℚ)) (y:=(1591106277239/1250000000000:ℚ)) (p:=(199/50:ℚ)) ⟨17, 16, 0⟩ ⟨1591106277239, 1250000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (1 : ℝ)^(199/50 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have h2 : (1 : ℝ)^(199/50 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have hroot : (4091106277239/1250000000000 : ℝ)^(50/199 : ℝ) ≥ (1683796483071/1250000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(4091106277239/1250000000000:ℚ)) (y:=(1683796483071/1250000000000:ℚ)) (p:=(50/199:ℚ)) ⟨4091106277239, 2500000000000, 1⟩ ⟨1683796483071, 1250000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (17/16 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ))]
    linarith only [h0,h1,h2]
  have hnormB : lpNorm (199/50 : ℝ) ![2,(1/4 : ℝ),(1/4 : ℝ)] ≤ (1250159836531/625000000000 : ℝ) := by
    have h0 : (2 : ℝ)^(199/50 : ℝ) ≤ (78898616359469/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(78898616359469/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, 1⟩ ⟨78898616359469, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (1/4 : ℝ)^(199/50 : ℝ) ≤ (20080348177/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(1/4:ℚ)) (y:=(20080348177/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, -2⟩ ⟨20080348177, 19531250000, -8⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h2 : (1/4 : ℝ)^(199/50 : ℝ) ≤ (20080348177/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(1/4:ℚ)) (y:=(20080348177/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, -2⟩ ⟨20080348177, 19531250000, -8⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hroot : (78938777055823/5000000000000 : ℝ)^(50/199 : ℝ) ≤ (1250159836531/625000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(78938777055823/5000000000000:ℚ)) (y:=(1250159836531/625000000000:ℚ)) (p:=(50/199:ℚ)) ⟨78938777055823, 40000000000000, 3⟩ ⟨1250159836531, 1250000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans _ hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1/4 : ℝ))]
    linarith only [h0,h1,h2]
  have hAA : (1683796483071/1250000000000 : ℝ) ≤ cyclicA p t := by
    rw [cyclicA_eq_norm hpt]
    apply hnormA.trans
    apply (lpNorm_antitone_exponent_three hp.le hb _).trans
    apply lp_mono_coordinatewise p (by linarith only [hp])
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,abs_of_nonneg hpt] <;> exact hl
  have hBB : cyclicB p t ≤ (1250159836531/625000000000 : ℝ) := by
    rw [cyclicB_eq_norm]
    refine (lpNorm_antitone_exponent_three (by norm_num) ha _).trans (?_ : _ ≤ _)
    apply le_trans _ hnormB
    apply lp_mono_coordinatewise _ (by norm_num)
    have hh : |1-t| ≤ (1/4 : ℝ) := abs_le.mpr ⟨by linarith only [hu],by linarith only [hl]⟩
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;> exact hh
  have hC : (6589458339277/5000000000000 : ℝ) ≤ (3:ℝ)^(50/199 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3:ℚ)) (y:=(6589458339277/5000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨3, 2, 1⟩ ⟨6589458339277, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hc := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by linarith only [hp]) hb)
  rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num] at hc
  have hAA' : (0:ℝ)*t+(1683796483071/1250000000000 : ℝ) ≤ cyclicA p t := by simpa only [zero_mul,zero_add] using hAA
  exact cyclicRatio_upper_from_affine hp ht (by norm_num) hAA' (hC.trans hc) hBB
    (by linarith only [hu])

private theorem window_ratio_28 (p t : ℝ) (ha : (199/50 : ℝ) ≤ p) (hb : p ≤ (199/50 : ℝ))
    (ht : t ∈ Set.Icc (1/2:ℝ) 2) (hl : (5/4 : ℝ) ≤ t) (hu : t ≤ (13/8 : ℝ)) :
    cyclicRatio p t ≤ (147/100 : ℝ) := by
  have hp : 1 < p := by linarith only [ha]
  have hpt : 0 ≤ t := by linarith only [ht.1]
  have hnormA : (14535372634621/10000000000000 : ℝ) ≤ lpNorm (199/50 : ℝ) ![(5/4 : ℝ),1,1] := by
    have h0 : (5/4 : ℝ)^(199/50 : ℝ) ≥ (6076337114163/2500000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(5/4:ℚ)) (y:=(6076337114163/2500000000000:ℚ)) (p:=(199/50:ℚ)) ⟨5, 4, 0⟩ ⟨6076337114163, 5000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (1 : ℝ)^(199/50 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have h2 : (1 : ℝ)^(199/50 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have hroot : (11076337114163/2500000000000 : ℝ)^(50/199 : ℝ) ≥ (14535372634621/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(11076337114163/2500000000000:ℚ)) (y:=(14535372634621/10000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨11076337114163, 10000000000000, 2⟩ ⟨14535372634621, 10000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (5/4 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ))]
    linarith only [h0,h1,h2]
  have hnormB : lpNorm (199/50 : ℝ) ![2,(5/8 : ℝ),(5/8 : ℝ)] ≤ (502434838513/250000000000 : ℝ) := by
    have h0 : (2 : ℝ)^(199/50 : ℝ) ≤ (78898616359469/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(78898616359469/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, 1⟩ ⟨78898616359469, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (5/8 : ℝ)^(199/50 : ℝ) ≤ (1540289904827/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(5/8:ℚ)) (y:=(1540289904827/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨5, 4, -1⟩ ⟨1540289904827, 1250000000000, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h2 : (5/8 : ℝ)^(199/50 : ℝ) ≤ (1540289904827/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(5/8:ℚ)) (y:=(1540289904827/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨5, 4, -1⟩ ⟨1540289904827, 1250000000000, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hroot : (10054863283037/625000000000 : ℝ)^(50/199 : ℝ) ≤ (502434838513/250000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(10054863283037/625000000000:ℚ)) (y:=(502434838513/250000000000:ℚ)) (p:=(50/199:ℚ)) ⟨10054863283037, 10000000000000, 4⟩ ⟨502434838513, 500000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans _ hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (5/8 : ℝ))]
    linarith only [h0,h1,h2]
  have hAA : (14535372634621/10000000000000 : ℝ) ≤ cyclicA p t := by
    rw [cyclicA_eq_norm hpt]
    apply hnormA.trans
    apply (lpNorm_antitone_exponent_three hp.le hb _).trans
    apply lp_mono_coordinatewise p (by linarith only [hp])
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,abs_of_nonneg hpt] <;> exact hl
  have hBB : cyclicB p t ≤ (502434838513/250000000000 : ℝ) := by
    rw [cyclicB_eq_norm]
    refine (lpNorm_antitone_exponent_three (by norm_num) ha _).trans (?_ : _ ≤ _)
    apply le_trans _ hnormB
    apply lp_mono_coordinatewise _ (by norm_num)
    have hh : |1-t| ≤ (5/8 : ℝ) := abs_le.mpr ⟨by linarith only [hu],by linarith only [hl]⟩
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;> exact hh
  have hC : (6589458339277/5000000000000 : ℝ) ≤ (3:ℝ)^(50/199 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3:ℚ)) (y:=(6589458339277/5000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨3, 2, 1⟩ ⟨6589458339277, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hc := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by linarith only [hp]) hb)
  rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num] at hc
  have hAA' : (0:ℝ)*t+(14535372634621/10000000000000 : ℝ) ≤ cyclicA p t := by simpa only [zero_mul,zero_add] using hAA
  exact cyclicRatio_upper_from_affine hp ht (by norm_num) hAA' (hC.trans hc) hBB
    (by linarith only [hu])

private theorem window_ratio_29 (p t : ℝ) (ha : (199/50 : ℝ) ≤ p) (hb : p ≤ (199/50 : ℝ))
    (ht : t ∈ Set.Icc (1/2:ℝ) 2) (hl : (13/8 : ℝ) ≤ t) (hu : t ≤ (2 : ℝ)) :
    cyclicRatio p t ≤ (147/100 : ℝ) := by
  have hp : 1 < p := by linarith only [ha]
  have hpt : 0 ≤ t := by linarith only [ht.1]
  have hnormA : (17322391963589/10000000000000 : ℝ) ≤ lpNorm (199/50 : ℝ) ![(13/8 : ℝ),1,1] := by
    have h0 : (13/8 : ℝ)^(199/50 : ℝ) ≥ (6905520103841/1000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13/8:ℚ)) (y:=(6905520103841/1000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨13, 8, 0⟩ ⟨6905520103841, 4000000000000, 2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (1 : ℝ)^(199/50 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have h2 : (1 : ℝ)^(199/50 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have hroot : (8905520103841/1000000000000 : ℝ)^(50/199 : ℝ) ≥ (17322391963589/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(8905520103841/1000000000000:ℚ)) (y:=(17322391963589/10000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨8905520103841, 8000000000000, 3⟩ ⟨17322391963589, 10000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (13/8 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ))]
    linarith only [h0,h1,h2]
  have hnormB : lpNorm (199/50 : ℝ) ![2,(1 : ℝ),(1 : ℝ)] ≤ (20608743161601/10000000000000 : ℝ) := by
    have h0 : (2 : ℝ)^(199/50 : ℝ) ≤ (78898616359469/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(78898616359469/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, 1⟩ ⟨78898616359469, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (1 : ℝ)^(199/50 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have h2 : (1 : ℝ)^(199/50 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have hroot : (8889861635947/500000000000 : ℝ)^(50/199 : ℝ) ≤ (20608743161601/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(8889861635947/500000000000:ℚ)) (y:=(20608743161601/10000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨8889861635947, 8000000000000, 4⟩ ⟨20608743161601, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans _ hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ))]
    linarith only [h0,h1,h2]
  have hAA : (17322391963589/10000000000000 : ℝ) ≤ cyclicA p t := by
    rw [cyclicA_eq_norm hpt]
    apply hnormA.trans
    apply (lpNorm_antitone_exponent_three hp.le hb _).trans
    apply lp_mono_coordinatewise p (by linarith only [hp])
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,abs_of_nonneg hpt] <;> exact hl
  have hBB : cyclicB p t ≤ (20608743161601/10000000000000 : ℝ) := by
    rw [cyclicB_eq_norm]
    refine (lpNorm_antitone_exponent_three (by norm_num) ha _).trans (?_ : _ ≤ _)
    apply le_trans _ hnormB
    apply lp_mono_coordinatewise _ (by norm_num)
    have hh : |1-t| ≤ (1 : ℝ) := abs_le.mpr ⟨by linarith only [hu],by linarith only [hl]⟩
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;> exact hh
  have hC : (6589458339277/5000000000000 : ℝ) ≤ (3:ℝ)^(50/199 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3:ℚ)) (y:=(6589458339277/5000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨3, 2, 1⟩ ⟨6589458339277, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hc := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by linarith only [hp]) hb)
  rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num] at hc
  have hAA' : (0:ℝ)*t+(17322391963589/10000000000000 : ℝ) ≤ cyclicA p t := by simpa only [zero_mul,zero_add] using hAA
  exact cyclicRatio_upper_from_affine hp ht (by norm_num) hAA' (hC.trans hc) hBB
    (by linarith only [hu])

private theorem window_cyclic_upper (p : ℝ) (ha : (199/50 : ℝ) ≤ p) (hb : p ≤ (199/50 : ℝ)) :
    cyclicConstant p ≤ (147/100 : ℝ) := by
  apply cyclicConstant_upper_of_ratios (by linarith only [ha])
  intro t ht
  by_cases h0 : t ≤ (35/64 : ℝ)
  · exact window_ratio_0 p t ha hb ht
      (by linarith only [ht.1]) h0
  by_cases h1 : t ≤ (19/32 : ℝ)
  · exact window_ratio_1 p t ha hb ht
      (by linarith only [h0]) h1
  by_cases h2 : t ≤ (79/128 : ℝ)
  · exact window_ratio_2 p t ha hb ht
      (by linarith only [h1]) h2
  by_cases h3 : t ≤ (41/64 : ℝ)
  · exact window_ratio_3 p t ha hb ht
      (by linarith only [h2]) h3
  by_cases h4 : t ≤ (85/128 : ℝ)
  · exact window_ratio_4 p t ha hb ht
      (by linarith only [h3]) h4
  by_cases h5 : t ≤ (173/256 : ℝ)
  · exact window_ratio_5 p t ha hb ht
      (by linarith only [h4]) h5
  by_cases h6 : t ≤ (11/16 : ℝ)
  · exact window_ratio_6 p t ha hb ht
      (by linarith only [h5]) h6
  by_cases h7 : t ≤ (179/256 : ℝ)
  · exact window_ratio_7 p t ha hb ht
      (by linarith only [h6]) h7
  by_cases h8 : t ≤ (91/128 : ℝ)
  · exact window_ratio_8 p t ha hb ht
      (by linarith only [h7]) h8
  by_cases h9 : t ≤ (185/256 : ℝ)
  · exact window_ratio_9 p t ha hb ht
      (by linarith only [h8]) h9
  by_cases h10 : t ≤ (47/64 : ℝ)
  · exact window_ratio_10 p t ha hb ht
      (by linarith only [h9]) h10
  by_cases h11 : t ≤ (191/256 : ℝ)
  · exact window_ratio_11 p t ha hb ht
      (by linarith only [h10]) h11
  by_cases h12 : t ≤ (385/512 : ℝ)
  · exact window_ratio_12 p t ha hb ht
      (by linarith only [h11]) h12
  by_cases h13 : t ≤ (97/128 : ℝ)
  · exact window_ratio_13 p t ha hb ht
      (by linarith only [h12]) h13
  by_cases h14 : t ≤ (197/256 : ℝ)
  · exact window_ratio_14 p t ha hb ht
      (by linarith only [h13]) h14
  by_cases h15 : t ≤ (25/32 : ℝ)
  · exact window_ratio_15 p t ha hb ht
      (by linarith only [h14]) h15
  by_cases h16 : t ≤ (203/256 : ℝ)
  · exact window_ratio_16 p t ha hb ht
      (by linarith only [h15]) h16
  by_cases h17 : t ≤ (103/128 : ℝ)
  · exact window_ratio_17 p t ha hb ht
      (by linarith only [h16]) h17
  by_cases h18 : t ≤ (209/256 : ℝ)
  · exact window_ratio_18 p t ha hb ht
      (by linarith only [h17]) h18
  by_cases h19 : t ≤ (53/64 : ℝ)
  · exact window_ratio_19 p t ha hb ht
      (by linarith only [h18]) h19
  by_cases h20 : t ≤ (215/256 : ℝ)
  · exact window_ratio_20 p t ha hb ht
      (by linarith only [h19]) h20
  by_cases h21 : t ≤ (109/128 : ℝ)
  · exact window_ratio_21 p t ha hb ht
      (by linarith only [h20]) h21
  by_cases h22 : t ≤ (7/8 : ℝ)
  · exact window_ratio_22 p t ha hb ht
      (by linarith only [h21]) h22
  by_cases h23 : t ≤ (115/128 : ℝ)
  · exact window_ratio_23 p t ha hb ht
      (by linarith only [h22]) h23
  by_cases h24 : t ≤ (59/64 : ℝ)
  · exact window_ratio_24 p t ha hb ht
      (by linarith only [h23]) h24
  by_cases h25 : t ≤ (31/32 : ℝ)
  · exact window_ratio_25 p t ha hb ht
      (by linarith only [h24]) h25
  by_cases h26 : t ≤ (17/16 : ℝ)
  · exact window_ratio_26 p t ha hb ht
      (by linarith only [h25]) h26
  by_cases h27 : t ≤ (5/4 : ℝ)
  · exact window_ratio_27 p t ha hb ht
      (by linarith only [h26]) h27
  by_cases h28 : t ≤ (13/8 : ℝ)
  · exact window_ratio_28 p t ha hb ht
      (by linarith only [h27]) h28
  exact window_ratio_29 p t ha hb ht (by linarith only [h28]) ht.2

end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4

private theorem taylor_k_at_left (p : ℝ) (ha : (15/4 : ℝ)≤p) (hb : p≤(15/4 : ℝ)) :
    (17111/12500 : ℝ)<cyclicConstant p ∧ scalarEnvelope p (651833/1000000 : ℝ)<(17111/12500 : ℝ) ∧
      (746049/1000000 : ℝ)*(3:ℝ)^(1/p)≤1 := by
  have ht : (61/80 : ℝ)∈Set.Icc (1/2:ℝ) 2 := by norm_num
  have hp : 0<p := (by norm_num : (0:ℝ)<(15/4 : ℝ)).trans_le ha
  have htp : (61/80 : ℝ)^(15/4 : ℝ)≤(1808712060227/5000000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(61/80:ℚ)) (y:=(1808712060227/5000000000000:ℚ)) (p:=(15/4:ℚ)) ⟨61, 40, -1⟩ ⟨1808712060227, 1250000000000, -2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hAu : cyclicA (15/4 : ℝ) (61/80 : ℝ)≤(12575598820971/10000000000000 : ℝ) := by
    unfold cyclicA
    rw [show (1:ℝ)/(15/4 : ℝ)=(4/15 : ℝ) by norm_num]
    have hR : (11808712060227/5000000000000 : ℝ)^(4/15 : ℝ)≤(12575598820971/10000000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(11808712060227/5000000000000:ℚ)) (y:=(12575598820971/10000000000000:ℚ)) (p:=(4/15:ℚ)) ⟨11808712060227, 10000000000000, 1⟩ ⟨12575598820971, 10000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    refine le_trans (Real.rpow_le_rpow (by positivity) ?_ (by norm_num)) hR
    linarith only [htp]
  have hSp : (22788123093/5000000000000 : ℝ)≤(19/80 : ℝ)^(15/4 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(19/80:ℚ)) (y:=(22788123093/5000000000000:ℚ)) (p:=(15/4:ℚ)) ⟨19, 10, -3⟩ ⟨22788123093, 19531250000, -8⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hTwo : (67271713220297/5000000000000 : ℝ)≤(2:ℝ)^(15/4 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2:ℚ)) (y:=(67271713220297/5000000000000:ℚ)) (p:=(15/4:ℚ)) ⟨1, 1, 1⟩ ⟨67271713220297, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hBl : (1250225775573/625000000000 : ℝ)≤cyclicB (15/4 : ℝ) (61/80 : ℝ) := by
    unfold cyclicB
    rw [show (1:ℝ)/(15/4 : ℝ)=(4/15 : ℝ) by norm_num, show |(1:ℝ)-(61/80 : ℝ)|=(19/80 : ℝ) by norm_num]
    have hR : (1250225775573/625000000000 : ℝ)≤(67317289466483/5000000000000 : ℝ)^(4/15 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(67317289466483/5000000000000:ℚ)) (y:=(1250225775573/625000000000:ℚ)) (p:=(4/15:ℚ)) ⟨67317289466483, 40000000000000, 3⟩ ⟨1250225775573, 1250000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    refine hR.trans (Real.rpow_le_rpow (by norm_num) ?_ (by norm_num))
    linarith only [hSp,hTwo]
  have hc : (3:ℝ)^(1/(15/4 : ℝ))≤(13403935662257/10000000000000 : ℝ) := by
    rw [show (1:ℝ)/(15/4 : ℝ)=(4/15 : ℝ) by norm_num]
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(13403935662257/10000000000000:ℚ)) (p:=(4/15:ℚ)) ⟨3, 2, 1⟩ ⟨13403935662257, 10000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hKa := cyclicConstant_lower_from_bounds (by norm_num : (1:ℝ)<(15/4 : ℝ)) ht
    (by norm_num : (1/2:ℝ)≤(17111/12500 : ℝ)) hAu hc hBl (by norm_num)
  have hK := hKa.trans_le (HlawkaSchatten.MiddlePrimal.cyclicConstant_monotone_exponent (by norm_num) ha)
  have hqp : (651833/1000000 : ℝ)^(15/4 : ℝ)≤(502286258253/2500000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(651833/1000000:ℚ)) (y:=(502286258253/2500000000000:ℚ)) (p:=(15/4:ℚ)) ⟨651833, 500000, -1⟩ ⟨502286258253, 312500000000, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hRoot : scalarEnvelopeRoot (15/4 : ℝ) (651833/1000000 : ℝ)≤(1745655552307/2000000000000 : ℝ) := by
    unfold scalarEnvelopeRoot
    rw [show (1:ℝ)/(15/4 : ℝ)=(4/15 : ℝ) by norm_num]
    have hR : (3002286258253/5000000000000 : ℝ)^(4/15 : ℝ)≤(1745655552307/2000000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3002286258253/5000000000000:ℚ)) (y:=(1745655552307/2000000000000:ℚ)) (p:=(4/15:ℚ)) ⟨3002286258253, 2500000000000, -1⟩ ⟨1745655552307, 1000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    refine le_trans (Real.rpow_le_rpow (by positivity) ?_ (by norm_num)) hR
    linarith only [hqp]
  have hER := (windowEnvelopeRoot_mono hp hb (by norm_num : (0:ℝ)≤(651833/1000000 : ℝ))).trans hRoot
  have hden : 0<2*(1-scalarEnvelopeRoot p (651833/1000000 : ℝ)) := by linarith only [hER]
  have hC := (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3)
    (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<(15/4 : ℝ)) ha)).trans hc
  refine ⟨hK,?_,?_⟩
  · unfold scalarEnvelope
    exact (div_lt_iff₀ hden).2 (by linarith only [hER])
  · exact (mul_le_mul_of_nonneg_left hC (by norm_num : (0:ℝ)≤(746049/1000000 : ℝ))).trans (by norm_num)

theorem taylor_k_bounds_375398 (p : ℝ) (ha : (15/4 : ℝ)≤p) (hb : p≤(199/50 : ℝ)) :
    (17111/12500 : ℝ)≤cyclicConstant p ∧ cyclicConstant p≤(147/100 : ℝ) := by
  have hLo := (taylor_k_at_left (15/4 : ℝ) le_rfl le_rfl).1
  have hUp := window_cyclic_upper (199/50 : ℝ) le_rfl le_rfl
  refine ⟨?_,?_⟩
  · exact ((by norm_num : (17111/12500 : ℝ)≤(17111/12500 : ℝ)).trans hLo.le).trans
      (HlawkaSchatten.MiddlePrimal.cyclicConstant_monotone_exponent (by norm_num) ha)
  · exact (HlawkaSchatten.MiddlePrimal.cyclicConstant_monotone_exponent
      (by linarith only [ha]) hb).trans hUp


end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction

theorem solution (p : ℝ) (ha : (15/4:ℝ)≤p) (hb : p≤199/50) :
    (17111/12500:ℝ)≤cyclicConstant p ∧ cyclicConstant p≤147/100 :=
  HlawkaSchatten.DiagonalCutoff4.taylor_k_bounds_375398 p ha hb

#print axioms solution
