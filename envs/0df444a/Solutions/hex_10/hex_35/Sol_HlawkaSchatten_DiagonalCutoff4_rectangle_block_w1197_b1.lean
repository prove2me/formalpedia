-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1197_b1
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T16:02:00.427398+00:00
-- url     : https://prove2.me/submissions/7e0a7806-d8dc-4dd5-bc1d-b74c43f3ff62

import Theorems.hex_2f.hex_cb.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_majorant
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_db.hex_77.Def_HlawkaSchatten_DiagonalConstruction_Normalization
import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
import Theorems.hex_bc.hex_c2.Thm_HlawkaSchatten_DiagonalCutoff6_signed_majorant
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
theorem frame_box_of_interval_base {p k A d ell u v w rho lo : ℝ}
    (base : ∀ X : Fin 3 → Fin 3 → ℝ, Frame p k A d X →
      (∀ i h, i ≠ h → 0 ≤ pair X i h) →
      (∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i) →
      (∀ i h, i ≠ h → lo*pair X i i ≤ pair X i h) →
      -u ≤ X 0 0 ∧ X 0 0 ≤ -ell ∧ v ≤ X 0 1 ∧ X 0 1 ≤ w)
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p k A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i)
    (hlower : ∀ i h, i ≠ h → lo*pair X i i ≤ pair X i h) :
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
    · intro i j hij
      rw [pair_relabel]
      exact hlower (e i) (e j) (e.injective.ne hij)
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

theorem frame_interval_of_base {p k A d rho lo R L : ℝ}
    (base : ∀ X : Fin 3 → Fin 3 → ℝ, Frame p k A d X →
      (∀ i h, i ≠ h → 0 ≤ pair X i h) →
      (∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i) →
      (∀ i h, i ≠ h → lo*pair X i i ≤ pair X i h) →
      L*pair X 0 0 ≤ pair X 0 1 ∧ pair X 0 1 ≤ R*pair X 0 0)
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p k A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i)
    (hlower : ∀ i h, i ≠ h → lo*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → L*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ R*pair X i i := by
  have permuted (e : Equiv.Perm (Fin 3)) :
      L*pair X (e 0) (e 0) ≤ pair X (e 0) (e 1) ∧
        pair X (e 0) (e 1) ≤ R*pair X (e 0) (e 0) := by
    have hh := base (relabel e X) (frame_relabel hX e)
      (fun i j hij => by rw [pair_relabel];exact hsign (e i) (e j) (e.injective.ne hij))
      (fun i j hij => by rw [pair_relabel];exact hratio (e i) (e j) (e.injective.ne hij))
      (fun i j hij => by rw [pair_relabel];exact hlower (e i) (e j) (e.injective.ne hij))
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


theorem rectangle_pair_majorant {p a lo hi c alpha : ℝ}
    (hp : 1 ≤ p) (ha : 0 < a) (hap : a ≤ p)
    (hlo : 0 ≤ lo) (hlohi : lo < hi) (hhi : hi ≤ 1) (halpha : 0 ≤ alpha)
    (hc : 1 ≤ c+2*alpha*lo)
    (hcorner00 : 1+2*lo^a ≤ (c+2*alpha*lo)^a)
    (hcorner10 : 1+hi^a+lo^a ≤ (c+alpha*(hi+lo))^a)
    (hcorner11 : 1+2*hi^a ≤ (c+2*alpha*hi)^a)
    (X : Fin 3 → Fin 3 → ℝ)
    (hmain : ∀ i, 0 ≤ pair X i i)
    (hlower : ∀ i h, i ≠ h → lo*pair X i i ≤ pair X i h)
    (hupper : ∀ i h, i ≠ h → |pair X i h| ≤ hi*pair X i i)
    (i j l : Fin 3) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    lpNorm p (pair X i) ≤ c*pair X i i+alpha*(pair X i j+pair X i l) := by
  have hh := rectangle_majorant hp ha hap hlo hlohi hhi halpha hc hcorner00 hcorner10 hcorner11
    (hmain i) (hlower i j hij) ((le_abs_self _).trans (hupper i j hij))
    (hlower i l hil) ((le_abs_self _).trans (hupper i l hil))
  have he : lpNorm p (pair X i) =
      (|pair X i i|^p+|pair X i j|^p+|pair X i l|^p)^(1/p) := by
    simp only [lpNorm,Real.norm_eq_abs]
    congr 1
    fin_cases i <;> fin_cases j <;> fin_cases l <;> try contradiction
    all_goals simp [Fin.sum_univ_three] <;> ring
  rw [he]
  exact hh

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
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 40000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle HlawkaSchatten.DiagonalCutoff6
theorem support_rectangle_w1197_s3_0 (p : ℝ) (hpa : (8389/2048 : ℝ) ≤ p) (hpb : p ≤ (4195/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-2137616993/10000000000 : ℝ)*x 0 + (2711873997/5000000000 : ℝ)*x 1 + (2618496001/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2137616993/10000000000 : ℝ)^4195 ≤ (12988125739539/100000000000000 : ℝ)^3171 := by
    have hnat : (2137616993 : ℕ)^4195*100000000000000^3171 ≤ 12988125739539^3171*10000000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2137616993 10000000000 12988125739539 100000000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2711873997/5000000000 : ℝ)^4195 ≤ (44514117216527/100000000000000 : ℝ)^3171 := by
    have hnat : (2711873997 : ℕ)^4195*100000000000000^3171 ≤ 44514117216527^3171*5000000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2711873997 5000000000 44514117216527 100000000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2618496001/5000000000 : ℝ)^4195 ≤ (21248878513457/50000000000000 : ℝ)^3171 := by
    have hnat : (2618496001 : ℕ)^4195*50000000000000^3171 ≤ 21248878513457^3171*5000000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2618496001 5000000000 21248878513457 50000000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4195/1024 : ℝ)) 4195 3171 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-2137616993/10000000000 : ℝ), (2711873997/5000000000 : ℝ), (2618496001/5000000000 : ℝ)] ![(12988125739539/100000000000000 : ℝ), (44514117216527/100000000000000 : ℝ), (21248878513457/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-2137616993/10000000000 : ℝ)|^4195 ≤ (12988125739539/100000000000000 : ℝ)^3171
        have hw : |(-2137616993/10000000000 : ℝ)|=(2137616993/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2711873997/5000000000 : ℝ)|^4195 ≤ (44514117216527/100000000000000 : ℝ)^3171
        have hw : |(2711873997/5000000000 : ℝ)|=(2711873997/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2618496001/5000000000 : ℝ)|^4195 ≤ (21248878513457/50000000000000 : ℝ)^3171
        have hw : |(2618496001/5000000000 : ℝ)|=(2618496001/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1197_s3_1 (p : ℝ) (hpa : (8389/2048 : ℝ) ≤ p) (hpb : p ≤ (4195/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5352501099/10000000000 : ℝ)*x 0 + (-2232970337/10000000000 : ℝ)*x 1 + (41895937/80000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5352501099/10000000000 : ℝ)^4195 ≤ (8748438459747/20000000000000 : ℝ)^3171 := by
    have hnat : (5352501099 : ℕ)^4195*20000000000000^3171 ≤ 8748438459747^3171*10000000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5352501099 10000000000 8748438459747 20000000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2232970337/10000000000 : ℝ)^4195 ≤ (13760049336031/100000000000000 : ℝ)^3171 := by
    have hnat : (2232970337 : ℕ)^4195*100000000000000^3171 ≤ 13760049336031^3171*10000000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2232970337 10000000000 13760049336031 100000000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (41895937/80000000 : ℝ)^4195 ≤ (42497758347373/100000000000000 : ℝ)^3171 := by
    have hnat : (41895937 : ℕ)^4195*100000000000000^3171 ≤ 42497758347373^3171*80000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      41895937 80000000 42497758347373 100000000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4195/1024 : ℝ)) 4195 3171 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5352501099/10000000000 : ℝ), (-2232970337/10000000000 : ℝ), (41895937/80000000 : ℝ)] ![(8748438459747/20000000000000 : ℝ), (13760049336031/100000000000000 : ℝ), (42497758347373/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5352501099/10000000000 : ℝ)|^4195 ≤ (8748438459747/20000000000000 : ℝ)^3171
        have hw : |(5352501099/10000000000 : ℝ)|=(5352501099/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2232970337/10000000000 : ℝ)|^4195 ≤ (13760049336031/100000000000000 : ℝ)^3171
        have hw : |(-2232970337/10000000000 : ℝ)|=(2232970337/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(41895937/80000000 : ℝ)|^4195 ≤ (42497758347373/100000000000000 : ℝ)^3171
        have hw : |(41895937/80000000 : ℝ)|=(41895937/80000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1197_s3_2 (p : ℝ) (hpa : (8389/2048 : ℝ) ≤ p) (hpb : p ≤ (4195/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5352501023/10000000000 : ℝ)*x 0 + (5236992307/10000000000 : ℝ)*x 1 + (-2232970199/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5352501023/10000000000 : ℝ)^4195 ≤ (43742191477073/100000000000000 : ℝ)^3171 := by
    have hnat : (5352501023 : ℕ)^4195*100000000000000^3171 ≤ 43742191477073^3171*10000000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5352501023 10000000000 43742191477073 100000000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5236992307/10000000000 : ℝ)^4195 ≤ (42497760301223/100000000000000 : ℝ)^3171 := by
    have hnat : (5236992307 : ℕ)^4195*100000000000000^3171 ≤ 42497760301223^3171*10000000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5236992307 10000000000 42497760301223 100000000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2232970199/10000000000 : ℝ)^4195 ≤ (13760048211033/100000000000000 : ℝ)^3171 := by
    have hnat : (2232970199 : ℕ)^4195*100000000000000^3171 ≤ 13760048211033^3171*10000000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2232970199 10000000000 13760048211033 100000000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4195/1024 : ℝ)) 4195 3171 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5352501023/10000000000 : ℝ), (5236992307/10000000000 : ℝ), (-2232970199/10000000000 : ℝ)] ![(43742191477073/100000000000000 : ℝ), (42497760301223/100000000000000 : ℝ), (13760048211033/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5352501023/10000000000 : ℝ)|^4195 ≤ (43742191477073/100000000000000 : ℝ)^3171
        have hw : |(5352501023/10000000000 : ℝ)|=(5352501023/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5236992307/10000000000 : ℝ)|^4195 ≤ (42497760301223/100000000000000 : ℝ)^3171
        have hw : |(5236992307/10000000000 : ℝ)|=(5236992307/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2232970199/10000000000 : ℝ)|^4195 ≤ (13760048211033/100000000000000 : ℝ)^3171
        have hw : |(-2232970199/10000000000 : ℝ)|=(2232970199/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1197_s3_3 (p : ℝ) (hpa : (8389/2048 : ℝ) ≤ p) (hpb : p ≤ (4195/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (272190709/625000000 : ℝ)*x 0 + (16684979/40000000 : ℝ)*x 1 + (1136700733/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (272190709/625000000 : ℝ)^4195 ≤ (33297730577881/100000000000000 : ℝ)^3171 := by
    have hnat : (272190709 : ℕ)^4195*100000000000000^3171 ≤ 33297730577881^3171*625000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      272190709 625000000 33297730577881 100000000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (16684979/40000000 : ℝ)^4195 ≤ (31451356961397/100000000000000 : ℝ)^3171 := by
    have hnat : (16684979 : ℕ)^4195*100000000000000^3171 ≤ 31451356961397^3171*40000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      16684979 40000000 31451356961397 100000000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1136700733/2500000000 : ℝ)^4195 ≤ (3525091245617/10000000000000 : ℝ)^3171 := by
    have hnat : (1136700733 : ℕ)^4195*10000000000000^3171 ≤ 3525091245617^3171*2500000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1136700733 2500000000 3525091245617 10000000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4195/1024 : ℝ)) 4195 3171 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(272190709/625000000 : ℝ), (16684979/40000000 : ℝ), (1136700733/2500000000 : ℝ)] ![(33297730577881/100000000000000 : ℝ), (31451356961397/100000000000000 : ℝ), (3525091245617/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(272190709/625000000 : ℝ)|^4195 ≤ (33297730577881/100000000000000 : ℝ)^3171
        have hw : |(272190709/625000000 : ℝ)|=(272190709/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(16684979/40000000 : ℝ)|^4195 ≤ (31451356961397/100000000000000 : ℝ)^3171
        have hw : |(16684979/40000000 : ℝ)|=(16684979/40000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1136700733/2500000000 : ℝ)|^4195 ≤ (3525091245617/10000000000000 : ℝ)^3171
        have hw : |(1136700733/2500000000 : ℝ)|=(1136700733/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1197_s3_4 (p : ℝ) (hpa : (8389/2048 : ℝ) ≤ p) (hpb : p ≤ (4195/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-2137632777/10000000000 : ℝ)*x 0 + (1047538087/2000000000 : ℝ)*x 1 + (1084609141/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2137632777/10000000000 : ℝ)^4195 ≤ (6494126306371/50000000000000 : ℝ)^3171 := by
    have hnat : (2137632777 : ℕ)^4195*50000000000000^3171 ≤ 6494126306371^3171*10000000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2137632777 10000000000 6494126306371 50000000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1047538087/2000000000 : ℝ)^4195 ≤ (42505255173461/100000000000000 : ℝ)^3171 := by
    have hnat : (1047538087 : ℕ)^4195*100000000000000^3171 ≤ 42505255173461^3171*2000000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1047538087 2000000000 42505255173461 100000000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1084609141/2000000000 : ℝ)^4195 ≤ (44506492200311/100000000000000 : ℝ)^3171 := by
    have hnat : (1084609141 : ℕ)^4195*100000000000000^3171 ≤ 44506492200311^3171*2000000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1084609141 2000000000 44506492200311 100000000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4195/1024 : ℝ)) 4195 3171 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-2137632777/10000000000 : ℝ), (1047538087/2000000000 : ℝ), (1084609141/2000000000 : ℝ)] ![(6494126306371/50000000000000 : ℝ), (42505255173461/100000000000000 : ℝ), (44506492200311/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-2137632777/10000000000 : ℝ)|^4195 ≤ (6494126306371/50000000000000 : ℝ)^3171
        have hw : |(-2137632777/10000000000 : ℝ)|=(2137632777/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1047538087/2000000000 : ℝ)|^4195 ≤ (42505255173461/100000000000000 : ℝ)^3171
        have hw : |(1047538087/2000000000 : ℝ)|=(1047538087/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1084609141/2000000000 : ℝ)|^4195 ≤ (44506492200311/100000000000000 : ℝ)^3171
        have hw : |(1084609141/2000000000 : ℝ)|=(1084609141/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1197_s3_5 (p : ℝ) (hpa : (8389/2048 : ℝ) ≤ p) (hpb : p ≤ (4195/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5305001759/10000000000 : ℝ)*x 0 + (-63966137/312500000 : ℝ)*x 1 + (5423045629/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5305001759/10000000000 : ℝ)^4195 ≤ (43229398109461/100000000000000 : ℝ)^3171 := by
    have hnat : (5305001759 : ℕ)^4195*100000000000000^3171 ≤ 43229398109461^3171*10000000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5305001759 10000000000 43229398109461 100000000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (63966137/312500000 : ℝ)^4195 ≤ (1533013811133/12500000000000 : ℝ)^3171 := by
    have hnat : (63966137 : ℕ)^4195*12500000000000^3171 ≤ 1533013811133^3171*312500000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      63966137 312500000 1533013811133 12500000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5423045629/10000000000 : ℝ)^4195 ≤ (695413927737/1562500000000 : ℝ)^3171 := by
    have hnat : (5423045629 : ℕ)^4195*1562500000000^3171 ≤ 695413927737^3171*10000000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5423045629 10000000000 695413927737 1562500000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4195/1024 : ℝ)) 4195 3171 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5305001759/10000000000 : ℝ), (-63966137/312500000 : ℝ), (5423045629/10000000000 : ℝ)] ![(43229398109461/100000000000000 : ℝ), (1533013811133/12500000000000 : ℝ), (695413927737/1562500000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5305001759/10000000000 : ℝ)|^4195 ≤ (43229398109461/100000000000000 : ℝ)^3171
        have hw : |(5305001759/10000000000 : ℝ)|=(5305001759/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-63966137/312500000 : ℝ)|^4195 ≤ (1533013811133/12500000000000 : ℝ)^3171
        have hw : |(-63966137/312500000 : ℝ)|=(63966137/312500000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5423045629/10000000000 : ℝ)|^4195 ≤ (695413927737/1562500000000 : ℝ)^3171
        have hw : |(5423045629/10000000000 : ℝ)|=(5423045629/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1197_s3_6 (p : ℝ) (hpa : (8389/2048 : ℝ) ≤ p) (hpb : p ≤ (4195/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (2652500683/5000000000 : ℝ)*x 0 + (5423046051/10000000000 : ℝ)*x 1 + (-1023458171/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2652500683/5000000000 : ℝ)^4195 ≤ (43229393872817/100000000000000 : ℝ)^3171 := by
    have hnat : (2652500683 : ℕ)^4195*100000000000000^3171 ≤ 43229393872817^3171*5000000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2652500683 5000000000 43229393872817 100000000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5423046051/10000000000 : ℝ)^4195 ≤ (8901299191377/20000000000000 : ℝ)^3171 := by
    have hnat : (5423046051 : ℕ)^4195*20000000000000^3171 ≤ 8901299191377^3171*10000000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5423046051 10000000000 8901299191377 20000000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1023458171/5000000000 : ℝ)^4195 ≤ (12264110156159/100000000000000 : ℝ)^3171 := by
    have hnat : (1023458171 : ℕ)^4195*100000000000000^3171 ≤ 12264110156159^3171*5000000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1023458171 5000000000 12264110156159 100000000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4195/1024 : ℝ)) 4195 3171 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2652500683/5000000000 : ℝ), (5423046051/10000000000 : ℝ), (-1023458171/5000000000 : ℝ)] ![(43229393872817/100000000000000 : ℝ), (8901299191377/20000000000000 : ℝ), (12264110156159/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2652500683/5000000000 : ℝ)|^4195 ≤ (43229393872817/100000000000000 : ℝ)^3171
        have hw : |(2652500683/5000000000 : ℝ)|=(2652500683/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5423046051/10000000000 : ℝ)|^4195 ≤ (8901299191377/20000000000000 : ℝ)^3171
        have hw : |(5423046051/10000000000 : ℝ)|=(5423046051/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1023458171/5000000000 : ℝ)|^4195 ≤ (12264110156159/100000000000000 : ℝ)^3171
        have hw : |(-1023458171/5000000000 : ℝ)|=(1023458171/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1197_s3_7 (p : ℝ) (hpa : (8389/2048 : ℝ) ≤ p) (hpb : p ≤ (4195/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (4355083283/10000000000 : ℝ)*x 0 + (4545398039/10000000000 : ℝ)*x 1 + (4172656767/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4355083283/10000000000 : ℝ)^4195 ≤ (4162256704337/12500000000000 : ℝ)^3171 := by
    have hnat : (4355083283 : ℕ)^4195*12500000000000^3171 ≤ 4162256704337^3171*10000000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4355083283 10000000000 4162256704337 12500000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4545398039/10000000000 : ℝ)^4195 ≤ (35236503864481/100000000000000 : ℝ)^3171 := by
    have hnat : (4545398039 : ℕ)^4195*100000000000000^3171 ≤ 35236503864481^3171*10000000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4545398039 10000000000 35236503864481 100000000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4172656767/10000000000 : ℝ)^4195 ≤ (31465442488323/100000000000000 : ℝ)^3171 := by
    have hnat : (4172656767 : ℕ)^4195*100000000000000^3171 ≤ 31465442488323^3171*10000000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4172656767 10000000000 31465442488323 100000000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4195/1024 : ℝ)) 4195 3171 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4355083283/10000000000 : ℝ), (4545398039/10000000000 : ℝ), (4172656767/10000000000 : ℝ)] ![(4162256704337/12500000000000 : ℝ), (35236503864481/100000000000000 : ℝ), (31465442488323/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4355083283/10000000000 : ℝ)|^4195 ≤ (4162256704337/12500000000000 : ℝ)^3171
        have hw : |(4355083283/10000000000 : ℝ)|=(4355083283/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4545398039/10000000000 : ℝ)|^4195 ≤ (35236503864481/100000000000000 : ℝ)^3171
        have hw : |(4545398039/10000000000 : ℝ)|=(4545398039/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4172656767/10000000000 : ℝ)|^4195 ≤ (31465442488323/100000000000000 : ℝ)^3171
        have hw : |(4172656767/10000000000 : ℝ)|=(4172656767/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1197_s3 (p A d : ℝ) (hA : A ≤ 3) (hpa : (8389/2048 : ℝ) ≤ p) (hpb : p ≤ (4195/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (150547951/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2043/12500 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (291/3125 : ℝ)*pair X i i ≤ pair X i h) :
    (1349/12500 : ℝ)*pair X 0 0 ≤ pair X 0 1 ∧ pair X 0 1 ≤ (1843/12500 : ℝ)*pair X 0 0 := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (2043/12500 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (291/3125 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (2043/12500 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (291/3125 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (2043/12500 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (291/3125 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (2043/12500 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (291/3125 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (2043/12500 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (291/3125 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (2043/12500 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (291/3125 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hlower 2 1 (by decide)
  have fm0 := f.main 0
  simp only [pair0,pair1,pair2,Pi.add_apply] at fm0
  have fx01 := abs_le.mp (f.maximal 0 1)
  simp only [pair0,pair1,pair2,Pi.add_apply] at fx01
  have fx02 := abs_le.mp (f.maximal 0 2)
  simp only [pair0,pair1,pair2,Pi.add_apply] at fx02
  have fm1 := f.main 1
  simp only [pair0,pair1,pair2,Pi.add_apply] at fm1
  have fx10 := abs_le.mp (f.maximal 1 0)
  simp only [pair0,pair1,pair2,Pi.add_apply] at fx10
  have fx12 := abs_le.mp (f.maximal 1 2)
  simp only [pair0,pair1,pair2,Pi.add_apply] at fx12
  have fm2 := f.main 2
  simp only [pair0,pair1,pair2,Pi.add_apply] at fm2
  have fx20 := abs_le.mp (f.maximal 2 0)
  simp only [pair0,pair1,pair2,Pi.add_apply] at fx20
  have fx21 := abs_le.mp (f.maximal 2 1)
  simp only [pair0,pair1,pair2,Pi.add_apply] at fx21
  have base19 : ((1 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    linarith only [(f.coord 1 2).2]
  have base23 : ((1 : ℝ)*X 2 1+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    linarith only [(f.coord 2 1).2]
  have base65 : ((1 : ℝ)*X 0 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 0).2]
  have base66 : ((-1 : ℝ)*X 0 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 0).1]
  have base67 : ((1 : ℝ)*X 0 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 1).2]
  have base68 : ((-1 : ℝ)*X 0 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 1).1]
  have base69 : ((1 : ℝ)*X 0 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 2).2]
  have base70 : ((-1 : ℝ)*X 0 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 2).1]
  have base71 : ((1 : ℝ)*X 1 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 0).2]
  have base72 : ((-1 : ℝ)*X 1 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 0).1]
  have base73 : ((1 : ℝ)*X 1 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 1).2]
  have base74 : ((-1 : ℝ)*X 1 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 1).1]
  have base75 : ((1 : ℝ)*X 1 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 2).2]
  have base76 : ((-1 : ℝ)*X 1 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 2).1]
  have base77 : ((1 : ℝ)*X 2 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 0).2]
  have base78 : ((-1 : ℝ)*X 2 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 0).1]
  have base79 : ((1 : ℝ)*X 2 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 1).2]
  have base80 : ((-1 : ℝ)*X 2 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 1).1]
  have base81 : ((1 : ℝ)*X 2 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 2).2]
  have base82 : ((-1 : ℝ)*X 2 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 2).1]
  have base83 : ((1 : ℝ)*N 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 0).2]
  have base84 : ((-1 : ℝ)*N 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 0).1]
  have base85 : ((1 : ℝ)*N 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 1).2]
  have base86 : ((-1 : ℝ)*N 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 1).1]
  have base87 : ((1 : ℝ)*N 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 2).2]
  have base88 : ((-1 : ℝ)*N 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 2).1]
  have base89 : ((1 : ℝ)*P 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 0).2]
  have base90 : ((-1 : ℝ)*P 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 0).1]
  have base91 : ((1 : ℝ)*P 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 1).2]
  have base92 : ((-1 : ℝ)*P 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 1).1]
  have base93 : ((1 : ℝ)*P 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 2).2]
  have base94 : ((-1 : ℝ)*P 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 2).1]
  have base95 : ((1 : ℝ)*T) ≤ (3 : ℝ) := by
    linarith only [bounds.2.2.2.2]
  have base96 : ((-1 : ℝ)*T) ≤ (3 : ℝ) := by
    linarith only [bounds.2.2.2.1]
  have hpowlo : (291/3125 : ℝ) ^ (8389/2048 : ℝ) ≤ (2992076318325983/50000000000000000000 : ℝ) := by
    have hpowers : (291/3125 : ℝ)^8389 ≤ (2992076318325983/50000000000000000000 : ℝ)^2048 := by
      have hnat : (291 : ℕ)^8389*50000000000000000000^2048 ≤ 2992076318325983^2048*3125^8389 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        291 3125 2992076318325983 50000000000000000000 8389 2048 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (291/3125 : ℝ)) (X := (2992076318325983/50000000000000000000 : ℝ)) (by norm_num) (by norm_num) 8389 2048 (by norm_num) hpowers
    exact h
  have hpowhi : (2043/12500 : ℝ) ^ (8389/2048 : ℝ) ≤ (11989339107186539/20000000000000000000 : ℝ) := by
    have hpowers : (2043/12500 : ℝ)^8389 ≤ (11989339107186539/20000000000000000000 : ℝ)^2048 := by
      have hnat : (2043 : ℕ)^8389*20000000000000000000^2048 ≤ 11989339107186539^2048*12500^8389 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2043 12500 11989339107186539 20000000000000000000 8389 2048 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (2043/12500 : ℝ)) (X := (11989339107186539/20000000000000000000 : ℝ)) (by norm_num) (by norm_num) 8389 2048 (by norm_num) hpowers
    exact h
  have hcorner00 : (25002992076318325983/25000000000000000000 : ℝ) ≤ (2500073042021041/2500000000000000 : ℝ) ^ (8389/2048 : ℝ) := by
    have hpowers : (25002992076318325983/25000000000000000000 : ℝ)^2048 ≤ (2500073042021041/2500000000000000 : ℝ)^8389 := by
      have hnat : (25002992076318325983 : ℕ)^2048*2500000000000000^8389 ≤ 2500073042021041^8389*25000000000000000000^2048 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        25002992076318325983 25000000000000000000 2500073042021041 2500000000000000 2048 8389 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2500073042021041/2500000000000000 : ℝ)) (X := (25002992076318325983/25000000000000000000 : ℝ)) (by norm_num) 8389 2048 (by norm_num) hpowers
    exact h
  have hcorner10 : (100065930848172584661/100000000000000000000 : ℝ) ≤ (2000321832744549/2000000000000000 : ℝ) ^ (8389/2048 : ℝ) := by
    have hpowers : (100065930848172584661/100000000000000000000 : ℝ)^2048 ≤ (2000321832744549/2000000000000000 : ℝ)^8389 := by
      have hnat : (100065930848172584661 : ℕ)^2048*2000000000000000^8389 ≤ 2000321832744549^8389*100000000000000000000^2048 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        100065930848172584661 100000000000000000000 2000321832744549 2000000000000000 2048 8389 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2000321832744549/2000000000000000 : ℝ)) (X := (100065930848172584661/100000000000000000000 : ℝ)) (by norm_num) 8389 2048 (by norm_num) hpowers
    exact h
  have hcorner11 : (10011989339107186539/10000000000000000000 : ℝ) ≤ (5001463079680663/5000000000000000 : ℝ) ^ (8389/2048 : ℝ) := by
    have hpowers : (10011989339107186539/10000000000000000000 : ℝ)^2048 ≤ (5001463079680663/5000000000000000 : ℝ)^8389 := by
      have hnat : (10011989339107186539 : ℕ)^2048*5000000000000000^8389 ≤ 5001463079680663^8389*10000000000000000000^2048 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        10011989339107186539 10000000000000000000 5001463079680663 5000000000000000 2048 8389 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5001463079680663/5000000000000000 : ℝ)) (X := (10011989339107186539/10000000000000000000 : ℝ)) (by norm_num) 8389 2048 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(2992076318325983/50000000000000000000 : ℝ) ≤ ((732265904158280299/732500000000000000 : ℝ)+2*(1316995638581/703200000000000 : ℝ)*(291/3125 : ℝ))^(8389/2048 : ℝ) := by
    rw [show (732265904158280299/732500000000000000 : ℝ)+2*(1316995638581/703200000000000 : ℝ)*(291/3125 : ℝ)=(2500073042021041/2500000000000000 : ℝ) by norm_num, show 1+2*(2992076318325983/50000000000000000000 : ℝ)=(25002992076318325983/25000000000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(11989339107186539/20000000000000000000 : ℝ)+(2992076318325983/50000000000000000000 : ℝ) ≤ ((732265904158280299/732500000000000000 : ℝ)+(1316995638581/703200000000000 : ℝ)*((2043/12500 : ℝ)+(291/3125 : ℝ)))^(8389/2048 : ℝ) := by
    rw [show (732265904158280299/732500000000000000 : ℝ)+(1316995638581/703200000000000 : ℝ)*((2043/12500 : ℝ)+(291/3125 : ℝ))=(2000321832744549/2000000000000000 : ℝ) by norm_num, show 1+(11989339107186539/20000000000000000000 : ℝ)+(2992076318325983/50000000000000000000 : ℝ)=(100065930848172584661/100000000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(11989339107186539/20000000000000000000 : ℝ) ≤ ((732265904158280299/732500000000000000 : ℝ)+2*(1316995638581/703200000000000 : ℝ)*(2043/12500 : ℝ))^(8389/2048 : ℝ) := by
    rw [show (732265904158280299/732500000000000000 : ℝ)+2*(1316995638581/703200000000000 : ℝ)*(2043/12500 : ℝ)=(5001463079680663/5000000000000000 : ℝ) by norm_num, show 1+2*(11989339107186539/20000000000000000000 : ℝ)=(10011989339107186539/10000000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (732265904158280299/732500000000000000 : ℝ)*(X 1 0+X 2 0)+(1316995638581/703200000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (8389/2048 : ℝ)) (lo := (291/3125 : ℝ)) (hi := (2043/12500 : ℝ)) (c := (732265904158280299/732500000000000000 : ℝ)) (alpha := (1316995638581/703200000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (732265904158280299/732500000000000000 : ℝ)*(X 0 1+X 2 1)+(1316995638581/703200000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (8389/2048 : ℝ)) (lo := (291/3125 : ℝ)) (hi := (2043/12500 : ℝ)) (c := (732265904158280299/732500000000000000 : ℝ)) (alpha := (1316995638581/703200000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (732265904158280299/732500000000000000 : ℝ)*(X 0 2+X 1 2)+(1316995638581/703200000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (8389/2048 : ℝ)) (lo := (291/3125 : ℝ)) (hi := (2043/12500 : ℝ)) (c := (732265904158280299/732500000000000000 : ℝ)) (alpha := (1316995638581/703200000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-2137616993/10000000000 : ℝ)*X 0 0+(2711873997/5000000000 : ℝ)*X 0 1+(2618496001/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1197_s3_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((5352501099/10000000000 : ℝ)*X 1 0+(-2232970337/10000000000 : ℝ)*X 1 1+(41895937/80000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1197_s3_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((5352501023/10000000000 : ℝ)*X 2 0+(5236992307/10000000000 : ℝ)*X 2 1+(-2232970199/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1197_s3_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((272190709/625000000 : ℝ)*X 0 0+(16684979/40000000 : ℝ)*X 0 1+(1136700733/2500000000 : ℝ)*X 0 2+(272190709/625000000 : ℝ)*X 1 0+(16684979/40000000 : ℝ)*X 1 1+(1136700733/2500000000 : ℝ)*X 1 2+(272190709/625000000 : ℝ)*X 2 0+(16684979/40000000 : ℝ)*X 2 1+(1136700733/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1197_s3_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-2137632777/10000000000 : ℝ)*X 0 0+(1047538087/2000000000 : ℝ)*X 0 1+(1084609141/2000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1197_s3_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((5305001759/10000000000 : ℝ)*X 1 0+(-63966137/312500000 : ℝ)*X 1 1+(5423045629/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1197_s3_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((2652500683/5000000000 : ℝ)*X 2 0+(5423046051/10000000000 : ℝ)*X 2 1+(-1023458171/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1197_s3_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((4355083283/10000000000 : ℝ)*X 0 0+(4545398039/10000000000 : ℝ)*X 0 1+(4172656767/10000000000 : ℝ)*X 0 2+(4355083283/10000000000 : ℝ)*X 1 0+(4545398039/10000000000 : ℝ)*X 1 1+(4172656767/10000000000 : ℝ)*X 1 2+(4355083283/10000000000 : ℝ)*X 2 0+(4545398039/10000000000 : ℝ)*X 2 1+(4172656767/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1197_s3_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  simp only [pair0,Pi.add_apply]
  constructor
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (23443075365104330948448049/3662500000000000000000000000000 : ℝ) := by norm_num
    linear_combination (497777011/50000000000000 : ℝ)*(base19) + (783244099/100000000000000 : ℝ)*(base23) + (569873/781250000000 : ℝ)*(lower2) + (1535059/2000000000000 : ℝ)*(upper3) + (112146747/100000000000000 : ℝ)*(upper5) + (400867599510083/10000000000000 : ℝ)*(major0) + (400867599510083/10000000000000 : ℝ)*(major1) + (400867599510083/10000000000000 : ℝ)*(major2) + (2677301579967761/50000000000000 : ℝ)*(sp0) + (2677313532685743/50000000000000 : ℝ)*(sp1) + (5354627277681409/100000000000000 : ℝ)*(sp2) + (665678393618013/25000000000000 : ℝ)*(sp3) + (12450494993/50000000000000 : ℝ)*(sp4) + (10141442773/100000000000000 : ℝ)*(sp7) + (106508948636593/4000000000000 : ℝ)*(f.failure) + (1338657015231377/25000000000000 : ℝ)*(f.sum) + (2302613502859/3516000000000000000000000000 : ℝ)*base65 + (70721923139456837/10987500000000000000000000000000 : ℝ)*base68 + (48368506224093163/10987500000000000000000000000000 : ℝ)*base69 + (145442294225006837/10987500000000000000000000000000 : ℝ)*base72 + (9631950420883/3516000000000000000000000000 : ℝ)*base73 + (15334119670293163/10987500000000000000000000000000 : ℝ)*base75 + (40440733530655663/10987500000000000000000000000000 : ℝ)*base77 + (23659671397855663/10987500000000000000000000000000 : ℝ)*base79 + (8415475602799/3516000000000000000000000000 : ℝ)*base81 + (229057/400000000000000000000 : ℝ)*base90 + (229057/400000000000000000000 : ℝ)*base92 + (229057/400000000000000000000 : ℝ)*base94 + hcertificate_margin
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (12211571021285719065290771/9156250000000000000000000000000 : ℝ) := by norm_num
    linear_combination (1068411063/100000000000000 : ℝ)*(base19) + (166167903/20000000000000 : ℝ)*(base23) + (16505291/100000000000000 : ℝ)*(upper3) + (22544417/25000000000000 : ℝ)*(lower4) + (195981/125000000000 : ℝ)*(upper5) + (1009733404257131/25000000000000 : ℝ)*(major0) + (1009733404257131/25000000000000 : ℝ)*(major1) + (1009733404257131/25000000000000 : ℝ)*(major2) + (11596106061/50000000000000 : ℝ)*(sp1) + (5577793019/25000000000000 : ℝ)*(sp2) + (67438064313283/1250000000000 : ℝ)*(sp4) + (1079004176887891/20000000000000 : ℝ)*(sp5) + (107900440061021/2000000000000 : ℝ)*(sp6) + (2682822044538171/100000000000000 : ℝ)*(sp7) + (2682822044538171/100000000000000 : ℝ)*(f.failure) + (67438064313283/1250000000000 : ℝ)*(f.sum) + (49783806782159/8790000000000000000000000000 : ℝ)*base66 + (32979165620389559/27468750000000000000000000000000 : ℝ)*base68 + (66628914187639559/27468750000000000000000000000000 : ℝ)*base70 + (121157252295795809/27468750000000000000000000000000 : ℝ)*base72 + (10029095531461/8790000000000000000000000000 : ℝ)*base73 + (423405956229983309/27468750000000000000000000000000 : ℝ)*base76 + (170234146838764559/27468750000000000000000000000000 : ℝ)*base78 + (82842486547827059/27468750000000000000000000000000 : ℝ)*base80 + (6215176929959/8790000000000000000000000000 : ℝ)*base82 + (1/100000000000000 : ℝ)*base87 + (14662379/10000000000000000000000 : ℝ)*base90 + (14662379/10000000000000000000000 : ℝ)*base92 + (14662379/10000000000000000000000 : ℝ)*base94 + hcertificate_margin
theorem rectangle_w1197_s3 (p A d : ℝ) (hA : A ≤ 3) (hpa : (8389/2048 : ℝ) ≤ p) (hpb : p ≤ (4195/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (150547951/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2043/12500 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (291/3125 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (1349/12500 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (1843/12500 : ℝ)*pair X i i := by
  exact frame_interval_of_base (base_rectangle_w1197_s3 p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 40000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle HlawkaSchatten.DiagonalCutoff6
theorem support_rectangle_w1197_s4_0 (p : ℝ) (hpa : (8389/2048 : ℝ) ≤ p) (hpb : p ≤ (4195/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-267525831/1250000000 : ℝ)*x 0 + (5399375201/10000000000 : ℝ)*x 1 + (65745863/125000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (267525831/1250000000 : ℝ)^4195 ≤ (13008945663753/100000000000000 : ℝ)^3171 := by
    have hnat : (267525831 : ℕ)^4195*100000000000000^3171 ≤ 13008945663753^3171*1250000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      267525831 1250000000 13008945663753 100000000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5399375201/10000000000 : ℝ)^4195 ≤ (44249679292103/100000000000000 : ℝ)^3171 := by
    have hnat : (5399375201 : ℕ)^4195*100000000000000^3171 ≤ 44249679292103^3171*10000000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5399375201 10000000000 44249679292103 100000000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (65745863/125000000 : ℝ)^4195 ≤ (42741375036069/100000000000000 : ℝ)^3171 := by
    have hnat : (65745863 : ℕ)^4195*100000000000000^3171 ≤ 42741375036069^3171*125000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      65745863 125000000 42741375036069 100000000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4195/1024 : ℝ)) 4195 3171 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-267525831/1250000000 : ℝ), (5399375201/10000000000 : ℝ), (65745863/125000000 : ℝ)] ![(13008945663753/100000000000000 : ℝ), (44249679292103/100000000000000 : ℝ), (42741375036069/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-267525831/1250000000 : ℝ)|^4195 ≤ (13008945663753/100000000000000 : ℝ)^3171
        have hw : |(-267525831/1250000000 : ℝ)|=(267525831/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5399375201/10000000000 : ℝ)|^4195 ≤ (44249679292103/100000000000000 : ℝ)^3171
        have hw : |(5399375201/10000000000 : ℝ)|=(5399375201/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(65745863/125000000 : ℝ)|^4195 ≤ (42741375036069/100000000000000 : ℝ)^3171
        have hw : |(65745863/125000000 : ℝ)|=(65745863/125000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1197_s4_1 (p : ℝ) (hpa : (8389/2048 : ℝ) ≤ p) (hpb : p ≤ (4195/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5346382087/10000000000 : ℝ)*x 0 + (-1105582733/5000000000 : ℝ)*x 1 + (5259669203/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5346382087/10000000000 : ℝ)^4195 ≤ (43676049797257/100000000000000 : ℝ)^3171 := by
    have hnat : (5346382087 : ℕ)^4195*100000000000000^3171 ≤ 43676049797257^3171*10000000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5346382087 10000000000 43676049797257 100000000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1105582733/5000000000 : ℝ)^4195 ≤ (3395643349597/25000000000000 : ℝ)^3171 := by
    have hnat : (1105582733 : ℕ)^4195*25000000000000^3171 ≤ 3395643349597^3171*5000000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1105582733 5000000000 3395643349597 25000000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5259669203/10000000000 : ℝ)^4195 ≤ (42741376788389/100000000000000 : ℝ)^3171 := by
    have hnat : (5259669203 : ℕ)^4195*100000000000000^3171 ≤ 42741376788389^3171*10000000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5259669203 10000000000 42741376788389 100000000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4195/1024 : ℝ)) 4195 3171 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5346382087/10000000000 : ℝ), (-1105582733/5000000000 : ℝ), (5259669203/10000000000 : ℝ)] ![(43676049797257/100000000000000 : ℝ), (3395643349597/25000000000000 : ℝ), (42741376788389/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5346382087/10000000000 : ℝ)|^4195 ≤ (43676049797257/100000000000000 : ℝ)^3171
        have hw : |(5346382087/10000000000 : ℝ)|=(5346382087/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1105582733/5000000000 : ℝ)|^4195 ≤ (3395643349597/25000000000000 : ℝ)^3171
        have hw : |(-1105582733/5000000000 : ℝ)|=(1105582733/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5259669203/10000000000 : ℝ)|^4195 ≤ (42741376788389/100000000000000 : ℝ)^3171
        have hw : |(5259669203/10000000000 : ℝ)|=(5259669203/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1197_s4_2 (p : ℝ) (hpa : (8389/2048 : ℝ) ≤ p) (hpb : p ≤ (4195/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5346382143/10000000000 : ℝ)*x 0 + (5259669047/10000000000 : ℝ)*x 1 + (-2211165599/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5346382143/10000000000 : ℝ)^4195 ≤ (43676050402469/100000000000000 : ℝ)^3171 := by
    have hnat : (5346382143 : ℕ)^4195*100000000000000^3171 ≤ 43676050402469^3171*10000000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5346382143 10000000000 43676050402469 100000000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5259669047/10000000000 : ℝ)^4195 ≤ (21370687555661/50000000000000 : ℝ)^3171 := by
    have hnat : (5259669047 : ℕ)^4195*50000000000000^3171 ≤ 21370687555661^3171*10000000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5259669047 10000000000 21370687555661 50000000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2211165599/10000000000 : ℝ)^4195 ≤ (2716514895839/20000000000000 : ℝ)^3171 := by
    have hnat : (2211165599 : ℕ)^4195*20000000000000^3171 ≤ 2716514895839^3171*10000000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2211165599 10000000000 2716514895839 20000000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4195/1024 : ℝ)) 4195 3171 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5346382143/10000000000 : ℝ), (5259669047/10000000000 : ℝ), (-2211165599/10000000000 : ℝ)] ![(43676050402469/100000000000000 : ℝ), (21370687555661/50000000000000 : ℝ), (2716514895839/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5346382143/10000000000 : ℝ)|^4195 ≤ (43676050402469/100000000000000 : ℝ)^3171
        have hw : |(5346382143/10000000000 : ℝ)|=(5346382143/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5259669047/10000000000 : ℝ)|^4195 ≤ (21370687555661/50000000000000 : ℝ)^3171
        have hw : |(5259669047/10000000000 : ℝ)|=(5259669047/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2211165599/10000000000 : ℝ)|^4195 ≤ (2716514895839/20000000000000 : ℝ)^3171
        have hw : |(-2211165599/10000000000 : ℝ)|=(2211165599/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1197_s4_3 (p : ℝ) (hpa : (8389/2048 : ℝ) ≤ p) (hpb : p ≤ (4195/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (2178300287/5000000000 : ℝ)*x 0 + (4218353311/10000000000 : ℝ)*x 1 + (4499296181/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2178300287/5000000000 : ℝ)^4195 ≤ (6662680324297/20000000000000 : ℝ)^3171 := by
    have hnat : (2178300287 : ℕ)^4195*20000000000000^3171 ≤ 6662680324297^3171*5000000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2178300287 5000000000 6662680324297 20000000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4218353311/10000000000 : ℝ)^4195 ≤ (15961057903581/50000000000000 : ℝ)^3171 := by
    have hnat : (4218353311 : ℕ)^4195*50000000000000^3171 ≤ 15961057903581^3171*10000000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4218353311 10000000000 15961057903581 50000000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4499296181/10000000000 : ℝ)^4195 ≤ (17382241279597/50000000000000 : ℝ)^3171 := by
    have hnat : (4499296181 : ℕ)^4195*50000000000000^3171 ≤ 17382241279597^3171*10000000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4499296181 10000000000 17382241279597 50000000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4195/1024 : ℝ)) 4195 3171 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2178300287/5000000000 : ℝ), (4218353311/10000000000 : ℝ), (4499296181/10000000000 : ℝ)] ![(6662680324297/20000000000000 : ℝ), (15961057903581/50000000000000 : ℝ), (17382241279597/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2178300287/5000000000 : ℝ)|^4195 ≤ (6662680324297/20000000000000 : ℝ)^3171
        have hw : |(2178300287/5000000000 : ℝ)|=(2178300287/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4218353311/10000000000 : ℝ)|^4195 ≤ (15961057903581/50000000000000 : ℝ)^3171
        have hw : |(4218353311/10000000000 : ℝ)|=(4218353311/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4499296181/10000000000 : ℝ)|^4195 ≤ (17382241279597/50000000000000 : ℝ)^3171
        have hw : |(4499296181/10000000000 : ℝ)|=(4499296181/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1197_s4_4 (p : ℝ) (hpa : (8389/2048 : ℝ) ≤ p) (hpb : p ≤ (4195/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-2140213149/10000000000 : ℝ)*x 0 + (82188447/156250000 : ℝ)*x 1 + (2699491051/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2140213149/10000000000 : ℝ)^4195 ≤ (1300899793977/10000000000000 : ℝ)^3171 := by
    have hnat : (2140213149 : ℕ)^4195*10000000000000^3171 ≤ 1300899793977^3171*10000000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2140213149 10000000000 1300899793977 10000000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (82188447/156250000 : ℝ)^4195 ≤ (42745584610653/100000000000000 : ℝ)^3171 := by
    have hnat : (82188447 : ℕ)^4195*100000000000000^3171 ≤ 42745584610653^3171*156250000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      82188447 156250000 42745584610653 100000000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2699491051/5000000000 : ℝ)^4195 ≤ (691334647377/1562500000000 : ℝ)^3171 := by
    have hnat : (2699491051 : ℕ)^4195*1562500000000^3171 ≤ 691334647377^3171*5000000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2699491051 5000000000 691334647377 1562500000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4195/1024 : ℝ)) 4195 3171 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-2140213149/10000000000 : ℝ), (82188447/156250000 : ℝ), (2699491051/5000000000 : ℝ)] ![(1300899793977/10000000000000 : ℝ), (42745584610653/100000000000000 : ℝ), (691334647377/1562500000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-2140213149/10000000000 : ℝ)|^4195 ≤ (1300899793977/10000000000000 : ℝ)^3171
        have hw : |(-2140213149/10000000000 : ℝ)|=(2140213149/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(82188447/156250000 : ℝ)|^4195 ≤ (42745584610653/100000000000000 : ℝ)^3171
        have hw : |(82188447/156250000 : ℝ)|=(82188447/156250000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2699491051/5000000000 : ℝ)|^4195 ≤ (691334647377/1562500000000 : ℝ)^3171
        have hw : |(2699491051/5000000000 : ℝ)|=(2699491051/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1197_s4_5 (p : ℝ) (hpa : (8389/2048 : ℝ) ≤ p) (hpb : p ≤ (4195/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5310847847/10000000000 : ℝ)*x 0 + (-2071852931/10000000000 : ℝ)*x 1 + (5398981877/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5310847847/10000000000 : ℝ)^4195 ≤ (43292431689927/100000000000000 : ℝ)^3171 := by
    have hnat : (5310847847 : ℕ)^4195*100000000000000^3171 ≤ 43292431689927^3171*10000000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5310847847 10000000000 43292431689927 100000000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2071852931/10000000000 : ℝ)^4195 ≤ (1557769162857/12500000000000 : ℝ)^3171 := by
    have hnat : (2071852931 : ℕ)^4195*12500000000000^3171 ≤ 1557769162857^3171*10000000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2071852931 10000000000 1557769162857 12500000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5398981877/10000000000 : ℝ)^4195 ≤ (1769816599711/4000000000000 : ℝ)^3171 := by
    have hnat : (5398981877 : ℕ)^4195*4000000000000^3171 ≤ 1769816599711^3171*10000000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5398981877 10000000000 1769816599711 4000000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4195/1024 : ℝ)) 4195 3171 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5310847847/10000000000 : ℝ), (-2071852931/10000000000 : ℝ), (5398981877/10000000000 : ℝ)] ![(43292431689927/100000000000000 : ℝ), (1557769162857/12500000000000 : ℝ), (1769816599711/4000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5310847847/10000000000 : ℝ)|^4195 ≤ (43292431689927/100000000000000 : ℝ)^3171
        have hw : |(5310847847/10000000000 : ℝ)|=(5310847847/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2071852931/10000000000 : ℝ)|^4195 ≤ (1557769162857/12500000000000 : ℝ)^3171
        have hw : |(-2071852931/10000000000 : ℝ)|=(2071852931/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5398981877/10000000000 : ℝ)|^4195 ≤ (1769816599711/4000000000000 : ℝ)^3171
        have hw : |(5398981877/10000000000 : ℝ)|=(5398981877/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1197_s4_6 (p : ℝ) (hpa : (8389/2048 : ℝ) ≤ p) (hpb : p ≤ (4195/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (531084769/1000000000 : ℝ)*x 0 + (5398982229/10000000000 : ℝ)*x 1 + (-258981583/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (531084769/1000000000 : ℝ)^4195 ≤ (5411553749603/12500000000000 : ℝ)^3171 := by
    have hnat : (531084769 : ℕ)^4195*12500000000000^3171 ≤ 5411553749603^3171*1000000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      531084769 1000000000 5411553749603 12500000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5398982229/10000000000 : ℝ)^4195 ≤ (2765338675563/6250000000000 : ℝ)^3171 := by
    have hnat : (5398982229 : ℕ)^4195*6250000000000^3171 ≤ 2765338675563^3171*10000000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5398982229 10000000000 2765338675563 6250000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (258981583/1250000000 : ℝ)^4195 ≤ (12462151178237/100000000000000 : ℝ)^3171 := by
    have hnat : (258981583 : ℕ)^4195*100000000000000^3171 ≤ 12462151178237^3171*1250000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      258981583 1250000000 12462151178237 100000000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4195/1024 : ℝ)) 4195 3171 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(531084769/1000000000 : ℝ), (5398982229/10000000000 : ℝ), (-258981583/1250000000 : ℝ)] ![(5411553749603/12500000000000 : ℝ), (2765338675563/6250000000000 : ℝ), (12462151178237/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(531084769/1000000000 : ℝ)|^4195 ≤ (5411553749603/12500000000000 : ℝ)^3171
        have hw : |(531084769/1000000000 : ℝ)|=(531084769/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5398982229/10000000000 : ℝ)|^4195 ≤ (2765338675563/6250000000000 : ℝ)^3171
        have hw : |(5398982229/10000000000 : ℝ)|=(5398982229/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-258981583/1250000000 : ℝ)|^4195 ≤ (12462151178237/100000000000000 : ℝ)^3171
        have hw : |(-258981583/1250000000 : ℝ)|=(258981583/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1197_s4_7 (p : ℝ) (hpa : (8389/2048 : ℝ) ≤ p) (hpb : p ≤ (4195/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (4356613953/10000000000 : ℝ)*x 0 + (4498509131/10000000000 : ℝ)*x 1 + (2109571677/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4356613953/10000000000 : ℝ)^4195 ≤ (4164192120367/12500000000000 : ℝ)^3171 := by
    have hnat : (4356613953 : ℕ)^4195*12500000000000^3171 ≤ 4164192120367^3171*10000000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4356613953 10000000000 4164192120367 12500000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4498509131/10000000000 : ℝ)^4195 ≤ (34756437727437/100000000000000 : ℝ)^3171 := by
    have hnat : (4498509131 : ℕ)^4195*100000000000000^3171 ≤ 34756437727437^3171*10000000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4498509131 10000000000 34756437727437 100000000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2109571677/5000000000 : ℝ)^4195 ≤ (31930025293899/100000000000000 : ℝ)^3171 := by
    have hnat : (2109571677 : ℕ)^4195*100000000000000^3171 ≤ 31930025293899^3171*5000000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2109571677 5000000000 31930025293899 100000000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4195/1024 : ℝ)) 4195 3171 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4356613953/10000000000 : ℝ), (4498509131/10000000000 : ℝ), (2109571677/5000000000 : ℝ)] ![(4164192120367/12500000000000 : ℝ), (34756437727437/100000000000000 : ℝ), (31930025293899/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4356613953/10000000000 : ℝ)|^4195 ≤ (4164192120367/12500000000000 : ℝ)^3171
        have hw : |(4356613953/10000000000 : ℝ)|=(4356613953/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4498509131/10000000000 : ℝ)|^4195 ≤ (34756437727437/100000000000000 : ℝ)^3171
        have hw : |(4498509131/10000000000 : ℝ)|=(4498509131/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2109571677/5000000000 : ℝ)|^4195 ≤ (31930025293899/100000000000000 : ℝ)^3171
        have hw : |(2109571677/5000000000 : ℝ)|=(2109571677/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1197_s4 (p A d : ℝ) (hA : A ≤ 3) (hpa : (8389/2048 : ℝ) ≤ p) (hpb : p ≤ (4195/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (150547951/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (1843/12500 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (1349/12500 : ℝ)*pair X i i ≤ pair X i h) :
    (2819/25000 : ℝ)*pair X 0 0 ≤ pair X 0 1 ∧ pair X 0 1 ≤ (7117/50000 : ℝ)*pair X 0 0 := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (1843/12500 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (1349/12500 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (1843/12500 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (1349/12500 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (1843/12500 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (1349/12500 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (1843/12500 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (1349/12500 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (1843/12500 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (1349/12500 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (1843/12500 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (1349/12500 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hlower 2 1 (by decide)
  have fm0 := f.main 0
  simp only [pair0,pair1,pair2,Pi.add_apply] at fm0
  have fx01 := abs_le.mp (f.maximal 0 1)
  simp only [pair0,pair1,pair2,Pi.add_apply] at fx01
  have fx02 := abs_le.mp (f.maximal 0 2)
  simp only [pair0,pair1,pair2,Pi.add_apply] at fx02
  have fm1 := f.main 1
  simp only [pair0,pair1,pair2,Pi.add_apply] at fm1
  have fx10 := abs_le.mp (f.maximal 1 0)
  simp only [pair0,pair1,pair2,Pi.add_apply] at fx10
  have fx12 := abs_le.mp (f.maximal 1 2)
  simp only [pair0,pair1,pair2,Pi.add_apply] at fx12
  have fm2 := f.main 2
  simp only [pair0,pair1,pair2,Pi.add_apply] at fm2
  have fx20 := abs_le.mp (f.maximal 2 0)
  simp only [pair0,pair1,pair2,Pi.add_apply] at fx20
  have fx21 := abs_le.mp (f.maximal 2 1)
  simp only [pair0,pair1,pair2,Pi.add_apply] at fx21
  have base19 : ((1 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    linarith only [(f.coord 1 2).2]
  have base23 : ((1 : ℝ)*X 2 1+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    linarith only [(f.coord 2 1).2]
  have base65 : ((1 : ℝ)*X 0 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 0).2]
  have base66 : ((-1 : ℝ)*X 0 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 0).1]
  have base67 : ((1 : ℝ)*X 0 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 1).2]
  have base68 : ((-1 : ℝ)*X 0 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 1).1]
  have base69 : ((1 : ℝ)*X 0 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 2).2]
  have base70 : ((-1 : ℝ)*X 0 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 2).1]
  have base71 : ((1 : ℝ)*X 1 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 0).2]
  have base72 : ((-1 : ℝ)*X 1 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 0).1]
  have base73 : ((1 : ℝ)*X 1 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 1).2]
  have base74 : ((-1 : ℝ)*X 1 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 1).1]
  have base75 : ((1 : ℝ)*X 1 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 2).2]
  have base76 : ((-1 : ℝ)*X 1 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 2).1]
  have base77 : ((1 : ℝ)*X 2 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 0).2]
  have base78 : ((-1 : ℝ)*X 2 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 0).1]
  have base79 : ((1 : ℝ)*X 2 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 1).2]
  have base80 : ((-1 : ℝ)*X 2 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 1).1]
  have base81 : ((1 : ℝ)*X 2 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 2).2]
  have base82 : ((-1 : ℝ)*X 2 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 2).1]
  have base83 : ((1 : ℝ)*N 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 0).2]
  have base84 : ((-1 : ℝ)*N 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 0).1]
  have base85 : ((1 : ℝ)*N 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 1).2]
  have base86 : ((-1 : ℝ)*N 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 1).1]
  have base87 : ((1 : ℝ)*N 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 2).2]
  have base88 : ((-1 : ℝ)*N 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 2).1]
  have base89 : ((1 : ℝ)*P 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 0).2]
  have base90 : ((-1 : ℝ)*P 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 0).1]
  have base91 : ((1 : ℝ)*P 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 1).2]
  have base92 : ((-1 : ℝ)*P 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 1).1]
  have base93 : ((1 : ℝ)*P 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 2).2]
  have base94 : ((-1 : ℝ)*P 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 2).1]
  have base95 : ((1 : ℝ)*T) ≤ (3 : ℝ) := by
    linarith only [bounds.2.2.2.2]
  have base96 : ((-1 : ℝ)*T) ≤ (3 : ℝ) := by
    linarith only [bounds.2.2.2.1]
  have hpowlo : (1349/12500 : ℝ) ^ (8389/2048 : ℝ) ≤ (10949655668961353/100000000000000000000 : ℝ) := by
    have hpowers : (1349/12500 : ℝ)^8389 ≤ (10949655668961353/100000000000000000000 : ℝ)^2048 := by
      have hnat : (1349 : ℕ)^8389*100000000000000000000^2048 ≤ 10949655668961353^2048*12500^8389 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1349 12500 10949655668961353 100000000000000000000 8389 2048 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (1349/12500 : ℝ)) (X := (10949655668961353/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 8389 2048 (by norm_num) hpowers
    exact h
  have hpowhi : (1843/12500 : ℝ) ^ (8389/2048 : ℝ) ≤ (9827187361428139/25000000000000000000 : ℝ) := by
    have hpowers : (1843/12500 : ℝ)^8389 ≤ (9827187361428139/25000000000000000000 : ℝ)^2048 := by
      have hnat : (1843 : ℕ)^8389*25000000000000000000^2048 ≤ 9827187361428139^2048*12500^8389 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1843 12500 9827187361428139 25000000000000000000 8389 2048 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (1843/12500 : ℝ)) (X := (9827187361428139/25000000000000000000 : ℝ)) (by norm_num) (by norm_num) 8389 2048 (by norm_num) hpowers
    exact h
  have hcorner00 : (50010949655668961353/50000000000000000000 : ℝ) ≤ (10000534581929811/10000000000000000 : ℝ) ^ (8389/2048 : ℝ) := by
    have hpowers : (50010949655668961353/50000000000000000000 : ℝ)^2048 ≤ (10000534581929811/10000000000000000 : ℝ)^8389 := by
      have hnat : (50010949655668961353 : ℕ)^2048*10000000000000000^8389 ≤ 10000534581929811^8389*50000000000000000000^2048 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50010949655668961353 50000000000000000000 10000534581929811 10000000000000000 2048 8389 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10000534581929811/10000000000000000 : ℝ)) (X := (50010949655668961353/50000000000000000000 : ℝ)) (by norm_num) 8389 2048 (by norm_num) hpowers
    exact h
  have hcorner10 : (100050258405114673909/100000000000000000000 : ℝ) ≤ (10001226721523501/10000000000000000 : ℝ) ^ (8389/2048 : ℝ) := by
    have hpowers : (100050258405114673909/100000000000000000000 : ℝ)^2048 ≤ (10001226721523501/10000000000000000 : ℝ)^8389 := by
      have hnat : (100050258405114673909 : ℕ)^2048*10000000000000000^8389 ≤ 10001226721523501^8389*100000000000000000000^2048 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        100050258405114673909 100000000000000000000 10001226721523501 10000000000000000 2048 8389 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10001226721523501/10000000000000000 : ℝ)) (X := (100050258405114673909/100000000000000000000 : ℝ)) (by norm_num) 8389 2048 (by norm_num) hpowers
    exact h
  have hcorner11 : (12509827187361428139/12500000000000000000 : ℝ) ≤ (10001918861117191/10000000000000000 : ℝ) ^ (8389/2048 : ℝ) := by
    have hpowers : (12509827187361428139/12500000000000000000 : ℝ)^2048 ≤ (10001918861117191/10000000000000000 : ℝ)^8389 := by
      have hnat : (12509827187361428139 : ℕ)^2048*10000000000000000^8389 ≤ 10001918861117191^8389*12500000000000000000^2048 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        12509827187361428139 12500000000000000000 10001918861117191 10000000000000000 2048 8389 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10001918861117191/10000000000000000 : ℝ)) (X := (12509827187361428139/12500000000000000000 : ℝ)) (by norm_num) 8389 2048 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(10949655668961353/100000000000000000000 : ℝ) ≤ ((129957807653935553/130000000000000000 : ℝ)+2*(69213959369/39520000000000 : ℝ)*(1349/12500 : ℝ))^(8389/2048 : ℝ) := by
    rw [show (129957807653935553/130000000000000000 : ℝ)+2*(69213959369/39520000000000 : ℝ)*(1349/12500 : ℝ)=(10000534581929811/10000000000000000 : ℝ) by norm_num, show 1+2*(10949655668961353/100000000000000000000 : ℝ)=(50010949655668961353/50000000000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(9827187361428139/25000000000000000000 : ℝ)+(10949655668961353/100000000000000000000 : ℝ) ≤ ((129957807653935553/130000000000000000 : ℝ)+(69213959369/39520000000000 : ℝ)*((1843/12500 : ℝ)+(1349/12500 : ℝ)))^(8389/2048 : ℝ) := by
    rw [show (129957807653935553/130000000000000000 : ℝ)+(69213959369/39520000000000 : ℝ)*((1843/12500 : ℝ)+(1349/12500 : ℝ))=(10001226721523501/10000000000000000 : ℝ) by norm_num, show 1+(9827187361428139/25000000000000000000 : ℝ)+(10949655668961353/100000000000000000000 : ℝ)=(100050258405114673909/100000000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(9827187361428139/25000000000000000000 : ℝ) ≤ ((129957807653935553/130000000000000000 : ℝ)+2*(69213959369/39520000000000 : ℝ)*(1843/12500 : ℝ))^(8389/2048 : ℝ) := by
    rw [show (129957807653935553/130000000000000000 : ℝ)+2*(69213959369/39520000000000 : ℝ)*(1843/12500 : ℝ)=(10001918861117191/10000000000000000 : ℝ) by norm_num, show 1+2*(9827187361428139/25000000000000000000 : ℝ)=(12509827187361428139/12500000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (129957807653935553/130000000000000000 : ℝ)*(X 1 0+X 2 0)+(69213959369/39520000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (8389/2048 : ℝ)) (lo := (1349/12500 : ℝ)) (hi := (1843/12500 : ℝ)) (c := (129957807653935553/130000000000000000 : ℝ)) (alpha := (69213959369/39520000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (129957807653935553/130000000000000000 : ℝ)*(X 0 1+X 2 1)+(69213959369/39520000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (8389/2048 : ℝ)) (lo := (1349/12500 : ℝ)) (hi := (1843/12500 : ℝ)) (c := (129957807653935553/130000000000000000 : ℝ)) (alpha := (69213959369/39520000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (129957807653935553/130000000000000000 : ℝ)*(X 0 2+X 1 2)+(69213959369/39520000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (8389/2048 : ℝ)) (lo := (1349/12500 : ℝ)) (hi := (1843/12500 : ℝ)) (c := (129957807653935553/130000000000000000 : ℝ)) (alpha := (69213959369/39520000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-267525831/1250000000 : ℝ)*X 0 0+(5399375201/10000000000 : ℝ)*X 0 1+(65745863/125000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1197_s4_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((5346382087/10000000000 : ℝ)*X 1 0+(-1105582733/5000000000 : ℝ)*X 1 1+(5259669203/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1197_s4_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((5346382143/10000000000 : ℝ)*X 2 0+(5259669047/10000000000 : ℝ)*X 2 1+(-2211165599/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1197_s4_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((2178300287/5000000000 : ℝ)*X 0 0+(4218353311/10000000000 : ℝ)*X 0 1+(4499296181/10000000000 : ℝ)*X 0 2+(2178300287/5000000000 : ℝ)*X 1 0+(4218353311/10000000000 : ℝ)*X 1 1+(4499296181/10000000000 : ℝ)*X 1 2+(2178300287/5000000000 : ℝ)*X 2 0+(4218353311/10000000000 : ℝ)*X 2 1+(4499296181/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1197_s4_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-2140213149/10000000000 : ℝ)*X 0 0+(82188447/156250000 : ℝ)*X 0 1+(2699491051/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1197_s4_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((5310847847/10000000000 : ℝ)*X 1 0+(-2071852931/10000000000 : ℝ)*X 1 1+(5398981877/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1197_s4_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((531084769/1000000000 : ℝ)*X 2 0+(5398982229/10000000000 : ℝ)*X 2 1+(-258981583/1250000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1197_s4_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((4356613953/10000000000 : ℝ)*X 0 0+(4498509131/10000000000 : ℝ)*X 0 1+(2109571677/5000000000 : ℝ)*X 0 2+(4356613953/10000000000 : ℝ)*X 1 0+(4498509131/10000000000 : ℝ)*X 1 1+(2109571677/5000000000 : ℝ)*X 1 2+(4356613953/10000000000 : ℝ)*X 2 0+(4498509131/10000000000 : ℝ)*X 2 1+(2109571677/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1197_s4_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  simp only [pair0,Pi.add_apply]
  constructor
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (5600472625329525812421627/1929687500000000000000000000000 : ℝ) := by norm_num
    linear_combination (988707053/100000000000000 : ℝ)*(base19) + (1034559919/100000000000000 : ℝ)*(base23) + (3607737/25000000000000 : ℝ)*(upper2) + (202559727/100000000000000 : ℝ)*(upper3) + (3000073/10000000000000 : ℝ)*(upper4) + (334919093462399/6250000000000 : ℝ)*(major0) + (334919093462399/6250000000000 : ℝ)*(major1) + (334919093462399/6250000000000 : ℝ)*(major2) + (3578957922631571/50000000000000 : ℝ)*(sp0) + (7157942333850271/100000000000000 : ℝ)*(sp1) + (1431588457599481/20000000000000 : ℝ)*(sp2) + (3559452918523993/100000000000000 : ℝ)*(sp3) + (13738647091/50000000000000 : ℝ)*(sp4) + (7326486567/50000000000000 : ℝ)*(sp7) + (1779733785748563/50000000000000 : ℝ)*(f.failure) + (1789485830639331/25000000000000 : ℝ)*(f.sum) + (289158468903/61750000000000000000000000 : ℝ)*base65 + (12584475038766439/1187500000000000000000000000000 : ℝ)*base68 + (14915032658891439/1187500000000000000000000000000 : ℝ)*base70 + (7141675646608561/1187500000000000000000000000000 : ℝ)*base71 + (167404956403/49400000000000000000000000 : ℝ)*base74 + (10348679259578939/1187500000000000000000000000000 : ℝ)*base76 + (823888317266439/1187500000000000000000000000000 : ℝ)*base78 + (9372167407703939/1187500000000000000000000000000 : ℝ)*base80 + (291378476579/61750000000000000000000000 : ℝ)*base82 + (39155587/5000000000000000000000 : ℝ)*base90 + (39155587/5000000000000000000000 : ℝ)*base92 + (39155587/5000000000000000000000 : ℝ)*base94 + (1/100000000000000 : ℝ)*base95 + hcertificate_margin
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (158408989521987421491/79040000000000000000000000 : ℝ) := by norm_num
    linear_combination (226201447/50000000000000 : ℝ)*(base19) + (17469347/10000000000000 : ℝ)*(base23) + (58232889/100000000000000 : ℝ)*(lower2) + (23094657/50000000000000 : ℝ)*(upper3) + (70160103/50000000000000 : ℝ)*(upper5) + (5388928919131411/100000000000000 : ℝ)*(major0) + (5388928919131411/100000000000000 : ℝ)*(major1) + (5388928919131411/100000000000000 : ℝ)*(major2) + (6686236299/100000000000000 : ℝ)*(sp2) + (533009733/12500000000000 : ℝ)*(sp3) + (143966291743047/2000000000000 : ℝ)*(sp4) + (7198314134749457/100000000000000 : ℝ)*(sp5) + (7198307726222581/100000000000000 : ℝ)*(sp6) + (3579538920227189/100000000000000 : ℝ)*(sp7) + (3579543184305053/100000000000000 : ℝ)*(f.failure) + (143966291743047/2000000000000 : ℝ)*(f.sum) + (11433317080669/1976000000000000000000000000 : ℝ)*base66 + (247959295124987529/19000000000000000000000000000000 : ℝ)*base67 + (132765169688012471/19000000000000000000000000000000 : ℝ)*base70 + (176678010386012471/19000000000000000000000000000000 : ℝ)*base72 + (2278212864437/1976000000000000000000000000 : ℝ)*base74 + (84910840379012471/19000000000000000000000000000000 : ℝ)*base76 + (51534265821987529/19000000000000000000000000000000 : ℝ)*base77 + (328404890386987529/19000000000000000000000000000000 : ℝ)*base79 + (15210230640621/1976000000000000000000000000 : ℝ)*base82 + (1/100000000000000 : ℝ)*base85 + (11903597/10000000000000000000000 : ℝ)*base90 + (11903597/10000000000000000000000 : ℝ)*base92 + (11903597/10000000000000000000000 : ℝ)*base94 + hcertificate_margin
theorem rectangle_w1197_s4 (p A d : ℝ) (hA : A ≤ 3) (hpa : (8389/2048 : ℝ) ≤ p) (hpb : p ≤ (4195/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (150547951/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (1843/12500 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (1349/12500 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (2819/25000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (7117/50000 : ℝ)*pair X i i := by
  exact frame_interval_of_base (base_rectangle_w1197_s4 p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 40000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle HlawkaSchatten.DiagonalCutoff6
theorem support_rectangle_w1197_s5_0 (p : ℝ) (hpa : (8389/2048 : ℝ) ≤ p) (hpb : p ≤ (4195/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-133795757/625000000 : ℝ)*x 0 + (1078700711/2000000000 : ℝ)*x 1 + (329074723/625000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (133795757/625000000 : ℝ)^4195 ≤ (813323200283/6250000000000 : ℝ)^3171 := by
    have hnat : (133795757 : ℕ)^4195*6250000000000^3171 ≤ 813323200283^3171*625000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      133795757 625000000 813323200283 6250000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1078700711/2000000000 : ℝ)^4195 ≤ (44186031121469/100000000000000 : ℝ)^3171 := by
    have hnat : (1078700711 : ℕ)^4195*100000000000000^3171 ≤ 44186031121469^3171*2000000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1078700711 2000000000 44186031121469 100000000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (329074723/625000000 : ℝ)^4195 ≤ (5350099707531/12500000000000 : ℝ)^3171 := by
    have hnat : (329074723 : ℕ)^4195*12500000000000^3171 ≤ 5350099707531^3171*625000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      329074723 625000000 5350099707531 12500000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4195/1024 : ℝ)) 4195 3171 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-133795757/625000000 : ℝ), (1078700711/2000000000 : ℝ), (329074723/625000000 : ℝ)] ![(813323200283/6250000000000 : ℝ), (44186031121469/100000000000000 : ℝ), (5350099707531/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-133795757/625000000 : ℝ)|^4195 ≤ (813323200283/6250000000000 : ℝ)^3171
        have hw : |(-133795757/625000000 : ℝ)|=(133795757/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1078700711/2000000000 : ℝ)|^4195 ≤ (44186031121469/100000000000000 : ℝ)^3171
        have hw : |(1078700711/2000000000 : ℝ)|=(1078700711/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(329074723/625000000 : ℝ)|^4195 ≤ (5350099707531/12500000000000 : ℝ)^3171
        have hw : |(329074723/625000000 : ℝ)|=(329074723/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1197_s5_1 (p : ℝ) (hpa : (8389/2048 : ℝ) ≤ p) (hpb : p ≤ (4195/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (2672451179/5000000000 : ℝ)*x 0 + (-137863691/625000000 : ℝ)*x 1 + (1053039119/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2672451179/5000000000 : ℝ)^4195 ≤ (8527355189/19531250000 : ℝ)^3171 := by
    have hnat : (2672451179 : ℕ)^4195*19531250000^3171 ≤ 8527355189^3171*5000000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2672451179 5000000000 8527355189 19531250000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (137863691/625000000 : ℝ)^4195 ≤ (3384785867207/25000000000000 : ℝ)^3171 := by
    have hnat : (137863691 : ℕ)^4195*25000000000000^3171 ≤ 3384785867207^3171*625000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      137863691 625000000 3384785867207 25000000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1053039119/2000000000 : ℝ)^4195 ≤ (2675049871913/6250000000000 : ℝ)^3171 := by
    have hnat : (1053039119 : ℕ)^4195*6250000000000^3171 ≤ 2675049871913^3171*2000000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1053039119 2000000000 2675049871913 6250000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4195/1024 : ℝ)) 4195 3171 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2672451179/5000000000 : ℝ), (-137863691/625000000 : ℝ), (1053039119/2000000000 : ℝ)] ![(8527355189/19531250000 : ℝ), (3384785867207/25000000000000 : ℝ), (2675049871913/6250000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2672451179/5000000000 : ℝ)|^4195 ≤ (8527355189/19531250000 : ℝ)^3171
        have hw : |(2672451179/5000000000 : ℝ)|=(2672451179/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-137863691/625000000 : ℝ)|^4195 ≤ (3384785867207/25000000000000 : ℝ)^3171
        have hw : |(-137863691/625000000 : ℝ)|=(137863691/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1053039119/2000000000 : ℝ)|^4195 ≤ (2675049871913/6250000000000 : ℝ)^3171
        have hw : |(1053039119/2000000000 : ℝ)|=(1053039119/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1197_s5_2 (p : ℝ) (hpa : (8389/2048 : ℝ) ≤ p) (hpb : p ≤ (4195/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5344902279/10000000000 : ℝ)*x 0 + (5265195661/10000000000 : ℝ)*x 1 + (-34465923/156250000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5344902279/10000000000 : ℝ)^4195 ≤ (5457507214247/12500000000000 : ℝ)^3171 := by
    have hnat : (5344902279 : ℕ)^4195*12500000000000^3171 ≤ 5457507214247^3171*10000000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5344902279 10000000000 5457507214247 12500000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5265195661/10000000000 : ℝ)^4195 ≤ (42800798660377/100000000000000 : ℝ)^3171 := by
    have hnat : (5265195661 : ℕ)^4195*100000000000000^3171 ≤ 42800798660377^3171*10000000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5265195661 10000000000 42800798660377 100000000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (34465923/156250000 : ℝ)^4195 ≤ (13539143598749/100000000000000 : ℝ)^3171 := by
    have hnat : (34465923 : ℕ)^4195*100000000000000^3171 ≤ 13539143598749^3171*156250000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      34465923 156250000 13539143598749 100000000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4195/1024 : ℝ)) 4195 3171 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5344902279/10000000000 : ℝ), (5265195661/10000000000 : ℝ), (-34465923/156250000 : ℝ)] ![(5457507214247/12500000000000 : ℝ), (42800798660377/100000000000000 : ℝ), (13539143598749/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5344902279/10000000000 : ℝ)|^4195 ≤ (5457507214247/12500000000000 : ℝ)^3171
        have hw : |(5344902279/10000000000 : ℝ)|=(5344902279/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5265195661/10000000000 : ℝ)|^4195 ≤ (42800798660377/100000000000000 : ℝ)^3171
        have hw : |(5265195661/10000000000 : ℝ)|=(5265195661/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-34465923/156250000 : ℝ)|^4195 ≤ (13539143598749/100000000000000 : ℝ)^3171
        have hw : |(-34465923/156250000 : ℝ)|=(34465923/156250000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1197_s5_3 (p : ℝ) (hpa : (8389/2048 : ℝ) ≤ p) (hpb : p ≤ (4195/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (2178454393/5000000000 : ℝ)*x 0 + (1057443531/2500000000 : ℝ)*x 1 + (4487796043/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2178454393/5000000000 : ℝ)^4195 ≤ (33316519516329/100000000000000 : ℝ)^3171 := by
    have hnat : (2178454393 : ℕ)^4195*100000000000000^3171 ≤ 33316519516329^3171*5000000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2178454393 5000000000 33316519516329 100000000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1057443531/2500000000 : ℝ)^4195 ≤ (16018250677213/50000000000000 : ℝ)^3171 := by
    have hnat : (1057443531 : ℕ)^4195*50000000000000^3171 ≤ 16018250677213^3171*2500000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1057443531 2500000000 16018250677213 50000000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4487796043/10000000000 : ℝ)^4195 ≤ (17323489558561/50000000000000 : ℝ)^3171 := by
    have hnat : (4487796043 : ℕ)^4195*50000000000000^3171 ≤ 17323489558561^3171*10000000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4487796043 10000000000 17323489558561 50000000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4195/1024 : ℝ)) 4195 3171 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2178454393/5000000000 : ℝ), (1057443531/2500000000 : ℝ), (4487796043/10000000000 : ℝ)] ![(33316519516329/100000000000000 : ℝ), (16018250677213/50000000000000 : ℝ), (17323489558561/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2178454393/5000000000 : ℝ)|^4195 ≤ (33316519516329/100000000000000 : ℝ)^3171
        have hw : |(2178454393/5000000000 : ℝ)|=(2178454393/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1057443531/2500000000 : ℝ)|^4195 ≤ (16018250677213/50000000000000 : ℝ)^3171
        have hw : |(1057443531/2500000000 : ℝ)|=(1057443531/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4487796043/10000000000 : ℝ)|^4195 ≤ (17323489558561/50000000000000 : ℝ)^3171
        have hw : |(4487796043/10000000000 : ℝ)|=(4487796043/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1197_s5_4 (p : ℝ) (hpa : (8389/2048 : ℝ) ≤ p) (hpb : p ≤ (4195/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-428147387/2000000000 : ℝ)*x 0 + (2632763251/5000000000 : ℝ)*x 1 + (5393171599/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (428147387/2000000000 : ℝ)^4195 ≤ (3253302497609/25000000000000 : ℝ)^3171 := by
    have hnat : (428147387 : ℕ)^4195*25000000000000^3171 ≤ 3253302497609^3171*2000000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      428147387 2000000000 3253302497609 25000000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2632763251/5000000000 : ℝ)^4195 ≤ (1337636143299/3125000000000 : ℝ)^3171 := by
    have hnat : (2632763251 : ℕ)^4195*3125000000000^3171 ≤ 1337636143299^3171*5000000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2632763251 5000000000 1337636143299 3125000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5393171599/10000000000 : ℝ)^4195 ≤ (22091216706557/50000000000000 : ℝ)^3171 := by
    have hnat : (5393171599 : ℕ)^4195*50000000000000^3171 ≤ 22091216706557^3171*10000000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5393171599 10000000000 22091216706557 50000000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4195/1024 : ℝ)) 4195 3171 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-428147387/2000000000 : ℝ), (2632763251/5000000000 : ℝ), (5393171599/10000000000 : ℝ)] ![(3253302497609/25000000000000 : ℝ), (1337636143299/3125000000000 : ℝ), (22091216706557/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-428147387/2000000000 : ℝ)|^4195 ≤ (3253302497609/25000000000000 : ℝ)^3171
        have hw : |(-428147387/2000000000 : ℝ)|=(428147387/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2632763251/5000000000 : ℝ)|^4195 ≤ (1337636143299/3125000000000 : ℝ)^3171
        have hw : |(2632763251/5000000000 : ℝ)|=(2632763251/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5393171599/10000000000 : ℝ)|^4195 ≤ (22091216706557/50000000000000 : ℝ)^3171
        have hw : |(5393171599/10000000000 : ℝ)|=(5393171599/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1197_s5_5 (p : ℝ) (hpa : (8389/2048 : ℝ) ≤ p) (hpb : p ≤ (4195/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (21249067/40000000 : ℝ)*x 0 + (-2077842491/10000000000 : ℝ)*x 1 + (2696585611/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (21249067/40000000 : ℝ)^4195 ≤ (43307733939623/100000000000000 : ℝ)^3171 := by
    have hnat : (21249067 : ℕ)^4195*100000000000000^3171 ≤ 43307733939623^3171*40000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      21249067 40000000 43307733939623 100000000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2077842491/10000000000 : ℝ)^4195 ≤ (1250983671747/10000000000000 : ℝ)^3171 := by
    have hnat : (2077842491 : ℕ)^4195*10000000000000^3171 ≤ 1250983671747^3171*10000000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2077842491 10000000000 1250983671747 10000000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2696585611/5000000000 : ℝ)^4195 ≤ (1380700916477/3125000000000 : ℝ)^3171 := by
    have hnat : (2696585611 : ℕ)^4195*3125000000000^3171 ≤ 1380700916477^3171*5000000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2696585611 5000000000 1380700916477 3125000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4195/1024 : ℝ)) 4195 3171 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(21249067/40000000 : ℝ), (-2077842491/10000000000 : ℝ), (2696585611/5000000000 : ℝ)] ![(43307733939623/100000000000000 : ℝ), (1250983671747/10000000000000 : ℝ), (1380700916477/3125000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(21249067/40000000 : ℝ)|^4195 ≤ (43307733939623/100000000000000 : ℝ)^3171
        have hw : |(21249067/40000000 : ℝ)|=(21249067/40000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2077842491/10000000000 : ℝ)|^4195 ≤ (1250983671747/10000000000000 : ℝ)^3171
        have hw : |(-2077842491/10000000000 : ℝ)|=(2077842491/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2696585611/5000000000 : ℝ)|^4195 ≤ (1380700916477/3125000000000 : ℝ)^3171
        have hw : |(2696585611/5000000000 : ℝ)|=(2696585611/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1197_s5_6 (p : ℝ) (hpa : (8389/2048 : ℝ) ≤ p) (hpb : p ≤ (4195/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (1328066543/2500000000 : ℝ)*x 0 + (215726877/400000000 : ℝ)*x 1 + (-519460579/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1328066543/2500000000 : ℝ)^4195 ≤ (10826931926469/25000000000000 : ℝ)^3171 := by
    have hnat : (1328066543 : ℕ)^4195*25000000000000^3171 ≤ 10826931926469^3171*2500000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1328066543 2500000000 10826931926469 25000000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (215726877/400000000 : ℝ)^4195 ≤ (44182436946237/100000000000000 : ℝ)^3171 := by
    have hnat : (215726877 : ℕ)^4195*100000000000000^3171 ≤ 44182436946237^3171*400000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      215726877 400000000 44182436946237 100000000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (519460579/2500000000 : ℝ)^4195 ≤ (1250983532363/10000000000000 : ℝ)^3171 := by
    have hnat : (519460579 : ℕ)^4195*10000000000000^3171 ≤ 1250983532363^3171*2500000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      519460579 2500000000 1250983532363 10000000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4195/1024 : ℝ)) 4195 3171 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1328066543/2500000000 : ℝ), (215726877/400000000 : ℝ), (-519460579/2500000000 : ℝ)] ![(10826931926469/25000000000000 : ℝ), (44182436946237/100000000000000 : ℝ), (1250983532363/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1328066543/2500000000 : ℝ)|^4195 ≤ (10826931926469/25000000000000 : ℝ)^3171
        have hw : |(1328066543/2500000000 : ℝ)|=(1328066543/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(215726877/400000000 : ℝ)|^4195 ≤ (44182436946237/100000000000000 : ℝ)^3171
        have hw : |(215726877/400000000 : ℝ)|=(215726877/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-519460579/2500000000 : ℝ)|^4195 ≤ (1250983532363/10000000000000 : ℝ)^3171
        have hw : |(-519460579/2500000000 : ℝ)|=(519460579/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1197_s5_7 (p : ℝ) (hpa : (8389/2048 : ℝ) ≤ p) (hpb : p ≤ (4195/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (1089229811/2500000000 : ℝ)*x 0 + (4487131727/10000000000 : ℝ)*x 1 + (4230440673/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1089229811/2500000000 : ℝ)^4195 ≤ (33316625311461/100000000000000 : ℝ)^3171 := by
    have hnat : (1089229811 : ℕ)^4195*100000000000000^3171 ≤ 33316625311461^3171*2500000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1089229811 2500000000 33316625311461 100000000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4487131727/10000000000 : ℝ)^4195 ≤ (34640194391049/100000000000000 : ℝ)^3171 := by
    have hnat : (4487131727 : ℕ)^4195*100000000000000^3171 ≤ 34640194391049^3171*10000000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4487131727 10000000000 34640194391049 100000000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4230440673/10000000000 : ℝ)^4195 ≤ (32043180282393/100000000000000 : ℝ)^3171 := by
    have hnat : (4230440673 : ℕ)^4195*100000000000000^3171 ≤ 32043180282393^3171*10000000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4230440673 10000000000 32043180282393 100000000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4195/1024 : ℝ)) 4195 3171 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1089229811/2500000000 : ℝ), (4487131727/10000000000 : ℝ), (4230440673/10000000000 : ℝ)] ![(33316625311461/100000000000000 : ℝ), (34640194391049/100000000000000 : ℝ), (32043180282393/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1089229811/2500000000 : ℝ)|^4195 ≤ (33316625311461/100000000000000 : ℝ)^3171
        have hw : |(1089229811/2500000000 : ℝ)|=(1089229811/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4487131727/10000000000 : ℝ)|^4195 ≤ (34640194391049/100000000000000 : ℝ)^3171
        have hw : |(4487131727/10000000000 : ℝ)|=(4487131727/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4230440673/10000000000 : ℝ)|^4195 ≤ (32043180282393/100000000000000 : ℝ)^3171
        have hw : |(4230440673/10000000000 : ℝ)|=(4230440673/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1197_s5_8 (p : ℝ) (hpa : (8389/2048 : ℝ) ≤ p) (hpb : p ≤ (4195/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-17616933/2000000000 : ℝ)*x 0 + (5674601171/10000000000 : ℝ)*x 1 + (768594281/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (17616933/2000000000 : ℝ)^4195 ≤ (95548553327/50000000000000 : ℝ)^3171 := by
    have hnat : (17616933 : ℕ)^4195*50000000000000^3171 ≤ 95548553327^3171*2000000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      17616933 2000000000 95548553327 50000000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5674601171/10000000000 : ℝ)^4195 ≤ (23628956567171/50000000000000 : ℝ)^3171 := by
    have hnat : (5674601171 : ℕ)^4195*50000000000000^3171 ≤ 23628956567171^3171*10000000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5674601171 10000000000 23628956567171 50000000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (768594281/1250000000 : ℝ)^4195 ≤ (13137747437859/25000000000000 : ℝ)^3171 := by
    have hnat : (768594281 : ℕ)^4195*25000000000000^3171 ≤ 13137747437859^3171*1250000000^4195 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      768594281 1250000000 13137747437859 25000000000000 4195 3171 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4195/1024 : ℝ)) 4195 3171 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-17616933/2000000000 : ℝ), (5674601171/10000000000 : ℝ), (768594281/1250000000 : ℝ)] ![(95548553327/50000000000000 : ℝ), (23628956567171/50000000000000 : ℝ), (13137747437859/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-17616933/2000000000 : ℝ)|^4195 ≤ (95548553327/50000000000000 : ℝ)^3171
        have hw : |(-17616933/2000000000 : ℝ)|=(17616933/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5674601171/10000000000 : ℝ)|^4195 ≤ (23628956567171/50000000000000 : ℝ)^3171
        have hw : |(5674601171/10000000000 : ℝ)|=(5674601171/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(768594281/1250000000 : ℝ)|^4195 ≤ (13137747437859/25000000000000 : ℝ)^3171
        have hw : |(768594281/1250000000 : ℝ)|=(768594281/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1197_s5 (p A d : ℝ) (hA : A ≤ 3) (hpa : (8389/2048 : ℝ) ≤ p) (hpb : p ≤ (4195/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (150547951/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (7117/50000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (2819/25000 : ℝ)*pair X i i ≤ pair X i h) :
    (11393/100000 : ℝ)*pair X 0 0 ≤ pair X 0 1 ∧ pair X 0 1 ≤ (14111/100000 : ℝ)*pair X 0 0 := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (7117/50000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (2819/25000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (7117/50000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (2819/25000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (7117/50000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (2819/25000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (7117/50000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (2819/25000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (7117/50000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (2819/25000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (7117/50000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (2819/25000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hlower 2 1 (by decide)
  have fm0 := f.main 0
  simp only [pair0,pair1,pair2,Pi.add_apply] at fm0
  have fx01 := abs_le.mp (f.maximal 0 1)
  simp only [pair0,pair1,pair2,Pi.add_apply] at fx01
  have fx02 := abs_le.mp (f.maximal 0 2)
  simp only [pair0,pair1,pair2,Pi.add_apply] at fx02
  have fm1 := f.main 1
  simp only [pair0,pair1,pair2,Pi.add_apply] at fm1
  have fx10 := abs_le.mp (f.maximal 1 0)
  simp only [pair0,pair1,pair2,Pi.add_apply] at fx10
  have fx12 := abs_le.mp (f.maximal 1 2)
  simp only [pair0,pair1,pair2,Pi.add_apply] at fx12
  have fm2 := f.main 2
  simp only [pair0,pair1,pair2,Pi.add_apply] at fm2
  have fx20 := abs_le.mp (f.maximal 2 0)
  simp only [pair0,pair1,pair2,Pi.add_apply] at fx20
  have fx21 := abs_le.mp (f.maximal 2 1)
  simp only [pair0,pair1,pair2,Pi.add_apply] at fx21
  have base65 : ((1 : ℝ)*X 0 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 0).2]
  have base66 : ((-1 : ℝ)*X 0 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 0).1]
  have base67 : ((1 : ℝ)*X 0 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 1).2]
  have base68 : ((-1 : ℝ)*X 0 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 1).1]
  have base69 : ((1 : ℝ)*X 0 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 2).2]
  have base70 : ((-1 : ℝ)*X 0 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 2).1]
  have base71 : ((1 : ℝ)*X 1 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 0).2]
  have base72 : ((-1 : ℝ)*X 1 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 0).1]
  have base73 : ((1 : ℝ)*X 1 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 1).2]
  have base74 : ((-1 : ℝ)*X 1 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 1).1]
  have base75 : ((1 : ℝ)*X 1 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 2).2]
  have base76 : ((-1 : ℝ)*X 1 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 2).1]
  have base77 : ((1 : ℝ)*X 2 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 0).2]
  have base78 : ((-1 : ℝ)*X 2 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 0).1]
  have base79 : ((1 : ℝ)*X 2 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 1).2]
  have base80 : ((-1 : ℝ)*X 2 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 1).1]
  have base81 : ((1 : ℝ)*X 2 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 2).2]
  have base82 : ((-1 : ℝ)*X 2 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 2).1]
  have base83 : ((1 : ℝ)*N 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 0).2]
  have base84 : ((-1 : ℝ)*N 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 0).1]
  have base85 : ((1 : ℝ)*N 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 1).2]
  have base86 : ((-1 : ℝ)*N 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 1).1]
  have base87 : ((1 : ℝ)*N 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 2).2]
  have base88 : ((-1 : ℝ)*N 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 2).1]
  have base89 : ((1 : ℝ)*P 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 0).2]
  have base90 : ((-1 : ℝ)*P 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 0).1]
  have base91 : ((1 : ℝ)*P 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 1).2]
  have base92 : ((-1 : ℝ)*P 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 1).1]
  have base93 : ((1 : ℝ)*P 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 2).2]
  have base94 : ((-1 : ℝ)*P 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 2).1]
  have base95 : ((1 : ℝ)*T) ≤ (3 : ℝ) := by
    linarith only [bounds.2.2.2.2]
  have base96 : ((-1 : ℝ)*T) ≤ (3 : ℝ) := by
    linarith only [bounds.2.2.2.1]
  have hpowlo : (2819/25000 : ℝ) ^ (8389/2048 : ℝ) ≤ (6552631362620889/50000000000000000000 : ℝ) := by
    have hpowers : (2819/25000 : ℝ)^8389 ≤ (6552631362620889/50000000000000000000 : ℝ)^2048 := by
      have hnat : (2819 : ℕ)^8389*50000000000000000000^2048 ≤ 6552631362620889^2048*25000^8389 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2819 25000 6552631362620889 50000000000000000000 8389 2048 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (2819/25000 : ℝ)) (X := (6552631362620889/50000000000000000000 : ℝ)) (by norm_num) (by norm_num) 8389 2048 (by norm_num) hpowers
    exact h
  have hpowhi : (7117/50000 : ℝ) ^ (8389/2048 : ℝ) ≤ (1701512641610813/5000000000000000000 : ℝ) := by
    have hpowers : (7117/50000 : ℝ)^8389 ≤ (1701512641610813/5000000000000000000 : ℝ)^2048 := by
      have hnat : (7117 : ℕ)^8389*5000000000000000000^2048 ≤ 1701512641610813^2048*50000^8389 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        7117 50000 1701512641610813 5000000000000000000 8389 2048 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (7117/50000 : ℝ)) (X := (1701512641610813/5000000000000000000 : ℝ)) (by norm_num) (by norm_num) 8389 2048 (by norm_num) hpowers
    exact h
  have hcorner00 : (25006552631362620889/25000000000000000000 : ℝ) ≤ (10000639812129487/10000000000000000 : ℝ) ^ (8389/2048 : ℝ) := by
    have hpowers : (25006552631362620889/25000000000000000000 : ℝ)^2048 ≤ (10000639812129487/10000000000000000 : ℝ)^8389 := by
      have hnat : (25006552631362620889 : ℕ)^2048*10000000000000000^8389 ≤ 10000639812129487^8389*25000000000000000000^2048 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        25006552631362620889 25000000000000000000 10000639812129487 10000000000000000 2048 8389 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10000639812129487/10000000000000000 : ℝ)) (X := (25006552631362620889/25000000000000000000 : ℝ)) (by norm_num) 8389 2048 (by norm_num) hpowers
    exact h
  have hcorner10 : (50023567757778729019/50000000000000000000 : ℝ) ≤ (10001150510715783/10000000000000000 : ℝ) ^ (8389/2048 : ℝ) := by
    have hpowers : (50023567757778729019/50000000000000000000 : ℝ)^2048 ≤ (10001150510715783/10000000000000000 : ℝ)^8389 := by
      have hnat : (50023567757778729019 : ℕ)^2048*10000000000000000^8389 ≤ 10001150510715783^8389*50000000000000000000^2048 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50023567757778729019 50000000000000000000 10001150510715783 10000000000000000 2048 8389 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10001150510715783/10000000000000000 : ℝ)) (X := (50023567757778729019/50000000000000000000 : ℝ)) (by norm_num) 8389 2048 (by norm_num) hpowers
    exact h
  have hcorner11 : (2501701512641610813/2500000000000000000 : ℝ) ≤ (10001661209302079/10000000000000000 : ℝ) ^ (8389/2048 : ℝ) := by
    have hpowers : (2501701512641610813/2500000000000000000 : ℝ)^2048 ≤ (10001661209302079/10000000000000000 : ℝ)^8389 := by
      have hnat : (2501701512641610813 : ℕ)^2048*10000000000000000^8389 ≤ 10001661209302079^8389*2500000000000000000^2048 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2501701512641610813 2500000000000000000 10001661209302079 10000000000000000 2048 8389 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10001661209302079/10000000000000000 : ℝ)) (X := (2501701512641610813/2500000000000000000 : ℝ)) (by norm_num) 8389 2048 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(6552631362620889/50000000000000000000 : ℝ) ≤ ((14785187644880437577/14790000000000000000 : ℝ)+2*(63837323287/36975000000000 : ℝ)*(2819/25000 : ℝ))^(8389/2048 : ℝ) := by
    rw [show (14785187644880437577/14790000000000000000 : ℝ)+2*(63837323287/36975000000000 : ℝ)*(2819/25000 : ℝ)=(10000639812129487/10000000000000000 : ℝ) by norm_num, show 1+2*(6552631362620889/50000000000000000000 : ℝ)=(25006552631362620889/25000000000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(1701512641610813/5000000000000000000 : ℝ)+(6552631362620889/50000000000000000000 : ℝ) ≤ ((14785187644880437577/14790000000000000000 : ℝ)+(63837323287/36975000000000 : ℝ)*((7117/50000 : ℝ)+(2819/25000 : ℝ)))^(8389/2048 : ℝ) := by
    rw [show (14785187644880437577/14790000000000000000 : ℝ)+(63837323287/36975000000000 : ℝ)*((7117/50000 : ℝ)+(2819/25000 : ℝ))=(10001150510715783/10000000000000000 : ℝ) by norm_num, show 1+(1701512641610813/5000000000000000000 : ℝ)+(6552631362620889/50000000000000000000 : ℝ)=(50023567757778729019/50000000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(1701512641610813/5000000000000000000 : ℝ) ≤ ((14785187644880437577/14790000000000000000 : ℝ)+2*(63837323287/36975000000000 : ℝ)*(7117/50000 : ℝ))^(8389/2048 : ℝ) := by
    rw [show (14785187644880437577/14790000000000000000 : ℝ)+2*(63837323287/36975000000000 : ℝ)*(7117/50000 : ℝ)=(10001661209302079/10000000000000000 : ℝ) by norm_num, show 1+2*(1701512641610813/5000000000000000000 : ℝ)=(2501701512641610813/2500000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (14785187644880437577/14790000000000000000 : ℝ)*(X 1 0+X 2 0)+(63837323287/36975000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (8389/2048 : ℝ)) (lo := (2819/25000 : ℝ)) (hi := (7117/50000 : ℝ)) (c := (14785187644880437577/14790000000000000000 : ℝ)) (alpha := (63837323287/36975000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (14785187644880437577/14790000000000000000 : ℝ)*(X 0 1+X 2 1)+(63837323287/36975000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (8389/2048 : ℝ)) (lo := (2819/25000 : ℝ)) (hi := (7117/50000 : ℝ)) (c := (14785187644880437577/14790000000000000000 : ℝ)) (alpha := (63837323287/36975000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (14785187644880437577/14790000000000000000 : ℝ)*(X 0 2+X 1 2)+(63837323287/36975000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (8389/2048 : ℝ)) (lo := (2819/25000 : ℝ)) (hi := (7117/50000 : ℝ)) (c := (14785187644880437577/14790000000000000000 : ℝ)) (alpha := (63837323287/36975000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-133795757/625000000 : ℝ)*X 0 0+(1078700711/2000000000 : ℝ)*X 0 1+(329074723/625000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1197_s5_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((2672451179/5000000000 : ℝ)*X 1 0+(-137863691/625000000 : ℝ)*X 1 1+(1053039119/2000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1197_s5_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((5344902279/10000000000 : ℝ)*X 2 0+(5265195661/10000000000 : ℝ)*X 2 1+(-34465923/156250000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1197_s5_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((2178454393/5000000000 : ℝ)*X 0 0+(1057443531/2500000000 : ℝ)*X 0 1+(4487796043/10000000000 : ℝ)*X 0 2+(2178454393/5000000000 : ℝ)*X 1 0+(1057443531/2500000000 : ℝ)*X 1 1+(4487796043/10000000000 : ℝ)*X 1 2+(2178454393/5000000000 : ℝ)*X 2 0+(1057443531/2500000000 : ℝ)*X 2 1+(4487796043/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1197_s5_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-428147387/2000000000 : ℝ)*X 0 0+(2632763251/5000000000 : ℝ)*X 0 1+(5393171599/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1197_s5_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((21249067/40000000 : ℝ)*X 1 0+(-2077842491/10000000000 : ℝ)*X 1 1+(2696585611/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1197_s5_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((1328066543/2500000000 : ℝ)*X 2 0+(215726877/400000000 : ℝ)*X 2 1+(-519460579/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1197_s5_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((1089229811/2500000000 : ℝ)*X 0 0+(4487131727/10000000000 : ℝ)*X 0 1+(4230440673/10000000000 : ℝ)*X 0 2+(1089229811/2500000000 : ℝ)*X 1 0+(4487131727/10000000000 : ℝ)*X 1 1+(4230440673/10000000000 : ℝ)*X 1 2+(1089229811/2500000000 : ℝ)*X 2 0+(4487131727/10000000000 : ℝ)*X 2 1+(4230440673/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1197_s5_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp8 : ((-17616933/2000000000 : ℝ)*X 0 0+(5674601171/10000000000 : ℝ)*X 0 1+(768594281/1250000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1197_s5_8 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  simp only [pair0,Pi.add_apply]
  constructor
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (139022515249208523378288121/8500000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (426549687/50000000000000 : ℝ)*(lower2) + (127038169/25000000000000 : ℝ)*(lower3) + (95581749/10000000000000 : ℝ)*(lower4) + (3549219/3125000000000 : ℝ)*(lower5) + (5834710534567117/100000000000000 : ℝ)*(major0) + (5834710534567117/100000000000000 : ℝ)*(major1) + (5834710534567117/100000000000000 : ℝ)*(major2) + (1558752621015189/20000000000000 : ℝ)*(sp0) + (779375622932467/10000000000000 : ℝ)*(sp1) + (7793743621640517/100000000000000 : ℝ)*(sp2) + (242228078155939/6250000000000 : ℝ)*(sp3) + (7522064087/50000000000000 : ℝ)*(sp5) + (27651812329/100000000000000 : ℝ)*(sp6) + (4084188451/50000000000000 : ℝ)*(sp8) + (242228078155939/6250000000000 : ℝ)*(f.failure) + (3896885636726423/50000000000000 : ℝ)*(f.sum) + (19298111622667/127500000000000000000000000 : ℝ)*base65 + (40174227433562707/17000000000000000000000000000000 : ℝ)*base67 + (47395931081437293/17000000000000000000000000000000 : ℝ)*base70 + (374232588593437293/17000000000000000000000000000000 : ℝ)*base72 + (508005822097/127500000000000000000000000 : ℝ)*base73 + (104753289944562707/17000000000000000000000000000000 : ℝ)*base75 + (441591458600437293/17000000000000000000000000000000 : ℝ)*base78 + (7099769431437293/17000000000000000000000000000000 : ℝ)*base80 + (2548347347/1992187500000000000000000 : ℝ)*base82 + (1/100000000000000 : ℝ)*base83 + (1/50000000000000 : ℝ)*base86 + (6319011/625000000000000000000 : ℝ)*base90 + (6319011/625000000000000000000 : ℝ)*base92 + (6319011/625000000000000000000 : ℝ)*base94 + hcertificate_margin
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (130226621501202102417174137/61625000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (149797109/25000000000000 : ℝ)*(lower2) + (77556807/10000000000000 : ℝ)*(lower3) + (103180497/10000000000000 : ℝ)*(lower4) + (116924843/50000000000000 : ℝ)*(lower5) + (2932492077345281/50000000000000 : ℝ)*(major0) + (2932492077345281/50000000000000 : ℝ)*(major1) + (2932492077345281/50000000000000 : ℝ)*(major2) + (1237942653/20000000000000 : ℝ)*(sp2) + (1350061047/6250000000000 : ℝ)*(sp3) + (7834203677574479/100000000000000 : ℝ)*(sp4) + (7834210033177739/100000000000000 : ℝ)*(sp5) + (7834203843464473/100000000000000 : ℝ)*(sp6) + (486967075598281/12500000000000 : ℝ)*(sp7) + (317780163/5000000000000 : ℝ)*(sp8) + (1947879102881501/50000000000000 : ℝ)*(f.failure) + (7834210033177739/100000000000000 : ℝ)*(f.sum) + (64573002257671/7395000000000000000000000000 : ℝ)*base65 + (3912207250298058621/246500000000000000000000000000000 : ℝ)*base68 + (8186150502421558621/246500000000000000000000000000000 : ℝ)*base70 + (18050311125003941379/246500000000000000000000000000000 : ℝ)*base71 + (24712932664651/7395000000000000000000000000 : ℝ)*base73 + (867111118372058621/246500000000000000000000000000000 : ℝ)*base76 + (1651659875102558621/246500000000000000000000000000000 : ℝ)*base78 + (2031388530096058621/246500000000000000000000000000000 : ℝ)*base80 + (1291973978291/1848750000000000000000000000 : ℝ)*base82 + (1/100000000000000 : ℝ)*base88 + (71354451/5000000000000000000000 : ℝ)*base89 + (71354451/5000000000000000000000 : ℝ)*base91 + (71354451/5000000000000000000000 : ℝ)*base93 + (1/50000000000000 : ℝ)*base96 + hcertificate_margin
theorem rectangle_w1197_s5 (p A d : ℝ) (hA : A ≤ 3) (hpa : (8389/2048 : ℝ) ≤ p) (hpb : p ≤ (4195/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (150547951/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (7117/50000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (2819/25000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (11393/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (14111/100000 : ℝ)*pair X i i := by
  exact frame_interval_of_base (base_rectangle_w1197_s5 p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
theorem rectangle_block_w1197_b1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (8389/2048 : ℝ) ≤ p) (hpb : p ≤ (4195/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (150547951/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2043/12500 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (291/3125 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (11393/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (14111/100000 : ℝ)*pair X i i := by
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have h0 := rectangle_w1197_s3 p A d hA hpa hpb X hX hsign hratio hlower
  have h1 := rectangle_w1197_s4 p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h0 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h0 i h hih).1; nlinarith only [hh,hmain i])
  have h2 := rectangle_w1197_s5 p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h1 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h1 i h hih).1; nlinarith only [hh,hmain i])
  exact h2
end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem solution (p A d : ℝ) (hA : A ≤ 3) (hpa : (8389/2048 : ℝ) ≤ p) (hpb : p ≤ (4195/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (150547951/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2043/12500 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (291/3125 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (11393/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (14111/100000 : ℝ)*pair X i i := by
  exact HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1197_b1 p A d hA hpa hpb X hX hsign hratio hlower

#print axioms solution
