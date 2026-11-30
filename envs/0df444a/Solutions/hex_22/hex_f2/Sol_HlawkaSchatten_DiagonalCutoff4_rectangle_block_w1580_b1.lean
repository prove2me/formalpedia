-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1580_b1
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-29T00:29:57.480098+00:00
-- url     : https://prove2.me/submissions/2558db8d-bd3d-4d9b-98db-1094596cebd2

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
theorem support_rectangle_w1580_s3_0 (p : ℝ) (hpa : (4655/1024 : ℝ) ≤ p) (hpb : p ≤ (4657/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-1771821377/10000000000 : ℝ)*x 0 + (5426011653/10000000000 : ℝ)*x 1 + (5219049087/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1771821377/10000000000 : ℝ)^4657 ≤ (10878751053909/100000000000000 : ℝ)^3633 := by
    have hnat : (1771821377 : ℕ)^4657*100000000000000^3633 ≤ 10878751053909^3633*10000000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1771821377 10000000000 10878751053909 100000000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5426011653/10000000000 : ℝ)^4657 ≤ (22835539229047/50000000000000 : ℝ)^3633 := by
    have hnat : (5426011653 : ℕ)^4657*50000000000000^3633 ≤ 22835539229047^3633*10000000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5426011653 10000000000 22835539229047 50000000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5219049087/10000000000 : ℝ)^4657 ≤ (43450170473753/100000000000000 : ℝ)^3633 := by
    have hnat : (5219049087 : ℕ)^4657*100000000000000^3633 ≤ 43450170473753^3633*10000000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5219049087 10000000000 43450170473753 100000000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4657/1024 : ℝ)) 4657 3633 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1771821377/10000000000 : ℝ), (5426011653/10000000000 : ℝ), (5219049087/10000000000 : ℝ)] ![(10878751053909/100000000000000 : ℝ), (22835539229047/50000000000000 : ℝ), (43450170473753/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1771821377/10000000000 : ℝ)|^4657 ≤ (10878751053909/100000000000000 : ℝ)^3633
        have hw : |(-1771821377/10000000000 : ℝ)|=(1771821377/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5426011653/10000000000 : ℝ)|^4657 ≤ (22835539229047/50000000000000 : ℝ)^3633
        have hw : |(5426011653/10000000000 : ℝ)|=(5426011653/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5219049087/10000000000 : ℝ)|^4657 ≤ (43450170473753/100000000000000 : ℝ)^3633
        have hw : |(5219049087/10000000000 : ℝ)|=(5219049087/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1580_s3_1 (p : ℝ) (hpa : (4655/1024 : ℝ) ≤ p) (hpb : p ≤ (4657/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (1069593501/2000000000 : ℝ)*x 0 + (-58678563/312500000 : ℝ)*x 1 + (5219049039/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1069593501/2000000000 : ℝ)^4657 ≤ (44830733801167/100000000000000 : ℝ)^3633 := by
    have hnat : (1069593501 : ℕ)^4657*100000000000000^3633 ≤ 44830733801167^3633*2000000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1069593501 2000000000 44830733801167 100000000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (58678563/312500000 : ℝ)^4657 ≤ (11719096229647/100000000000000 : ℝ)^3633 := by
    have hnat : (58678563 : ℕ)^4657*100000000000000^3633 ≤ 11719096229647^3633*312500000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      58678563 312500000 11719096229647 100000000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5219049039/10000000000 : ℝ)^4657 ≤ (21725084980751/50000000000000 : ℝ)^3633 := by
    have hnat : (5219049039 : ℕ)^4657*50000000000000^3633 ≤ 21725084980751^3633*10000000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5219049039 10000000000 21725084980751 50000000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4657/1024 : ℝ)) 4657 3633 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1069593501/2000000000 : ℝ), (-58678563/312500000 : ℝ), (5219049039/10000000000 : ℝ)] ![(44830733801167/100000000000000 : ℝ), (11719096229647/100000000000000 : ℝ), (21725084980751/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1069593501/2000000000 : ℝ)|^4657 ≤ (44830733801167/100000000000000 : ℝ)^3633
        have hw : |(1069593501/2000000000 : ℝ)|=(1069593501/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-58678563/312500000 : ℝ)|^4657 ≤ (11719096229647/100000000000000 : ℝ)^3633
        have hw : |(-58678563/312500000 : ℝ)|=(58678563/312500000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5219049039/10000000000 : ℝ)|^4657 ≤ (21725084980751/50000000000000 : ℝ)^3633
        have hw : |(5219049039/10000000000 : ℝ)|=(5219049039/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1580_s3_2 (p : ℝ) (hpa : (4655/1024 : ℝ) ≤ p) (hpb : p ≤ (4657/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (2673983683/5000000000 : ℝ)*x 0 + (260952447/500000000 : ℝ)*x 1 + (-938857167/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2673983683/5000000000 : ℝ)^4657 ≤ (22415366153769/50000000000000 : ℝ)^3633 := by
    have hnat : (2673983683 : ℕ)^4657*50000000000000^3633 ≤ 22415366153769^3633*5000000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2673983683 5000000000 22415366153769 50000000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (260952447/500000000 : ℝ)^4657 ≤ (21725084452493/50000000000000 : ℝ)^3633 := by
    have hnat : (260952447 : ℕ)^4657*50000000000000^3633 ≤ 21725084452493^3633*500000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      260952447 500000000 21725084452493 50000000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (938857167/5000000000 : ℝ)^4657 ≤ (5859549386869/50000000000000 : ℝ)^3633 := by
    have hnat : (938857167 : ℕ)^4657*50000000000000^3633 ≤ 5859549386869^3633*5000000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      938857167 5000000000 5859549386869 50000000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4657/1024 : ℝ)) 4657 3633 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2673983683/5000000000 : ℝ), (260952447/500000000 : ℝ), (-938857167/5000000000 : ℝ)] ![(22415366153769/50000000000000 : ℝ), (21725084452493/50000000000000 : ℝ), (5859549386869/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2673983683/5000000000 : ℝ)|^4657 ≤ (22415366153769/50000000000000 : ℝ)^3633
        have hw : |(2673983683/5000000000 : ℝ)|=(2673983683/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(260952447/500000000 : ℝ)|^4657 ≤ (21725084452493/50000000000000 : ℝ)^3633
        have hw : |(260952447/500000000 : ℝ)|=(260952447/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-938857167/5000000000 : ℝ)|^4657 ≤ (5859549386869/50000000000000 : ℝ)^3633
        have hw : |(-938857167/5000000000 : ℝ)|=(938857167/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1580_s3_3 (p : ℝ) (hpa : (4655/1024 : ℝ) ≤ p) (hpb : p ≤ (4657/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (847796689/2000000000 : ℝ)*x 0 + (3998775171/10000000000 : ℝ)*x 1 + (2245327041/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (847796689/2000000000 : ℝ)^4657 ≤ (8320347190653/25000000000000 : ℝ)^3633 := by
    have hnat : (847796689 : ℕ)^4657*25000000000000^3633 ≤ 8320347190653^3633*2000000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      847796689 2000000000 8320347190653 25000000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3998775171/10000000000 : ℝ)^4657 ≤ (30883452185349/100000000000000 : ℝ)^3633 := by
    have hnat : (3998775171 : ℕ)^4657*100000000000000^3633 ≤ 30883452185349^3633*10000000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3998775171 10000000000 30883452185349 100000000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2245327041/5000000000 : ℝ)^4657 ≤ (17917579515587/50000000000000 : ℝ)^3633 := by
    have hnat : (2245327041 : ℕ)^4657*50000000000000^3633 ≤ 17917579515587^3633*5000000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2245327041 5000000000 17917579515587 50000000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4657/1024 : ℝ)) 4657 3633 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(847796689/2000000000 : ℝ), (3998775171/10000000000 : ℝ), (2245327041/5000000000 : ℝ)] ![(8320347190653/25000000000000 : ℝ), (30883452185349/100000000000000 : ℝ), (17917579515587/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(847796689/2000000000 : ℝ)|^4657 ≤ (8320347190653/25000000000000 : ℝ)^3633
        have hw : |(847796689/2000000000 : ℝ)|=(847796689/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3998775171/10000000000 : ℝ)|^4657 ≤ (30883452185349/100000000000000 : ℝ)^3633
        have hw : |(3998775171/10000000000 : ℝ)|=(3998775171/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2245327041/5000000000 : ℝ)|^4657 ≤ (17917579515587/50000000000000 : ℝ)^3633
        have hw : |(2245327041/5000000000 : ℝ)|=(2245327041/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1580_s3_4 (p : ℝ) (hpa : (4655/1024 : ℝ) ≤ p) (hpb : p ≤ (4657/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-1771849287/10000000000 : ℝ)*x 0 + (5220144011/10000000000 : ℝ)*x 1 + (2712454121/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1771849287/10000000000 : ℝ)^4657 ≤ (10878970718847/100000000000000 : ℝ)^3633 := by
    have hnat : (1771849287 : ℕ)^4657*100000000000000^3633 ≤ 10878970718847^3633*10000000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1771849287 10000000000 10878970718847 100000000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5220144011/10000000000 : ℝ)^4657 ≤ (21730927858511/50000000000000 : ℝ)^3633 := by
    have hnat : (5220144011 : ℕ)^4657*50000000000000^3633 ≤ 21730927858511^3633*10000000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5220144011 10000000000 21730927858511 50000000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2712454121/5000000000 : ℝ)^4657 ≤ (45659173544521/100000000000000 : ℝ)^3633 := by
    have hnat : (2712454121 : ℕ)^4657*100000000000000^3633 ≤ 45659173544521^3633*5000000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2712454121 5000000000 45659173544521 100000000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4657/1024 : ℝ)) 4657 3633 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1771849287/10000000000 : ℝ), (5220144011/10000000000 : ℝ), (2712454121/5000000000 : ℝ)] ![(10878970718847/100000000000000 : ℝ), (21730927858511/50000000000000 : ℝ), (45659173544521/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1771849287/10000000000 : ℝ)|^4657 ≤ (10878970718847/100000000000000 : ℝ)^3633
        have hw : |(-1771849287/10000000000 : ℝ)|=(1771849287/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5220144011/10000000000 : ℝ)|^4657 ≤ (21730927858511/50000000000000 : ℝ)^3633
        have hw : |(5220144011/10000000000 : ℝ)|=(5220144011/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2712454121/5000000000 : ℝ)|^4657 ≤ (45659173544521/100000000000000 : ℝ)^3633
        have hw : |(2712454121/5000000000 : ℝ)|=(2712454121/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1580_s3_5 (p : ℝ) (hpa : (4655/1024 : ℝ) ≤ p) (hpb : p ≤ (4657/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5293147337/10000000000 : ℝ)*x 0 + (-167185521/1000000000 : ℝ)*x 1 + (1356226997/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5293147337/10000000000 : ℝ)^4657 ≤ (4424251501087/10000000000000 : ℝ)^3633 := by
    have hnat : (5293147337 : ℕ)^4657*10000000000000^3633 ≤ 4424251501087^3633*10000000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5293147337 10000000000 4424251501087 10000000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (167185521/1000000000 : ℝ)^4657 ≤ (10098314167391/100000000000000 : ℝ)^3633 := by
    have hnat : (167185521 : ℕ)^4657*100000000000000^3633 ≤ 10098314167391^3633*1000000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      167185521 1000000000 10098314167391 100000000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1356226997/2500000000 : ℝ)^4657 ≤ (9131834160829/20000000000000 : ℝ)^3633 := by
    have hnat : (1356226997 : ℕ)^4657*20000000000000^3633 ≤ 9131834160829^3633*2500000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1356226997 2500000000 9131834160829 20000000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4657/1024 : ℝ)) 4657 3633 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5293147337/10000000000 : ℝ), (-167185521/1000000000 : ℝ), (1356226997/2500000000 : ℝ)] ![(4424251501087/10000000000000 : ℝ), (10098314167391/100000000000000 : ℝ), (9131834160829/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5293147337/10000000000 : ℝ)|^4657 ≤ (4424251501087/10000000000000 : ℝ)^3633
        have hw : |(5293147337/10000000000 : ℝ)|=(5293147337/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-167185521/1000000000 : ℝ)|^4657 ≤ (10098314167391/100000000000000 : ℝ)^3633
        have hw : |(-167185521/1000000000 : ℝ)|=(167185521/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1356226997/2500000000 : ℝ)|^4657 ≤ (9131834160829/20000000000000 : ℝ)^3633
        have hw : |(1356226997/2500000000 : ℝ)|=(1356226997/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1580_s3_6 (p : ℝ) (hpa : (4655/1024 : ℝ) ≤ p) (hpb : p ≤ (4657/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5293148017/10000000000 : ℝ)*x 0 + (1084981679/2000000000 : ℝ)*x 1 + (-835926851/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5293148017/10000000000 : ℝ)^4657 ≤ (22121261148321/50000000000000 : ℝ)^3633 := by
    have hnat : (5293148017 : ℕ)^4657*50000000000000^3633 ≤ 22121261148321^3633*10000000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5293148017 10000000000 22121261148321 50000000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1084981679/2000000000 : ℝ)^4657 ≤ (2282958759761/5000000000000 : ℝ)^3633 := by
    have hnat : (1084981679 : ℕ)^4657*5000000000000^3633 ≤ 2282958759761^3633*2000000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1084981679 2000000000 2282958759761 5000000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (835926851/5000000000 : ℝ)^4657 ≤ (10098302491437/100000000000000 : ℝ)^3633 := by
    have hnat : (835926851 : ℕ)^4657*100000000000000^3633 ≤ 10098302491437^3633*5000000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      835926851 5000000000 10098302491437 100000000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4657/1024 : ℝ)) 4657 3633 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5293148017/10000000000 : ℝ), (1084981679/2000000000 : ℝ), (-835926851/5000000000 : ℝ)] ![(22121261148321/50000000000000 : ℝ), (2282958759761/5000000000000 : ℝ), (10098302491437/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5293148017/10000000000 : ℝ)|^4657 ≤ (22121261148321/50000000000000 : ℝ)^3633
        have hw : |(5293148017/10000000000 : ℝ)|=(5293148017/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1084981679/2000000000 : ℝ)|^4657 ≤ (2282958759761/5000000000000 : ℝ)^3633
        have hw : |(1084981679/2000000000 : ℝ)|=(1084981679/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-835926851/5000000000 : ℝ)|^4657 ≤ (10098302491437/100000000000000 : ℝ)^3633
        have hw : |(-835926851/5000000000 : ℝ)|=(835926851/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1580_s3_7 (p : ℝ) (hpa : (4655/1024 : ℝ) ≤ p) (hpb : p ≤ (4657/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (4239047477/10000000000 : ℝ)*x 0 + (561006451/1250000000 : ℝ)*x 1 + (2000699297/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4239047477/10000000000 : ℝ)^4657 ≤ (33282033196769/100000000000000 : ℝ)^3633 := by
    have hnat : (4239047477 : ℕ)^4657*100000000000000^3633 ≤ 33282033196769^3633*10000000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4239047477 10000000000 33282033196769 100000000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (561006451/1250000000 : ℝ)^4657 ≤ (8952135011467/25000000000000 : ℝ)^3633 := by
    have hnat : (561006451 : ℕ)^4657*25000000000000^3633 ≤ 8952135011467^3633*1250000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      561006451 1250000000 8952135011467 25000000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2000699297/5000000000 : ℝ)^4657 ≤ (1545471337153/5000000000000 : ℝ)^3633 := by
    have hnat : (2000699297 : ℕ)^4657*5000000000000^3633 ≤ 1545471337153^3633*5000000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2000699297 5000000000 1545471337153 5000000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4657/1024 : ℝ)) 4657 3633 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4239047477/10000000000 : ℝ), (561006451/1250000000 : ℝ), (2000699297/5000000000 : ℝ)] ![(33282033196769/100000000000000 : ℝ), (8952135011467/25000000000000 : ℝ), (1545471337153/5000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4239047477/10000000000 : ℝ)|^4657 ≤ (33282033196769/100000000000000 : ℝ)^3633
        have hw : |(4239047477/10000000000 : ℝ)|=(4239047477/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(561006451/1250000000 : ℝ)|^4657 ≤ (8952135011467/25000000000000 : ℝ)^3633
        have hw : |(561006451/1250000000 : ℝ)|=(561006451/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2000699297/5000000000 : ℝ)|^4657 ≤ (1545471337153/5000000000000 : ℝ)^3633
        have hw : |(2000699297/5000000000 : ℝ)|=(2000699297/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1580_s3 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4655/1024 : ℝ) ≤ p) (hpb : p ≤ (4657/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (21104071/12500000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (7893/50000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (87/800 : ℝ)*pair X i i ≤ pair X i h) :
    (89/800 : ℝ)*pair X 0 0 ≤ pair X 0 1 ∧ pair X 0 1 ≤ (3103/20000 : ℝ)*pair X 0 0 := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (7893/50000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (87/800 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (7893/50000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (87/800 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (7893/50000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (87/800 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (7893/50000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (87/800 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (7893/50000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (87/800 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (7893/50000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (87/800 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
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
  have hpowlo : (87/800 : ℝ) ^ (4655/1024 : ℝ) ≤ (4165866076259559/100000000000000000000 : ℝ) := by
    have hpowers : (87/800 : ℝ)^4655 ≤ (4165866076259559/100000000000000000000 : ℝ)^1024 := by
      have hnat : (87 : ℕ)^4655*100000000000000000000^1024 ≤ 4165866076259559^1024*800^4655 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        87 800 4165866076259559 100000000000000000000 4655 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (87/800 : ℝ)) (X := (4165866076259559/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 4655 1024 (by norm_num) hpowers
    exact h
  have hpowhi : (7893/50000 : ℝ) ^ (4655/1024 : ℝ) ≤ (5667172000296623/25000000000000000000 : ℝ) := by
    have hpowers : (7893/50000 : ℝ)^4655 ≤ (5667172000296623/25000000000000000000 : ℝ)^1024 := by
      have hnat : (7893 : ℕ)^4655*25000000000000000000^1024 ≤ 5667172000296623^1024*50000^4655 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        7893 50000 5667172000296623 25000000000000000000 4655 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (7893/50000 : ℝ)) (X := (5667172000296623/25000000000000000000 : ℝ)) (by norm_num) (by norm_num) 4655 1024 (by norm_num) hpowers
    exact h
  have hcorner00 : (50004165866076259559/50000000000000000000 : ℝ) ≤ (5000091637126783/5000000000000000 : ℝ) ^ (4655/1024 : ℝ) := by
    have hpowers : (50004165866076259559/50000000000000000000 : ℝ)^1024 ≤ (5000091637126783/5000000000000000 : ℝ)^4655 := by
      have hnat : (50004165866076259559 : ℕ)^1024*5000000000000000^4655 ≤ 5000091637126783^4655*50000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50004165866076259559 50000000000000000000 5000091637126783 5000000000000000 1024 4655 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5000091637126783/5000000000000000 : ℝ)) (X := (50004165866076259559/50000000000000000000 : ℝ)) (by norm_num) 4655 1024 (by norm_num) hpowers
    exact h
  have hcorner10 : (100026834554077446051/100000000000000000000 : ℝ) ≤ (10000590240773133/10000000000000000 : ℝ) ^ (4655/1024 : ℝ) := by
    have hpowers : (100026834554077446051/100000000000000000000 : ℝ)^1024 ≤ (10000590240773133/10000000000000000 : ℝ)^4655 := by
      have hnat : (100026834554077446051 : ℕ)^1024*10000000000000000^4655 ≤ 10000590240773133^4655*100000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        100026834554077446051 100000000000000000000 10000590240773133 10000000000000000 1024 4655 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10000590240773133/10000000000000000 : ℝ)) (X := (100026834554077446051/100000000000000000000 : ℝ)) (by norm_num) 4655 1024 (by norm_num) hpowers
    exact h
  have hcorner11 : (12505667172000296623/12500000000000000000 : ℝ) ≤ (100009972072927/100000000000000 : ℝ) ^ (4655/1024 : ℝ) := by
    have hpowers : (12505667172000296623/12500000000000000000 : ℝ)^1024 ≤ (100009972072927/100000000000000 : ℝ)^4655 := by
      have hnat : (12505667172000296623 : ℕ)^1024*100000000000000^4655 ≤ 100009972072927^4655*12500000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        12505667172000296623 12500000000000000000 100009972072927 100000000000000 1024 4655 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (100009972072927/100000000000000 : ℝ)) (X := (12505667172000296623/12500000000000000000 : ℝ)) (by norm_num) 4655 1024 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(4165866076259559/100000000000000000000 : ℝ) ≤ ((2045918689085778349/2046250000000000000 : ℝ)+2*(406966519567/491100000000000 : ℝ)*(87/800 : ℝ))^(4655/1024 : ℝ) := by
    rw [show (2045918689085778349/2046250000000000000 : ℝ)+2*(406966519567/491100000000000 : ℝ)*(87/800 : ℝ)=(5000091637126783/5000000000000000 : ℝ) by norm_num, show 1+2*(4165866076259559/100000000000000000000 : ℝ)=(50004165866076259559/50000000000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(5667172000296623/25000000000000000000 : ℝ)+(4165866076259559/100000000000000000000 : ℝ) ≤ ((2045918689085778349/2046250000000000000 : ℝ)+(406966519567/491100000000000 : ℝ)*((7893/50000 : ℝ)+(87/800 : ℝ)))^(4655/1024 : ℝ) := by
    rw [show (2045918689085778349/2046250000000000000 : ℝ)+(406966519567/491100000000000 : ℝ)*((7893/50000 : ℝ)+(87/800 : ℝ))=(10000590240773133/10000000000000000 : ℝ) by norm_num, show 1+(5667172000296623/25000000000000000000 : ℝ)+(4165866076259559/100000000000000000000 : ℝ)=(100026834554077446051/100000000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(5667172000296623/25000000000000000000 : ℝ) ≤ ((2045918689085778349/2046250000000000000 : ℝ)+2*(406966519567/491100000000000 : ℝ)*(7893/50000 : ℝ))^(4655/1024 : ℝ) := by
    rw [show (2045918689085778349/2046250000000000000 : ℝ)+2*(406966519567/491100000000000 : ℝ)*(7893/50000 : ℝ)=(100009972072927/100000000000000 : ℝ) by norm_num, show 1+2*(5667172000296623/25000000000000000000 : ℝ)=(12505667172000296623/12500000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (2045918689085778349/2046250000000000000 : ℝ)*(X 1 0+X 2 0)+(406966519567/491100000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4655/1024 : ℝ)) (lo := (87/800 : ℝ)) (hi := (7893/50000 : ℝ)) (c := (2045918689085778349/2046250000000000000 : ℝ)) (alpha := (406966519567/491100000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (2045918689085778349/2046250000000000000 : ℝ)*(X 0 1+X 2 1)+(406966519567/491100000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4655/1024 : ℝ)) (lo := (87/800 : ℝ)) (hi := (7893/50000 : ℝ)) (c := (2045918689085778349/2046250000000000000 : ℝ)) (alpha := (406966519567/491100000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (2045918689085778349/2046250000000000000 : ℝ)*(X 0 2+X 1 2)+(406966519567/491100000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4655/1024 : ℝ)) (lo := (87/800 : ℝ)) (hi := (7893/50000 : ℝ)) (c := (2045918689085778349/2046250000000000000 : ℝ)) (alpha := (406966519567/491100000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-1771821377/10000000000 : ℝ)*X 0 0+(5426011653/10000000000 : ℝ)*X 0 1+(5219049087/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1580_s3_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((1069593501/2000000000 : ℝ)*X 1 0+(-58678563/312500000 : ℝ)*X 1 1+(5219049039/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1580_s3_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((2673983683/5000000000 : ℝ)*X 2 0+(260952447/500000000 : ℝ)*X 2 1+(-938857167/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1580_s3_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((847796689/2000000000 : ℝ)*X 0 0+(3998775171/10000000000 : ℝ)*X 0 1+(2245327041/5000000000 : ℝ)*X 0 2+(847796689/2000000000 : ℝ)*X 1 0+(3998775171/10000000000 : ℝ)*X 1 1+(2245327041/5000000000 : ℝ)*X 1 2+(847796689/2000000000 : ℝ)*X 2 0+(3998775171/10000000000 : ℝ)*X 2 1+(2245327041/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1580_s3_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-1771849287/10000000000 : ℝ)*X 0 0+(5220144011/10000000000 : ℝ)*X 0 1+(2712454121/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1580_s3_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((5293147337/10000000000 : ℝ)*X 1 0+(-167185521/1000000000 : ℝ)*X 1 1+(1356226997/2500000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1580_s3_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((5293148017/10000000000 : ℝ)*X 2 0+(1084981679/2000000000 : ℝ)*X 2 1+(-835926851/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1580_s3_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((4239047477/10000000000 : ℝ)*X 0 0+(561006451/1250000000 : ℝ)*X 0 1+(2000699297/5000000000 : ℝ)*X 0 2+(4239047477/10000000000 : ℝ)*X 1 0+(561006451/1250000000 : ℝ)*X 1 1+(2000699297/5000000000 : ℝ)*X 1 2+(4239047477/10000000000 : ℝ)*X 2 0+(561006451/1250000000 : ℝ)*X 2 1+(2000699297/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1580_s3_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  simp only [pair0,Pi.add_apply]
  constructor
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (1745205252911389082539619/3197265625000000000000000000000 : ℝ) := by norm_num
    linear_combination (229932247/25000000000000 : ℝ)*(base19) + (387174817/50000000000000 : ℝ)*(base23) + (112578877/50000000000000 : ℝ)*(upper3) + (3940767/100000000000000 : ℝ)*(lower4) + (858106764584183/25000000000000 : ℝ)*(major0) + (858106764584183/25000000000000 : ℝ)*(major1) + (858106764584183/25000000000000 : ℝ)*(major2) + (4831808701055537/100000000000000 : ℝ)*(sp0) + (2415908538681949/50000000000000 : ℝ)*(sp1) + (966362914556401/20000000000000 : ℝ)*(sp2) + (127064208885463/6250000000000 : ℝ)*(sp3) + (9296037349/100000000000000 : ℝ)*(sp4) + (82811289/3125000000000 : ℝ)*(sp6) + (8759218393/100000000000000 : ℝ)*(sp7) + (2033036101385801/100000000000000 : ℝ)*(f.failure) + (2415908998546443/50000000000000 : ℝ)*(f.sum) + (66225522442049/24555000000000000000000000000 : ℝ)*base65 + (326959655633100899/153468750000000000000000000000000 : ℝ)*base68 + (1959127722170382149/153468750000000000000000000000000 : ℝ)*base70 + (903733170801507149/153468750000000000000000000000000 : ℝ)*base72 + (30317690549531/6138750000000000000000000000 : ℝ)*base73 + (679830461163975899/153468750000000000000000000000000 : ℝ)*base76 + (326171598588617851/153468750000000000000000000000000 : ℝ)*base77 + (1273763954625600899/153468750000000000000000000000000 : ℝ)*base80 + (1206572428201/1534687500000000000000000000 : ℝ)*base82 + (1/100000000000000 : ℝ)*base87 + (7304129/1250000000000000000000 : ℝ)*base90 + (7304129/1250000000000000000000 : ℝ)*base92 + (7304129/1250000000000000000000 : ℝ)*base94 + hcertificate_margin
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (63012522681286385555088069/12789062500000000000000000000000 : ℝ) := by norm_num
    linear_combination (1372388699/100000000000000 : ℝ)*(base19) + (3345502993/100000000000000 : ℝ)*(base23) + (442891339/100000000000000 : ℝ)*(upper2) + (27147611/25000000000000 : ℝ)*(upper3) + (1969637/1000000000000 : ℝ)*(upper5) + (433657313590677/12500000000000 : ℝ)*(major0) + (433657313590677/12500000000000 : ℝ)*(major1) + (433657313590677/12500000000000 : ℝ)*(major2) + (19199792587/100000000000000 : ℝ)*(sp1) + (1708665379/2500000000000 : ℝ)*(sp2) + (1220916345309469/25000000000000 : ℝ)*(sp4) + (488364480905659/10000000000000 : ℝ)*(sp5) + (4883593689119723/100000000000000 : ℝ)*(sp6) + (1027425735988751/50000000000000 : ℝ)*(sp7) + (1027425735988751/50000000000000 : ℝ)*(f.failure) + (1220916345309469/25000000000000 : ℝ)*(f.sum) + (9513115926073/4092500000000000000000000000 : ℝ)*base66 + (26475730005172727/25578125000000000000000000000000 : ℝ)*base68 + (141252253573952273/25578125000000000000000000000000 : ℝ)*base69 + (72012110215703551/12789062500000000000000000000000 : ℝ)*base72 + (10741899385921/2046250000000000000000000000 : ℝ)*base73 + (235927063568841/199829101562500000000000000000 : ℝ)*base75 + (10512542663851669/3197265625000000000000000000000 : ℝ)*base78 + (15532375605121147/1598632812500000000000000000000 : ℝ)*base80 + (22064220539127/4092500000000000000000000000 : ℝ)*base81 + (6305321/625000000000000000000 : ℝ)*base89 + (6305321/625000000000000000000 : ℝ)*base91 + (6305321/625000000000000000000 : ℝ)*base93 + hcertificate_margin
theorem rectangle_w1580_s3 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4655/1024 : ℝ) ≤ p) (hpb : p ≤ (4657/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (21104071/12500000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (7893/50000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (87/800 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (89/800 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (3103/20000 : ℝ)*pair X i i := by
  exact frame_interval_of_base (base_rectangle_w1580_s3 p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 40000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle HlawkaSchatten.DiagonalCutoff6
theorem support_rectangle_w1580_s4_0 (p : ℝ) (hpa : (4655/1024 : ℝ) ≤ p) (hpb : p ≤ (4657/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-88601079/500000000 : ℝ)*x 0 + (5424663197/10000000000 : ℝ)*x 1 + (5220264667/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (88601079/500000000 : ℝ)^4657 ≤ (1088032676807/10000000000000 : ℝ)^3633 := by
    have hnat : (88601079 : ℕ)^4657*10000000000000^3633 ≤ 1088032676807^3633*500000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      88601079 500000000 1088032676807 10000000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5424663197/10000000000 : ℝ)^4657 ≤ (45656529799479/100000000000000 : ℝ)^3633 := by
    have hnat : (5424663197 : ℕ)^4657*100000000000000^3633 ≤ 45656529799479^3633*10000000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5424663197 10000000000 45656529799479 100000000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5220264667/10000000000 : ℝ)^4657 ≤ (21731571711867/50000000000000 : ℝ)^3633 := by
    have hnat : (5220264667 : ℕ)^4657*50000000000000^3633 ≤ 21731571711867^3633*10000000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5220264667 10000000000 21731571711867 50000000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4657/1024 : ℝ)) 4657 3633 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-88601079/500000000 : ℝ), (5424663197/10000000000 : ℝ), (5220264667/10000000000 : ℝ)] ![(1088032676807/10000000000000 : ℝ), (45656529799479/100000000000000 : ℝ), (21731571711867/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-88601079/500000000 : ℝ)|^4657 ≤ (1088032676807/10000000000000 : ℝ)^3633
        have hw : |(-88601079/500000000 : ℝ)|=(88601079/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5424663197/10000000000 : ℝ)|^4657 ≤ (45656529799479/100000000000000 : ℝ)^3633
        have hw : |(5424663197/10000000000 : ℝ)|=(5424663197/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5220264667/10000000000 : ℝ)|^4657 ≤ (21731571711867/50000000000000 : ℝ)^3633
        have hw : |(5220264667/10000000000 : ℝ)|=(5220264667/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1580_s4_1 (p : ℝ) (hpa : (4655/1024 : ℝ) ≤ p) (hpb : p ≤ (4657/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (1069521867/2000000000 : ℝ)*x 0 + (-375314709/2000000000 : ℝ)*x 1 + (522026453/1000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1069521867/2000000000 : ℝ)^4657 ≤ (11206721277561/25000000000000 : ℝ)^3633 := by
    have hnat : (1069521867 : ℕ)^4657*25000000000000^3633 ≤ 11206721277561^3633*2000000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1069521867 2000000000 11206721277561 25000000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (375314709/2000000000 : ℝ)^4657 ≤ (2927493229147/25000000000000 : ℝ)^3633 := by
    have hnat : (375314709 : ℕ)^4657*25000000000000^3633 ≤ 2927493229147^3633*2000000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      375314709 2000000000 2927493229147 25000000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (522026453/1000000000 : ℝ)^4657 ≤ (43463141961591/100000000000000 : ℝ)^3633 := by
    have hnat : (522026453 : ℕ)^4657*100000000000000^3633 ≤ 43463141961591^3633*1000000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      522026453 1000000000 43463141961591 100000000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4657/1024 : ℝ)) 4657 3633 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1069521867/2000000000 : ℝ), (-375314709/2000000000 : ℝ), (522026453/1000000000 : ℝ)] ![(11206721277561/25000000000000 : ℝ), (2927493229147/25000000000000 : ℝ), (43463141961591/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1069521867/2000000000 : ℝ)|^4657 ≤ (11206721277561/25000000000000 : ℝ)^3633
        have hw : |(1069521867/2000000000 : ℝ)|=(1069521867/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-375314709/2000000000 : ℝ)|^4657 ≤ (2927493229147/25000000000000 : ℝ)^3633
        have hw : |(-375314709/2000000000 : ℝ)|=(375314709/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(522026453/1000000000 : ℝ)|^4657 ≤ (43463141961591/100000000000000 : ℝ)^3633
        have hw : |(522026453/1000000000 : ℝ)|=(522026453/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1580_s4_2 (p : ℝ) (hpa : (4655/1024 : ℝ) ≤ p) (hpb : p ≤ (4657/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (668451181/1250000000 : ℝ)*x 0 + (522026439/1000000000 : ℝ)*x 1 + (-1876573579/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (668451181/1250000000 : ℝ)^4657 ≤ (22413443162233/50000000000000 : ℝ)^3633 := by
    have hnat : (668451181 : ℕ)^4657*50000000000000^3633 ≤ 22413443162233^3633*1250000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      668451181 1250000000 22413443162233 50000000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (522026439/1000000000 : ℝ)^4657 ≤ (4346314046743/10000000000000 : ℝ)^3633 := by
    have hnat : (522026439 : ℕ)^4657*10000000000000^3633 ≤ 4346314046743^3633*1000000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      522026439 1000000000 4346314046743 10000000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1876573579/10000000000 : ℝ)^4657 ≤ (11709973188551/100000000000000 : ℝ)^3633 := by
    have hnat : (1876573579 : ℕ)^4657*100000000000000^3633 ≤ 11709973188551^3633*10000000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1876573579 10000000000 11709973188551 100000000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4657/1024 : ℝ)) 4657 3633 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(668451181/1250000000 : ℝ), (522026439/1000000000 : ℝ), (-1876573579/10000000000 : ℝ)] ![(22413443162233/50000000000000 : ℝ), (4346314046743/10000000000000 : ℝ), (11709973188551/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(668451181/1250000000 : ℝ)|^4657 ≤ (22413443162233/50000000000000 : ℝ)^3633
        have hw : |(668451181/1250000000 : ℝ)|=(668451181/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(522026439/1000000000 : ℝ)|^4657 ≤ (4346314046743/10000000000000 : ℝ)^3633
        have hw : |(522026439/1000000000 : ℝ)|=(522026439/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1876573579/10000000000 : ℝ)|^4657 ≤ (11709973188551/100000000000000 : ℝ)^3633
        have hw : |(-1876573579/10000000000 : ℝ)|=(1876573579/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1580_s4_3 (p : ℝ) (hpa : (4655/1024 : ℝ) ≤ p) (hpb : p ≤ (4657/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (2119555013/5000000000 : ℝ)*x 0 + (1000452129/2500000000 : ℝ)*x 1 + (1121898293/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2119555013/5000000000 : ℝ)^4657 ≤ (3328266270829/10000000000000 : ℝ)^3633 := by
    have hnat : (2119555013 : ℕ)^4657*10000000000000^3633 ≤ 3328266270829^3633*5000000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2119555013 5000000000 3328266270829 10000000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1000452129/2500000000 : ℝ)^4657 ≤ (15456742910883/50000000000000 : ℝ)^3633 := by
    have hnat : (1000452129 : ℕ)^4657*50000000000000^3633 ≤ 15456742910883^3633*2500000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1000452129 2500000000 15456742910883 50000000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1121898293/2500000000 : ℝ)^4657 ≤ (4475481432229/12500000000000 : ℝ)^3633 := by
    have hnat : (1121898293 : ℕ)^4657*12500000000000^3633 ≤ 4475481432229^3633*2500000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1121898293 2500000000 4475481432229 12500000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4657/1024 : ℝ)) 4657 3633 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2119555013/5000000000 : ℝ), (1000452129/2500000000 : ℝ), (1121898293/2500000000 : ℝ)] ![(3328266270829/10000000000000 : ℝ), (15456742910883/50000000000000 : ℝ), (4475481432229/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2119555013/5000000000 : ℝ)|^4657 ≤ (3328266270829/10000000000000 : ℝ)^3633
        have hw : |(2119555013/5000000000 : ℝ)|=(2119555013/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1000452129/2500000000 : ℝ)|^4657 ≤ (15456742910883/50000000000000 : ℝ)^3633
        have hw : |(1000452129/2500000000 : ℝ)|=(1000452129/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1121898293/2500000000 : ℝ)|^4657 ≤ (4475481432229/12500000000000 : ℝ)^3633
        have hw : |(1121898293/2500000000 : ℝ)|=(1121898293/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1580_s4_4 (p : ℝ) (hpa : (4655/1024 : ℝ) ≤ p) (hpb : p ≤ (4657/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-1772048231/10000000000 : ℝ)*x 0 + (41770661/80000000 : ℝ)*x 1 + (2711793617/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1772048231/10000000000 : ℝ)^4657 ≤ (544026826537/5000000000000 : ℝ)^3633 := by
    have hnat : (1772048231 : ℕ)^4657*5000000000000^3633 ≤ 544026826537^3633*10000000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1772048231 10000000000 544026826537 5000000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (41770661/80000000 : ℝ)^4657 ≤ (10868635405091/25000000000000 : ℝ)^3633 := by
    have hnat : (41770661 : ℕ)^4657*25000000000000^3633 ≤ 10868635405091^3633*80000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      41770661 80000000 10868635405091 25000000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2711793617/5000000000 : ℝ)^4657 ≤ (22822460916349/50000000000000 : ℝ)^3633 := by
    have hnat : (2711793617 : ℕ)^4657*50000000000000^3633 ≤ 22822460916349^3633*5000000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2711793617 5000000000 22822460916349 50000000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4657/1024 : ℝ)) 4657 3633 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1772048231/10000000000 : ℝ), (41770661/80000000 : ℝ), (2711793617/5000000000 : ℝ)] ![(544026826537/5000000000000 : ℝ), (10868635405091/25000000000000 : ℝ), (22822460916349/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1772048231/10000000000 : ℝ)|^4657 ≤ (544026826537/5000000000000 : ℝ)^3633
        have hw : |(-1772048231/10000000000 : ℝ)|=(1772048231/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(41770661/80000000 : ℝ)|^4657 ≤ (10868635405091/25000000000000 : ℝ)^3633
        have hw : |(41770661/80000000 : ℝ)|=(41770661/80000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2711793617/5000000000 : ℝ)|^4657 ≤ (22822460916349/50000000000000 : ℝ)^3633
        have hw : |(2711793617/5000000000 : ℝ)|=(2711793617/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1580_s4_5 (p : ℝ) (hpa : (4655/1024 : ℝ) ≤ p) (hpb : p ≤ (4657/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5293468817/10000000000 : ℝ)*x 0 + (-1673250759/10000000000 : ℝ)*x 1 + (2711793521/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5293468817/10000000000 : ℝ)^4657 ≤ (11061489874053/25000000000000 : ℝ)^3633 := by
    have hnat : (5293468817 : ℕ)^4657*25000000000000^3633 ≤ 11061489874053^3633*10000000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5293468817 10000000000 11061489874053 25000000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1673250759/10000000000 : ℝ)^4657 ≤ (631820045077/6250000000000 : ℝ)^3633 := by
    have hnat : (1673250759 : ℕ)^4657*6250000000000^3633 ≤ 631820045077^3633*10000000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1673250759 10000000000 631820045077 6250000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2711793521/5000000000 : ℝ)^4657 ≤ (365159358091/800000000000 : ℝ)^3633 := by
    have hnat : (2711793521 : ℕ)^4657*800000000000^3633 ≤ 365159358091^3633*5000000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2711793521 5000000000 365159358091 800000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4657/1024 : ℝ)) 4657 3633 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5293468817/10000000000 : ℝ), (-1673250759/10000000000 : ℝ), (2711793521/5000000000 : ℝ)] ![(11061489874053/25000000000000 : ℝ), (631820045077/6250000000000 : ℝ), (365159358091/800000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5293468817/10000000000 : ℝ)|^4657 ≤ (11061489874053/25000000000000 : ℝ)^3633
        have hw : |(5293468817/10000000000 : ℝ)|=(5293468817/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1673250759/10000000000 : ℝ)|^4657 ≤ (631820045077/6250000000000 : ℝ)^3633
        have hw : |(-1673250759/10000000000 : ℝ)|=(1673250759/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2711793521/5000000000 : ℝ)|^4657 ≤ (365159358091/800000000000 : ℝ)^3633
        have hw : |(2711793521/5000000000 : ℝ)|=(2711793521/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1580_s4_6 (p : ℝ) (hpa : (4655/1024 : ℝ) ≤ p) (hpb : p ≤ (4657/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (2646734421/5000000000 : ℝ)*x 0 + (5423586963/10000000000 : ℝ)*x 1 + (-334650167/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2646734421/5000000000 : ℝ)^4657 ≤ (11061489941019/25000000000000 : ℝ)^3633 := by
    have hnat : (2646734421 : ℕ)^4657*25000000000000^3633 ≤ 11061489941019^3633*5000000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2646734421 5000000000 11061489941019 25000000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5423586963/10000000000 : ℝ)^4657 ≤ (5705614863639/12500000000000 : ℝ)^3633 := by
    have hnat : (5423586963 : ℕ)^4657*12500000000000^3633 ≤ 5705614863639^3633*10000000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5423586963 10000000000 5705614863639 12500000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (334650167/2000000000 : ℝ)^4657 ≤ (5054560654907/50000000000000 : ℝ)^3633 := by
    have hnat : (334650167 : ℕ)^4657*50000000000000^3633 ≤ 5054560654907^3633*2000000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      334650167 2000000000 5054560654907 50000000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4657/1024 : ℝ)) 4657 3633 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2646734421/5000000000 : ℝ), (5423586963/10000000000 : ℝ), (-334650167/2000000000 : ℝ)] ![(11061489941019/25000000000000 : ℝ), (5705614863639/12500000000000 : ℝ), (5054560654907/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2646734421/5000000000 : ℝ)|^4657 ≤ (11061489941019/25000000000000 : ℝ)^3633
        have hw : |(2646734421/5000000000 : ℝ)|=(2646734421/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5423586963/10000000000 : ℝ)|^4657 ≤ (5705614863639/12500000000000 : ℝ)^3633
        have hw : |(5423586963/10000000000 : ℝ)|=(5423586963/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-334650167/2000000000 : ℝ)|^4657 ≤ (5054560654907/50000000000000 : ℝ)^3633
        have hw : |(-334650167/2000000000 : ℝ)|=(334650167/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1580_s4_7 (p : ℝ) (hpa : (4655/1024 : ℝ) ≤ p) (hpb : p ≤ (4657/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (4239172899/10000000000 : ℝ)*x 0 + (897010913/2000000000 : ℝ)*x 1 + (4004366097/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4239172899/10000000000 : ℝ)^4657 ≤ (416041193541/1250000000000 : ℝ)^3633 := by
    have hnat : (4239172899 : ℕ)^4657*1250000000000^3633 ≤ 416041193541^3633*10000000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4239172899 10000000000 416041193541 1250000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (897010913/2000000000 : ℝ)^4657 ≤ (17888945332489/50000000000000 : ℝ)^3633 := by
    have hnat : (897010913 : ℕ)^4657*50000000000000^3633 ≤ 17888945332489^3633*2000000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      897010913 2000000000 17888945332489 50000000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4004366097/10000000000 : ℝ)^4657 ≤ (15469406914483/50000000000000 : ℝ)^3633 := by
    have hnat : (4004366097 : ℕ)^4657*50000000000000^3633 ≤ 15469406914483^3633*10000000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4004366097 10000000000 15469406914483 50000000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4657/1024 : ℝ)) 4657 3633 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4239172899/10000000000 : ℝ), (897010913/2000000000 : ℝ), (4004366097/10000000000 : ℝ)] ![(416041193541/1250000000000 : ℝ), (17888945332489/50000000000000 : ℝ), (15469406914483/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4239172899/10000000000 : ℝ)|^4657 ≤ (416041193541/1250000000000 : ℝ)^3633
        have hw : |(4239172899/10000000000 : ℝ)|=(4239172899/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(897010913/2000000000 : ℝ)|^4657 ≤ (17888945332489/50000000000000 : ℝ)^3633
        have hw : |(897010913/2000000000 : ℝ)|=(897010913/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4004366097/10000000000 : ℝ)|^4657 ≤ (15469406914483/50000000000000 : ℝ)^3633
        have hw : |(4004366097/10000000000 : ℝ)|=(4004366097/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1580_s4 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4655/1024 : ℝ) ≤ p) (hpb : p ≤ (4657/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (21104071/12500000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (3103/20000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (89/800 : ℝ)*pair X i i ≤ pair X i h) :
    (11151/100000 : ℝ)*pair X 0 0 ≤ pair X 0 1 ∧ pair X 0 1 ≤ (15487/100000 : ℝ)*pair X 0 0 := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (3103/20000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (89/800 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (3103/20000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (89/800 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (3103/20000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (89/800 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (3103/20000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (89/800 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (3103/20000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (89/800 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (3103/20000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (89/800 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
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
  have hpowlo : (89/800 : ℝ) ^ (4655/1024 : ℝ) ≤ (4619306180991891/100000000000000000000 : ℝ) := by
    have hpowers : (89/800 : ℝ)^4655 ≤ (4619306180991891/100000000000000000000 : ℝ)^1024 := by
      have hnat : (89 : ℕ)^4655*100000000000000000000^1024 ≤ 4619306180991891^1024*800^4655 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        89 800 4619306180991891 100000000000000000000 4655 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (89/800 : ℝ)) (X := (4619306180991891/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 4655 1024 (by norm_num) hpowers
    exact h
  have hpowhi : (3103/20000 : ℝ) ^ (4655/1024 : ℝ) ≤ (163692888077373/781250000000000000 : ℝ) := by
    have hpowers : (3103/20000 : ℝ)^4655 ≤ (163692888077373/781250000000000000 : ℝ)^1024 := by
      have hnat : (3103 : ℕ)^4655*781250000000000000^1024 ≤ 163692888077373^1024*20000^4655 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        3103 20000 163692888077373 781250000000000000 4655 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (3103/20000 : ℝ)) (X := (163692888077373/781250000000000000 : ℝ)) (by norm_num) (by norm_num) 4655 1024 (by norm_num) hpowers
    exact h
  have hcorner00 : (50004619306180991891/50000000000000000000 : ℝ) ≤ (5000101611151519/5000000000000000 : ℝ) ^ (4655/1024 : ℝ) := by
    have hpowers : (50004619306180991891/50000000000000000000 : ℝ)^1024 ≤ (5000101611151519/5000000000000000 : ℝ)^4655 := by
      have hnat : (50004619306180991891 : ℕ)^1024*5000000000000000^4655 ≤ 5000101611151519^4655*50000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50004619306180991891 50000000000000000000 5000101611151519 5000000000000000 1024 4655 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5000101611151519/5000000000000000 : ℝ)) (X := (50004619306180991891/50000000000000000000 : ℝ)) (by norm_num) 4655 1024 (by norm_num) hpowers
    exact h
  have hcorner10 : (20005114399170979127/20000000000000000000 : ℝ) ≤ (1250070309109981/1250000000000000 : ℝ) ^ (4655/1024 : ℝ) := by
    have hpowers : (20005114399170979127/20000000000000000000 : ℝ)^1024 ≤ (1250070309109981/1250000000000000 : ℝ)^4655 := by
      have hnat : (20005114399170979127 : ℕ)^1024*1250000000000000^4655 ≤ 1250070309109981^4655*20000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        20005114399170979127 20000000000000000000 1250070309109981 1250000000000000 1024 4655 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (1250070309109981/1250000000000000 : ℝ)) (X := (20005114399170979127/20000000000000000000 : ℝ)) (by norm_num) 4655 1024 (by norm_num) hpowers
    exact h
  have hcorner11 : (390788692888077373/390625000000000000 : ℝ) ≤ (5000460861728329/5000000000000000 : ℝ) ^ (4655/1024 : ℝ) := by
    have hpowers : (390788692888077373/390625000000000000 : ℝ)^1024 ≤ (5000460861728329/5000000000000000 : ℝ)^4655 := by
      have hnat : (390788692888077373 : ℕ)^1024*5000000000000000^4655 ≤ 5000460861728329^4655*390625000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        390788692888077373 390625000000000000 5000460861728329 5000000000000000 1024 4655 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5000460861728329/5000000000000000 : ℝ)) (X := (390788692888077373/390625000000000000 : ℝ)) (by norm_num) 4655 1024 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(4619306180991891/100000000000000000000 : ℝ) ≤ ((548661235257203929/548750000000000000 : ℝ)+2*(35925057681/43900000000000 : ℝ)*(89/800 : ℝ))^(4655/1024 : ℝ) := by
    rw [show (548661235257203929/548750000000000000 : ℝ)+2*(35925057681/43900000000000 : ℝ)*(89/800 : ℝ)=(5000101611151519/5000000000000000 : ℝ) by norm_num, show 1+2*(4619306180991891/100000000000000000000 : ℝ)=(50004619306180991891/50000000000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(163692888077373/781250000000000000 : ℝ)+(4619306180991891/100000000000000000000 : ℝ) ≤ ((548661235257203929/548750000000000000 : ℝ)+(35925057681/43900000000000 : ℝ)*((3103/20000 : ℝ)+(89/800 : ℝ)))^(4655/1024 : ℝ) := by
    rw [show (548661235257203929/548750000000000000 : ℝ)+(35925057681/43900000000000 : ℝ)*((3103/20000 : ℝ)+(89/800 : ℝ))=(1250070309109981/1250000000000000 : ℝ) by norm_num, show 1+(163692888077373/781250000000000000 : ℝ)+(4619306180991891/100000000000000000000 : ℝ)=(20005114399170979127/20000000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(163692888077373/781250000000000000 : ℝ) ≤ ((548661235257203929/548750000000000000 : ℝ)+2*(35925057681/43900000000000 : ℝ)*(3103/20000 : ℝ))^(4655/1024 : ℝ) := by
    rw [show (548661235257203929/548750000000000000 : ℝ)+2*(35925057681/43900000000000 : ℝ)*(3103/20000 : ℝ)=(5000460861728329/5000000000000000 : ℝ) by norm_num, show 1+2*(163692888077373/781250000000000000 : ℝ)=(390788692888077373/390625000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (548661235257203929/548750000000000000 : ℝ)*(X 1 0+X 2 0)+(35925057681/43900000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4655/1024 : ℝ)) (lo := (89/800 : ℝ)) (hi := (3103/20000 : ℝ)) (c := (548661235257203929/548750000000000000 : ℝ)) (alpha := (35925057681/43900000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (548661235257203929/548750000000000000 : ℝ)*(X 0 1+X 2 1)+(35925057681/43900000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4655/1024 : ℝ)) (lo := (89/800 : ℝ)) (hi := (3103/20000 : ℝ)) (c := (548661235257203929/548750000000000000 : ℝ)) (alpha := (35925057681/43900000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (548661235257203929/548750000000000000 : ℝ)*(X 0 2+X 1 2)+(35925057681/43900000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4655/1024 : ℝ)) (lo := (89/800 : ℝ)) (hi := (3103/20000 : ℝ)) (c := (548661235257203929/548750000000000000 : ℝ)) (alpha := (35925057681/43900000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-88601079/500000000 : ℝ)*X 0 0+(5424663197/10000000000 : ℝ)*X 0 1+(5220264667/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1580_s4_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((1069521867/2000000000 : ℝ)*X 1 0+(-375314709/2000000000 : ℝ)*X 1 1+(522026453/1000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1580_s4_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((668451181/1250000000 : ℝ)*X 2 0+(522026439/1000000000 : ℝ)*X 2 1+(-1876573579/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1580_s4_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((2119555013/5000000000 : ℝ)*X 0 0+(1000452129/2500000000 : ℝ)*X 0 1+(1121898293/2500000000 : ℝ)*X 0 2+(2119555013/5000000000 : ℝ)*X 1 0+(1000452129/2500000000 : ℝ)*X 1 1+(1121898293/2500000000 : ℝ)*X 1 2+(2119555013/5000000000 : ℝ)*X 2 0+(1000452129/2500000000 : ℝ)*X 2 1+(1121898293/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1580_s4_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-1772048231/10000000000 : ℝ)*X 0 0+(41770661/80000000 : ℝ)*X 0 1+(2711793617/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1580_s4_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((5293468817/10000000000 : ℝ)*X 1 0+(-1673250759/10000000000 : ℝ)*X 1 1+(2711793521/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1580_s4_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((2646734421/5000000000 : ℝ)*X 2 0+(5423586963/10000000000 : ℝ)*X 2 1+(-334650167/2000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1580_s4_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((4239172899/10000000000 : ℝ)*X 0 0+(897010913/2000000000 : ℝ)*X 0 1+(4004366097/10000000000 : ℝ)*X 0 2+(4239172899/10000000000 : ℝ)*X 1 0+(897010913/2000000000 : ℝ)*X 1 1+(4004366097/10000000000 : ℝ)*X 1 2+(4239172899/10000000000 : ℝ)*X 2 0+(897010913/2000000000 : ℝ)*X 2 1+(4004366097/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1580_s4_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  simp only [pair0,Pi.add_apply]
  constructor
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (41604190829842218038448357/13718750000000000000000000000000 : ℝ) := by norm_num
    linear_combination (382184517/100000000000000 : ℝ)*(base19) + (208361889/50000000000000 : ℝ)*(base23) + (36813927/100000000000000 : ℝ)*(lower2) + (1281801/1250000000000 : ℝ)*(upper3) + (33843253/100000000000000 : ℝ)*(upper5) + (1737733525195111/50000000000000 : ℝ)*(major0) + (1737733525195111/50000000000000 : ℝ)*(major1) + (1737733525195111/50000000000000 : ℝ)*(major2) + (1223101136676989/25000000000000 : ℝ)*(sp0) + (2446202404509727/50000000000000 : ℝ)*(sp1) + (76443824601253/1562500000000 : ℝ)*(sp2) + (2058526434309857/100000000000000 : ℝ)*(sp3) + (128899203/20000000000000 : ℝ)*(sp4) + (118708911/5000000000000 : ℝ)*(sp7) + (2058528808488077/100000000000000 : ℝ)*(f.failure) + (4892405191203971/100000000000000 : ℝ)*(f.sum) + (10839448918367/2195000000000000000000000000 : ℝ)*base65 + (38669461685633881/27437500000000000000000000000000 : ℝ)*base68 + (187451107722696381/27437500000000000000000000000000 : ℝ)*base70 + (128573586847321381/27437500000000000000000000000000 : ℝ)*base72 + (217450540601/274375000000000000000000000 : ℝ)*base74 + (94265221351571381/27437500000000000000000000000000 : ℝ)*base76 + (156198828370553619/27437500000000000000000000000000 : ℝ)*base77 + (212776618442678619/27437500000000000000000000000000 : ℝ)*base79 + (3229519894569/1097500000000000000000000000 : ℝ)*base82 + (1/100000000000000 : ℝ)*base88 + (4661467/1250000000000000000000 : ℝ)*base89 + (4661467/1250000000000000000000 : ℝ)*base91 + (4661467/1250000000000000000000 : ℝ)*base93 + hcertificate_margin
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (67200051038004109596788427/6859375000000000000000000000000 : ℝ) := by norm_num
    linear_combination (1928459729/100000000000000 : ℝ)*(base19) + (3149277/160000000000 : ℝ)*(base23) + (2528063/12500000000000 : ℝ)*(upper2) + (3160267/1562500000000 : ℝ)*(upper3) + (239514921/100000000000000 : ℝ)*(upper5) + (1756153278535529/50000000000000 : ℝ)*(major0) + (1756153278535529/50000000000000 : ℝ)*(major1) + (1756153278535529/50000000000000 : ℝ)*(major2) + (14394762521/50000000000000 : ℝ)*(sp1) + (1666622821/6250000000000 : ℝ)*(sp2) + (4944263836737449/100000000000000 : ℝ)*(sp4) + (2472116559376339/50000000000000 : ℝ)*(sp5) + (4944235202474189/100000000000000 : ℝ)*(sp6) + (520087237711011/25000000000000 : ℝ)*(sp7) + (520087237711011/25000000000000 : ℝ)*(f.failure) + (4944263836737449/100000000000000 : ℝ)*(f.sum) + (8488394159283/2195000000000000000000000000 : ℝ)*base65 + (210970361345818441/27437500000000000000000000000000 : ℝ)*base67 + (160969143488880941/27437500000000000000000000000000 : ℝ)*base69 + (154343804382505941/27437500000000000000000000000000 : ℝ)*base71 + (1579682704369/1097500000000000000000000000 : ℝ)*base73 + (15637297105755941/27437500000000000000000000000000 : ℝ)*base75 + (199637215899380941/27437500000000000000000000000000 : ℝ)*base77 + (481105769545306559/27437500000000000000000000000000 : ℝ)*base80 + (7222810120243/2195000000000000000000000000 : ℝ)*base81 + (1/100000000000000 : ℝ)*base87 + (2624219/312500000000000000000 : ℝ)*base90 + (2624219/312500000000000000000 : ℝ)*base92 + (2624219/312500000000000000000 : ℝ)*base94 + hcertificate_margin
theorem rectangle_w1580_s4 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4655/1024 : ℝ) ≤ p) (hpb : p ≤ (4657/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (21104071/12500000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (3103/20000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (89/800 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (11151/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (15487/100000 : ℝ)*pair X i i := by
  exact frame_interval_of_base (base_rectangle_w1580_s4 p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 40000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle HlawkaSchatten.DiagonalCutoff6
theorem support_rectangle_w1580_s5_0 (p : ℝ) (hpa : (4655/1024 : ℝ) ≤ p) (hpb : p ≤ (4657/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-177204097/1000000000 : ℝ)*x 0 + (1356132973/2500000000 : ℝ)*x 1 + (52203831/100000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (177204097/1000000000 : ℝ)^4657 ≤ (10880479381323/100000000000000 : ℝ)^3633 := by
    have hnat : (177204097 : ℕ)^4657*100000000000000^3633 ≤ 10880479381323^3633*1000000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      177204097 1000000000 10880479381323 100000000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1356132973/2500000000 : ℝ)^4657 ≤ (22827556594023/50000000000000 : ℝ)^3633 := by
    have hnat : (1356132973 : ℕ)^4657*50000000000000^3633 ≤ 22827556594023^3633*2500000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1356132973 2500000000 22827556594023 50000000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (52203831/100000000 : ℝ)^4657 ≤ (1358262731673/3125000000000 : ℝ)^3633 := by
    have hnat : (52203831 : ℕ)^4657*3125000000000^3633 ≤ 1358262731673^3633*100000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      52203831 100000000 1358262731673 3125000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4657/1024 : ℝ)) 4657 3633 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-177204097/1000000000 : ℝ), (1356132973/2500000000 : ℝ), (52203831/100000000 : ℝ)] ![(10880479381323/100000000000000 : ℝ), (22827556594023/50000000000000 : ℝ), (1358262731673/3125000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-177204097/1000000000 : ℝ)|^4657 ≤ (10880479381323/100000000000000 : ℝ)^3633
        have hw : |(-177204097/1000000000 : ℝ)|=(177204097/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1356132973/2500000000 : ℝ)|^4657 ≤ (22827556594023/50000000000000 : ℝ)^3633
        have hw : |(1356132973/2500000000 : ℝ)|=(1356132973/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(52203831/100000000 : ℝ)|^4657 ≤ (1358262731673/3125000000000 : ℝ)^3633
        have hw : |(52203831/100000000 : ℝ)|=(52203831/100000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1580_s5_1 (p : ℝ) (hpa : (4655/1024 : ℝ) ≤ p) (hpb : p ≤ (4657/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5347574557/10000000000 : ℝ)*x 0 + (-1876462059/10000000000 : ℝ)*x 1 + (52203831/100000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5347574557/10000000000 : ℝ)^4657 ≤ (11206627852381/25000000000000 : ℝ)^3633 := by
    have hnat : (5347574557 : ℕ)^4657*25000000000000^3633 ≤ 11206627852381^3633*10000000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5347574557 10000000000 11206627852381 25000000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1876462059/10000000000 : ℝ)^4657 ≤ (2341816231379/20000000000000 : ℝ)^3633 := by
    have hnat : (1876462059 : ℕ)^4657*20000000000000^3633 ≤ 2341816231379^3633*10000000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1876462059 10000000000 2341816231379 20000000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (52203831/100000000 : ℝ)^4657 ≤ (1358262731673/3125000000000 : ℝ)^3633 := by
    have hnat : (52203831 : ℕ)^4657*3125000000000^3633 ≤ 1358262731673^3633*100000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      52203831 100000000 1358262731673 3125000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4657/1024 : ℝ)) 4657 3633 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5347574557/10000000000 : ℝ), (-1876462059/10000000000 : ℝ), (52203831/100000000 : ℝ)] ![(11206627852381/25000000000000 : ℝ), (2341816231379/20000000000000 : ℝ), (1358262731673/3125000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5347574557/10000000000 : ℝ)|^4657 ≤ (11206627852381/25000000000000 : ℝ)^3633
        have hw : |(5347574557/10000000000 : ℝ)|=(5347574557/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1876462059/10000000000 : ℝ)|^4657 ≤ (2341816231379/20000000000000 : ℝ)^3633
        have hw : |(-1876462059/10000000000 : ℝ)|=(1876462059/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(52203831/100000000 : ℝ)|^4657 ≤ (1358262731673/3125000000000 : ℝ)^3633
        have hw : |(52203831/100000000 : ℝ)|=(52203831/100000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1580_s5_2 (p : ℝ) (hpa : (4655/1024 : ℝ) ≤ p) (hpb : p ≤ (4657/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5347574557/10000000000 : ℝ)*x 0 + (52203831/100000000 : ℝ)*x 1 + (-1876462059/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5347574557/10000000000 : ℝ)^4657 ≤ (11206627852381/25000000000000 : ℝ)^3633 := by
    have hnat : (5347574557 : ℕ)^4657*25000000000000^3633 ≤ 11206627852381^3633*10000000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5347574557 10000000000 11206627852381 25000000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (52203831/100000000 : ℝ)^4657 ≤ (1358262731673/3125000000000 : ℝ)^3633 := by
    have hnat : (52203831 : ℕ)^4657*3125000000000^3633 ≤ 1358262731673^3633*100000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      52203831 100000000 1358262731673 3125000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1876462059/10000000000 : ℝ)^4657 ≤ (2341816231379/20000000000000 : ℝ)^3633 := by
    have hnat : (1876462059 : ℕ)^4657*20000000000000^3633 ≤ 2341816231379^3633*10000000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1876462059 10000000000 2341816231379 20000000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4657/1024 : ℝ)) 4657 3633 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5347574557/10000000000 : ℝ), (52203831/100000000 : ℝ), (-1876462059/10000000000 : ℝ)] ![(11206627852381/25000000000000 : ℝ), (1358262731673/3125000000000 : ℝ), (2341816231379/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5347574557/10000000000 : ℝ)|^4657 ≤ (11206627852381/25000000000000 : ℝ)^3633
        have hw : |(5347574557/10000000000 : ℝ)|=(5347574557/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(52203831/100000000 : ℝ)|^4657 ≤ (1358262731673/3125000000000 : ℝ)^3633
        have hw : |(52203831/100000000 : ℝ)|=(52203831/100000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1876462059/10000000000 : ℝ)|^4657 ≤ (2341816231379/20000000000000 : ℝ)^3633
        have hw : |(-1876462059/10000000000 : ℝ)|=(1876462059/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1580_s5_3 (p : ℝ) (hpa : (4655/1024 : ℝ) ≤ p) (hpb : p ≤ (4657/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (1059780563/2500000000 : ℝ)*x 0 + (250131517/625000000 : ℝ)*x 1 + (4487294777/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1059780563/2500000000 : ℝ)^4657 ≤ (33282785754653/100000000000000 : ℝ)^3633 := by
    have hnat : (1059780563 : ℕ)^4657*100000000000000^3633 ≤ 33282785754653^3633*2500000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1059780563 2500000000 33282785754653 100000000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (250131517/625000000 : ℝ)^4657 ≤ (30916414492871/100000000000000 : ℝ)^3633 := by
    have hnat : (250131517 : ℕ)^4657*100000000000000^3633 ≤ 30916414492871^3633*625000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      250131517 625000000 30916414492871 100000000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4487294777/10000000000 : ℝ)^4657 ≤ (17900399869281/50000000000000 : ℝ)^3633 := by
    have hnat : (4487294777 : ℕ)^4657*50000000000000^3633 ≤ 17900399869281^3633*10000000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4487294777 10000000000 17900399869281 50000000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4657/1024 : ℝ)) 4657 3633 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1059780563/2500000000 : ℝ), (250131517/625000000 : ℝ), (4487294777/10000000000 : ℝ)] ![(33282785754653/100000000000000 : ℝ), (30916414492871/100000000000000 : ℝ), (17900399869281/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1059780563/2500000000 : ℝ)|^4657 ≤ (33282785754653/100000000000000 : ℝ)^3633
        have hw : |(1059780563/2500000000 : ℝ)|=(1059780563/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(250131517/625000000 : ℝ)|^4657 ≤ (30916414492871/100000000000000 : ℝ)^3633
        have hw : |(250131517/625000000 : ℝ)|=(250131517/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4487294777/10000000000 : ℝ)|^4657 ≤ (17900399869281/50000000000000 : ℝ)^3633
        have hw : |(4487294777/10000000000 : ℝ)|=(4487294777/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1580_s5_4 (p : ℝ) (hpa : (4655/1024 : ℝ) ≤ p) (hpb : p ≤ (4657/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-1772067401/10000000000 : ℝ)*x 0 + (5221448757/10000000000 : ℝ)*x 1 + (5423458353/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1772067401/10000000000 : ℝ)^4657 ≤ (680042963317/6250000000000 : ℝ)^3633 := by
    have hnat : (1772067401 : ℕ)^4657*6250000000000^3633 ≤ 680042963317^3633*10000000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1772067401 10000000000 680042963317 6250000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5221448757/10000000000 : ℝ)^4657 ≤ (8695156224773/20000000000000 : ℝ)^3633 := by
    have hnat : (5221448757 : ℕ)^4657*20000000000000^3633 ≤ 8695156224773^3633*10000000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5221448757 10000000000 8695156224773 20000000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5423458353/10000000000 : ℝ)^4657 ≤ (182574125803/400000000000 : ℝ)^3633 := by
    have hnat : (5423458353 : ℕ)^4657*400000000000^3633 ≤ 182574125803^3633*10000000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5423458353 10000000000 182574125803 400000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4657/1024 : ℝ)) 4657 3633 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1772067401/10000000000 : ℝ), (5221448757/10000000000 : ℝ), (5423458353/10000000000 : ℝ)] ![(680042963317/6250000000000 : ℝ), (8695156224773/20000000000000 : ℝ), (182574125803/400000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1772067401/10000000000 : ℝ)|^4657 ≤ (680042963317/6250000000000 : ℝ)^3633
        have hw : |(-1772067401/10000000000 : ℝ)|=(1772067401/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5221448757/10000000000 : ℝ)|^4657 ≤ (8695156224773/20000000000000 : ℝ)^3633
        have hw : |(5221448757/10000000000 : ℝ)|=(5221448757/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5423458353/10000000000 : ℝ)|^4657 ≤ (182574125803/400000000000 : ℝ)^3633
        have hw : |(5423458353/10000000000 : ℝ)|=(5423458353/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1580_s5_5 (p : ℝ) (hpa : (4655/1024 : ℝ) ≤ p) (hpb : p ≤ (4657/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (2646750027/5000000000 : ℝ)*x 0 + (-167338681/1000000000 : ℝ)*x 1 + (108469167/200000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2646750027/5000000000 : ℝ)^4657 ≤ (22123147093507/50000000000000 : ℝ)^3633 := by
    have hnat : (2646750027 : ℕ)^4657*50000000000000^3633 ≤ 22123147093507^3633*5000000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2646750027 5000000000 22123147093507 50000000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (167338681/1000000000 : ℝ)^4657 ≤ (1011017437981/10000000000000 : ℝ)^3633 := by
    have hnat : (167338681 : ℕ)^4657*10000000000000^3633 ≤ 1011017437981^3633*1000000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      167338681 1000000000 1011017437981 10000000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (108469167/200000000 : ℝ)^4657 ≤ (22821765709193/50000000000000 : ℝ)^3633 := by
    have hnat : (108469167 : ℕ)^4657*50000000000000^3633 ≤ 22821765709193^3633*200000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      108469167 200000000 22821765709193 50000000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4657/1024 : ℝ)) 4657 3633 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2646750027/5000000000 : ℝ), (-167338681/1000000000 : ℝ), (108469167/200000000 : ℝ)] ![(22123147093507/50000000000000 : ℝ), (1011017437981/10000000000000 : ℝ), (22821765709193/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2646750027/5000000000 : ℝ)|^4657 ≤ (22123147093507/50000000000000 : ℝ)^3633
        have hw : |(2646750027/5000000000 : ℝ)|=(2646750027/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-167338681/1000000000 : ℝ)|^4657 ≤ (1011017437981/10000000000000 : ℝ)^3633
        have hw : |(-167338681/1000000000 : ℝ)|=(167338681/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(108469167/200000000 : ℝ)|^4657 ≤ (22821765709193/50000000000000 : ℝ)^3633
        have hw : |(108469167/200000000 : ℝ)|=(108469167/200000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1580_s5_6 (p : ℝ) (hpa : (4655/1024 : ℝ) ≤ p) (hpb : p ≤ (4657/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5293500053/10000000000 : ℝ)*x 0 + (338966147/625000000 : ℝ)*x 1 + (-1673386809/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5293500053/10000000000 : ℝ)^4657 ≤ (442462941763/1000000000000 : ℝ)^3633 := by
    have hnat : (5293500053 : ℕ)^4657*1000000000000^3633 ≤ 442462941763^3633*10000000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5293500053 10000000000 442462941763 1000000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (338966147/625000000 : ℝ)^4657 ≤ (22821765719981/50000000000000 : ℝ)^3633 := by
    have hnat : (338966147 : ℕ)^4657*50000000000000^3633 ≤ 22821765719981^3633*625000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      338966147 625000000 22821765719981 50000000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1673386809/10000000000 : ℝ)^4657 ≤ (2022034874413/20000000000000 : ℝ)^3633 := by
    have hnat : (1673386809 : ℕ)^4657*20000000000000^3633 ≤ 2022034874413^3633*10000000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1673386809 10000000000 2022034874413 20000000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4657/1024 : ℝ)) 4657 3633 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5293500053/10000000000 : ℝ), (338966147/625000000 : ℝ), (-1673386809/10000000000 : ℝ)] ![(442462941763/1000000000000 : ℝ), (22821765719981/50000000000000 : ℝ), (2022034874413/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5293500053/10000000000 : ℝ)|^4657 ≤ (442462941763/1000000000000 : ℝ)^3633
        have hw : |(5293500053/10000000000 : ℝ)|=(5293500053/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(338966147/625000000 : ℝ)|^4657 ≤ (22821765719981/50000000000000 : ℝ)^3633
        have hw : |(338966147/625000000 : ℝ)|=(338966147/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1673386809/10000000000 : ℝ)|^4657 ≤ (2022034874413/20000000000000 : ℝ)^3633
        have hw : |(-1673386809/10000000000 : ℝ)|=(1673386809/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1580_s5_7 (p : ℝ) (hpa : (4655/1024 : ℝ) ≤ p) (hpb : p ≤ (4657/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (4239185071/10000000000 : ℝ)*x 0 + (2242381041/5000000000 : ℝ)*x 1 + (2002327851/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4239185071/10000000000 : ℝ)^4657 ≤ (16641708993341/50000000000000 : ℝ)^3633 := by
    have hnat : (4239185071 : ℕ)^4657*50000000000000^3633 ≤ 16641708993341^3633*10000000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4239185071 10000000000 16641708993341 50000000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2242381041/5000000000 : ℝ)^4657 ≤ (17887449942451/50000000000000 : ℝ)^3633 := by
    have hnat : (2242381041 : ℕ)^4657*50000000000000^3633 ≤ 17887449942451^3633*5000000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2242381041 5000000000 17887449942451 50000000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2002327851/5000000000 : ℝ)^4657 ≤ (15470841053363/50000000000000 : ℝ)^3633 := by
    have hnat : (2002327851 : ℕ)^4657*50000000000000^3633 ≤ 15470841053363^3633*5000000000^4657 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2002327851 5000000000 15470841053363 50000000000000 4657 3633 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4657/1024 : ℝ)) 4657 3633 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4239185071/10000000000 : ℝ), (2242381041/5000000000 : ℝ), (2002327851/5000000000 : ℝ)] ![(16641708993341/50000000000000 : ℝ), (17887449942451/50000000000000 : ℝ), (15470841053363/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4239185071/10000000000 : ℝ)|^4657 ≤ (16641708993341/50000000000000 : ℝ)^3633
        have hw : |(4239185071/10000000000 : ℝ)|=(4239185071/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2242381041/5000000000 : ℝ)|^4657 ≤ (17887449942451/50000000000000 : ℝ)^3633
        have hw : |(2242381041/5000000000 : ℝ)|=(2242381041/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2002327851/5000000000 : ℝ)|^4657 ≤ (15470841053363/50000000000000 : ℝ)^3633
        have hw : |(2002327851/5000000000 : ℝ)|=(2002327851/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1580_s5 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4655/1024 : ℝ) ≤ p) (hpb : p ≤ (4657/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (21104071/12500000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (15487/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11151/100000 : ℝ)*pair X i i ≤ pair X i h) :
    (11153/100000 : ℝ)*pair X 0 0 ≤ pair X 0 1 ∧ pair X 0 1 ≤ (3871/25000 : ℝ)*pair X 0 0 := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (15487/100000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (11151/100000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (15487/100000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (11151/100000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (15487/100000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (11151/100000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (15487/100000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (11151/100000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (15487/100000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (11151/100000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (15487/100000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (11151/100000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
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
  have hpowlo : (11151/100000 : ℝ) ^ (4655/1024 : ℝ) ≤ (2334293002871481/50000000000000000000 : ℝ) := by
    have hpowers : (11151/100000 : ℝ)^4655 ≤ (2334293002871481/50000000000000000000 : ℝ)^1024 := by
      have hnat : (11151 : ℕ)^4655*50000000000000000000^1024 ≤ 2334293002871481^1024*100000^4655 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        11151 100000 2334293002871481 50000000000000000000 4655 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (11151/100000 : ℝ)) (X := (2334293002871481/50000000000000000000 : ℝ)) (by norm_num) (by norm_num) 4655 1024 (by norm_num) hpowers
    exact h
  have hpowhi : (15487/100000 : ℝ) ^ (4655/1024 : ℝ) ≤ (4156268568637181/20000000000000000000 : ℝ) := by
    have hpowers : (15487/100000 : ℝ)^4655 ≤ (4156268568637181/20000000000000000000 : ℝ)^1024 := by
      have hnat : (15487 : ℕ)^4655*20000000000000000000^1024 ≤ 4156268568637181^1024*100000^4655 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        15487 100000 4156268568637181 20000000000000000000 4655 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (15487/100000 : ℝ)) (X := (4156268568637181/20000000000000000000 : ℝ)) (by norm_num) (by norm_num) 4655 1024 (by norm_num) hpowers
    exact h
  have hcorner00 : (25002334293002871481/25000000000000000000 : ℝ) ≤ (5000102695123269/5000000000000000 : ℝ) ^ (4655/1024 : ℝ) := by
    have hpowers : (25002334293002871481/25000000000000000000 : ℝ)^1024 ≤ (5000102695123269/5000000000000000 : ℝ)^4655 := by
      have hnat : (25002334293002871481 : ℕ)^1024*5000000000000000^4655 ≤ 5000102695123269^4655*25000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        25002334293002871481 25000000000000000000 5000102695123269 5000000000000000 1024 4655 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5000102695123269/5000000000000000 : ℝ)) (X := (25002334293002871481/25000000000000000000 : ℝ)) (by norm_num) 4655 1024 (by norm_num) hpowers
    exact h
  have hcorner10 : (100025449928848928867/100000000000000000000 : ℝ) ≤ (2500139947050539/2500000000000000 : ℝ) ^ (4655/1024 : ℝ) := by
    have hpowers : (100025449928848928867/100000000000000000000 : ℝ)^1024 ≤ (2500139947050539/2500000000000000 : ℝ)^4655 := by
      have hnat : (100025449928848928867 : ℕ)^1024*2500000000000000^4655 ≤ 2500139947050539^4655*100000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        100025449928848928867 100000000000000000000 2500139947050539 2500000000000000 1024 4655 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2500139947050539/2500000000000000 : ℝ)) (X := (100025449928848928867/100000000000000000000 : ℝ)) (by norm_num) 4655 1024 (by norm_num) hpowers
    exact h
  have hcorner11 : (10004156268568637181/10000000000000000000 : ℝ) ≤ (5000457093078887/5000000000000000 : ℝ) ^ (4655/1024 : ℝ) := by
    have hpowers : (10004156268568637181/10000000000000000000 : ℝ)^1024 ≤ (5000457093078887/5000000000000000 : ℝ)^4655 := by
      have hnat : (10004156268568637181 : ℕ)^1024*5000000000000000^4655 ≤ 5000457093078887^4655*10000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        10004156268568637181 10000000000000000000 5000457093078887 5000000000000000 1024 4655 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5000457093078887/5000000000000000 : ℝ)) (X := (10004156268568637181/10000000000000000000 : ℝ)) (by norm_num) 4655 1024 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(2334293002871481/50000000000000000000 : ℝ) ≤ ((10838246697225699033/10840000000000000000 : ℝ)+2*(177198977809/216800000000000 : ℝ)*(11151/100000 : ℝ))^(4655/1024 : ℝ) := by
    rw [show (10838246697225699033/10840000000000000000 : ℝ)+2*(177198977809/216800000000000 : ℝ)*(11151/100000 : ℝ)=(5000102695123269/5000000000000000 : ℝ) by norm_num, show 1+2*(2334293002871481/50000000000000000000 : ℝ)=(25002334293002871481/25000000000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(4156268568637181/20000000000000000000 : ℝ)+(2334293002871481/50000000000000000000 : ℝ) ≤ ((10838246697225699033/10840000000000000000 : ℝ)+(177198977809/216800000000000 : ℝ)*((15487/100000 : ℝ)+(11151/100000 : ℝ)))^(4655/1024 : ℝ) := by
    rw [show (10838246697225699033/10840000000000000000 : ℝ)+(177198977809/216800000000000 : ℝ)*((15487/100000 : ℝ)+(11151/100000 : ℝ))=(2500139947050539/2500000000000000 : ℝ) by norm_num, show 1+(4156268568637181/20000000000000000000 : ℝ)+(2334293002871481/50000000000000000000 : ℝ)=(100025449928848928867/100000000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(4156268568637181/20000000000000000000 : ℝ) ≤ ((10838246697225699033/10840000000000000000 : ℝ)+2*(177198977809/216800000000000 : ℝ)*(15487/100000 : ℝ))^(4655/1024 : ℝ) := by
    rw [show (10838246697225699033/10840000000000000000 : ℝ)+2*(177198977809/216800000000000 : ℝ)*(15487/100000 : ℝ)=(5000457093078887/5000000000000000 : ℝ) by norm_num, show 1+2*(4156268568637181/20000000000000000000 : ℝ)=(10004156268568637181/10000000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (10838246697225699033/10840000000000000000 : ℝ)*(X 1 0+X 2 0)+(177198977809/216800000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4655/1024 : ℝ)) (lo := (11151/100000 : ℝ)) (hi := (15487/100000 : ℝ)) (c := (10838246697225699033/10840000000000000000 : ℝ)) (alpha := (177198977809/216800000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (10838246697225699033/10840000000000000000 : ℝ)*(X 0 1+X 2 1)+(177198977809/216800000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4655/1024 : ℝ)) (lo := (11151/100000 : ℝ)) (hi := (15487/100000 : ℝ)) (c := (10838246697225699033/10840000000000000000 : ℝ)) (alpha := (177198977809/216800000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (10838246697225699033/10840000000000000000 : ℝ)*(X 0 2+X 1 2)+(177198977809/216800000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4655/1024 : ℝ)) (lo := (11151/100000 : ℝ)) (hi := (15487/100000 : ℝ)) (c := (10838246697225699033/10840000000000000000 : ℝ)) (alpha := (177198977809/216800000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-177204097/1000000000 : ℝ)*X 0 0+(1356132973/2500000000 : ℝ)*X 0 1+(52203831/100000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1580_s5_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((5347574557/10000000000 : ℝ)*X 1 0+(-1876462059/10000000000 : ℝ)*X 1 1+(52203831/100000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1580_s5_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((5347574557/10000000000 : ℝ)*X 2 0+(52203831/100000000 : ℝ)*X 2 1+(-1876462059/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1580_s5_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((1059780563/2500000000 : ℝ)*X 0 0+(250131517/625000000 : ℝ)*X 0 1+(4487294777/10000000000 : ℝ)*X 0 2+(1059780563/2500000000 : ℝ)*X 1 0+(250131517/625000000 : ℝ)*X 1 1+(4487294777/10000000000 : ℝ)*X 1 2+(1059780563/2500000000 : ℝ)*X 2 0+(250131517/625000000 : ℝ)*X 2 1+(4487294777/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1580_s5_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-1772067401/10000000000 : ℝ)*X 0 0+(5221448757/10000000000 : ℝ)*X 0 1+(5423458353/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1580_s5_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((2646750027/5000000000 : ℝ)*X 1 0+(-167338681/1000000000 : ℝ)*X 1 1+(108469167/200000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1580_s5_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((5293500053/10000000000 : ℝ)*X 2 0+(338966147/625000000 : ℝ)*X 2 1+(-1673386809/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1580_s5_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((4239185071/10000000000 : ℝ)*X 0 0+(2242381041/5000000000 : ℝ)*X 0 1+(2002327851/5000000000 : ℝ)*X 0 2+(4239185071/10000000000 : ℝ)*X 1 0+(2242381041/5000000000 : ℝ)*X 1 1+(2002327851/5000000000 : ℝ)*X 1 2+(4239185071/10000000000 : ℝ)*X 2 0+(2242381041/5000000000 : ℝ)*X 2 1+(2002327851/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1580_s5_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  simp only [pair0,Pi.add_apply]
  constructor
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (230704298203447101619520931/27100000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (286732839/20000000000000 : ℝ)*(base19) + (1339429301/100000000000000 : ℝ)*(base23) + (12598203/25000000000000 : ℝ)*(lower2) + (209681477/100000000000000 : ℝ)*(upper3) + (17764119/12500000000000 : ℝ)*(upper5) + (173987557656323/5000000000000 : ℝ)*(major0) + (173987557656323/5000000000000 : ℝ)*(major1) + (173987557656323/5000000000000 : ℝ)*(major2) + (1224603077585427/25000000000000 : ℝ)*(sp0) + (1224608573588831/25000000000000 : ℝ)*(sp1) + (2449217194295109/50000000000000 : ℝ)*(sp2) + (2061055629241159/100000000000000 : ℝ)*(sp3) + (2341767781/10000000000000 : ℝ)*(sp4) + (5332611553/50000000000000 : ℝ)*(sp7) + (257633286808033/12500000000000 : ℝ)*(f.failure) + (2449217864009759/50000000000000 : ℝ)*(f.sum) + (1899036900701/542000000000000000000000000 : ℝ)*base66 + (156483483550414341/54200000000000000000000000000000 : ℝ)*base68 + (61911369064214341/54200000000000000000000000000000 : ℝ)*base70 + (439043282097614341/54200000000000000000000000000000 : ℝ)*base72 + (416509699699/542000000000000000000000000 : ℝ)*base73 + (312805481778214341/54200000000000000000000000000000 : ℝ)*base76 + (522294046221214341/54200000000000000000000000000000 : ℝ)*base78 + (566115273045214341/54200000000000000000000000000000 : ℝ)*base80 + (328113689901/542000000000000000000000000 : ℝ)*base81 + (1/100000000000000 : ℝ)*base85 + (1/100000000000000 : ℝ)*base87 + (1947657/156250000000000000000 : ℝ)*base90 + (1947657/156250000000000000000 : ℝ)*base92 + (1947657/156250000000000000000 : ℝ)*base94 + (1/100000000000000 : ℝ)*base95 + hcertificate_margin
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (265074837166307295480688461/33875000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (1219926163/100000000000000 : ℝ)*(base19) + (165289383/12500000000000 : ℝ)*(base23) + (98864497/25000000000000 : ℝ)*(lower1) + (40340307/25000000000000 : ℝ)*(upper3) + (2917849/6250000000000 : ℝ)*(lower4) + (16149881/10000000000000 : ℝ)*(upper5) + (219784466163439/6250000000000 : ℝ)*(major0) + (219784466163439/6250000000000 : ℝ)*(major1) + (219784466163439/6250000000000 : ℝ)*(major2) + (1481106643/100000000000000 : ℝ)*(sp2) + (2475119719274429/50000000000000 : ℝ)*(sp4) + (990047643724539/20000000000000 : ℝ)*(sp5) + (4950236635127151/100000000000000 : ℝ)*(sp6) + (2082863217844927/100000000000000 : ℝ)*(sp7) + (2082863217844927/100000000000000 : ℝ)*(f.failure) + (2475119719274429/50000000000000 : ℝ)*(f.sum) + (4616437408143/1355000000000000000000000000 : ℝ)*base66 + (2243196309179804487/67750000000000000000000000000000 : ℝ)*base67 + (724423547387195513/67750000000000000000000000000000 : ℝ)*base70 + (3294101597650554487/67750000000000000000000000000000 : ℝ)*base71 + (1537290305709/677500000000000000000000000 : ℝ)*base74 + (1847619793361195513/67750000000000000000000000000000 : ℝ)*base76 + (500074255875445513/67750000000000000000000000000000 : ℝ)*base78 + (439702264411695513/67750000000000000000000000000000 : ℝ)*base80 + (727995298589/169375000000000000000000000 : ℝ)*base81 + (6397817/1250000000000000000000 : ℝ)*base89 + (6397817/1250000000000000000000 : ℝ)*base91 + (6397817/1250000000000000000000 : ℝ)*base93 + hcertificate_margin
theorem rectangle_w1580_s5 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4655/1024 : ℝ) ≤ p) (hpb : p ≤ (4657/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (21104071/12500000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (15487/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11151/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (11153/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (3871/25000 : ℝ)*pair X i i := by
  exact frame_interval_of_base (base_rectangle_w1580_s5 p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
theorem rectangle_block_w1580_b1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4655/1024 : ℝ) ≤ p) (hpb : p ≤ (4657/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (21104071/12500000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (7893/50000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (87/800 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (11153/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (3871/25000 : ℝ)*pair X i i := by
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have h0 := rectangle_w1580_s3 p A d hA hpa hpb X hX hsign hratio hlower
  have h1 := rectangle_w1580_s4 p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h0 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h0 i h hih).1; nlinarith only [hh,hmain i])
  have h2 := rectangle_w1580_s5 p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h1 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h1 i h hih).1; nlinarith only [hh,hmain i])
  exact h2
end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem solution (p A d : ℝ) (hA : A ≤ 3) (hpa : (4655/1024 : ℝ) ≤ p) (hpb : p ≤ (4657/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (21104071/12500000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (7893/50000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (87/800 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (11153/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (3871/25000 : ℝ)*pair X i i := by
  exact HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1580_b1 p A d hA hpa hpb X hX hsign hratio hlower

#print axioms solution
