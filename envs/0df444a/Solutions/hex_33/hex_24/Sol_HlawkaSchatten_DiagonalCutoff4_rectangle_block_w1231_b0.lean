-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1231_b0
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T16:14:56.961034+00:00
-- url     : https://prove2.me/submissions/9d9d5653-89ef-4f07-a123-e4c3111935ed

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
theorem support_rectangle_w1231_s0_0 (p : ℝ) (hpa : (8423/2048 : ℝ) ≤ p) (hpb : p ≤ (1053/256 : ℝ)) (x : Fin 3 → ℝ) :
    (-1863958971/10000000000 : ℝ)*x 0 + (1508496987/2500000000 : ℝ)*x 1 + (4791624101/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1863958971/10000000000 : ℝ)^1053 ≤ (10866688258937/100000000000000 : ℝ)^797 := by
    have hnat : (1863958971 : ℕ)^1053*100000000000000^797 ≤ 10866688258937^797*10000000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1863958971 10000000000 10866688258937 100000000000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1508496987/2500000000 : ℝ)^1053 ≤ (25650958459313/50000000000000 : ℝ)^797 := by
    have hnat : (1508496987 : ℕ)^1053*50000000000000^797 ≤ 25650958459313^797*2500000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1508496987 2500000000 25650958459313 50000000000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4791624101/10000000000 : ℝ)^1053 ≤ (18915697409037/50000000000000 : ℝ)^797 := by
    have hnat : (4791624101 : ℕ)^1053*50000000000000^797 ≤ 18915697409037^797*10000000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4791624101 10000000000 18915697409037 50000000000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (1053/256 : ℝ)) 1053 797 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1863958971/10000000000 : ℝ), (1508496987/2500000000 : ℝ), (4791624101/10000000000 : ℝ)] ![(10866688258937/100000000000000 : ℝ), (25650958459313/50000000000000 : ℝ), (18915697409037/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1863958971/10000000000 : ℝ)|^1053 ≤ (10866688258937/100000000000000 : ℝ)^797
        have hw : |(-1863958971/10000000000 : ℝ)|=(1863958971/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1508496987/2500000000 : ℝ)|^1053 ≤ (25650958459313/50000000000000 : ℝ)^797
        have hw : |(1508496987/2500000000 : ℝ)|=(1508496987/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4791624101/10000000000 : ℝ)|^1053 ≤ (18915697409037/50000000000000 : ℝ)^797
        have hw : |(4791624101/10000000000 : ℝ)|=(4791624101/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1231_s0_1 (p : ℝ) (hpa : (8423/2048 : ℝ) ≤ p) (hpb : p ≤ (1053/256 : ℝ)) (x : Fin 3 → ℝ) :
    (344486201/625000000 : ℝ)*x 0 + (-2574485657/10000000000 : ℝ)*x 1 + (1197906013/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (344486201/625000000 : ℝ)^1053 ≤ (11379772586503/25000000000000 : ℝ)^797 := by
    have hnat : (344486201 : ℕ)^1053*25000000000000^797 ≤ 11379772586503^797*625000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      344486201 625000000 11379772586503 25000000000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2574485657/10000000000 : ℝ)^1053 ≤ (16649515337483/100000000000000 : ℝ)^797 := by
    have hnat : (2574485657 : ℕ)^1053*100000000000000^797 ≤ 16649515337483^797*10000000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2574485657 10000000000 16649515337483 100000000000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1197906013/2500000000 : ℝ)^1053 ≤ (37831394306939/100000000000000 : ℝ)^797 := by
    have hnat : (1197906013 : ℕ)^1053*100000000000000^797 ≤ 37831394306939^797*2500000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1197906013 2500000000 37831394306939 100000000000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (1053/256 : ℝ)) 1053 797 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(344486201/625000000 : ℝ), (-2574485657/10000000000 : ℝ), (1197906013/2500000000 : ℝ)] ![(11379772586503/25000000000000 : ℝ), (16649515337483/100000000000000 : ℝ), (37831394306939/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(344486201/625000000 : ℝ)|^1053 ≤ (11379772586503/25000000000000 : ℝ)^797
        have hw : |(344486201/625000000 : ℝ)|=(344486201/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2574485657/10000000000 : ℝ)|^1053 ≤ (16649515337483/100000000000000 : ℝ)^797
        have hw : |(-2574485657/10000000000 : ℝ)|=(2574485657/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1197906013/2500000000 : ℝ)|^1053 ≤ (37831394306939/100000000000000 : ℝ)^797
        have hw : |(1197906013/2500000000 : ℝ)|=(1197906013/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1231_s0_2 (p : ℝ) (hpa : (8423/2048 : ℝ) ≤ p) (hpb : p ≤ (1053/256 : ℝ)) (x : Fin 3 → ℝ) :
    (1377944789/2500000000 : ℝ)*x 0 + (4791624117/10000000000 : ℝ)*x 1 + (-2574485653/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1377944789/2500000000 : ℝ)^1053 ≤ (45519089691341/100000000000000 : ℝ)^797 := by
    have hnat : (1377944789 : ℕ)^1053*100000000000000^797 ≤ 45519089691341^797*2500000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1377944789 2500000000 45519089691341 100000000000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4791624117/10000000000 : ℝ)^1053 ≤ (1513255799399/4000000000000 : ℝ)^797 := by
    have hnat : (4791624117 : ℕ)^1053*4000000000000^797 ≤ 1513255799399^797*10000000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4791624117 10000000000 1513255799399 4000000000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2574485653/10000000000 : ℝ)^1053 ≤ (3329903060661/20000000000000 : ℝ)^797 := by
    have hnat : (2574485653 : ℕ)^1053*20000000000000^797 ≤ 3329903060661^797*10000000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2574485653 10000000000 3329903060661 20000000000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (1053/256 : ℝ)) 1053 797 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1377944789/2500000000 : ℝ), (4791624117/10000000000 : ℝ), (-2574485653/10000000000 : ℝ)] ![(45519089691341/100000000000000 : ℝ), (1513255799399/4000000000000 : ℝ), (3329903060661/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1377944789/2500000000 : ℝ)|^1053 ≤ (45519089691341/100000000000000 : ℝ)^797
        have hw : |(1377944789/2500000000 : ℝ)|=(1377944789/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4791624117/10000000000 : ℝ)|^1053 ≤ (1513255799399/4000000000000 : ℝ)^797
        have hw : |(4791624117/10000000000 : ℝ)|=(4791624117/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2574485653/10000000000 : ℝ)|^1053 ≤ (3329903060661/20000000000000 : ℝ)^797
        have hw : |(-2574485653/10000000000 : ℝ)|=(2574485653/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1231_s0_3 (p : ℝ) (hpa : (8423/2048 : ℝ) ≤ p) (hpb : p ≤ (1053/256 : ℝ)) (x : Fin 3 → ℝ) :
    (838777369/2000000000 : ℝ)*x 0 + (194831797/625000000 : ℝ)*x 1 + (2816089757/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (838777369/2000000000 : ℝ)^1053 ≤ (15862421838613/50000000000000 : ℝ)^797 := by
    have hnat : (838777369 : ℕ)^1053*50000000000000^797 ≤ 15862421838613^797*2000000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      838777369 2000000000 15862421838613 50000000000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (194831797/625000000 : ℝ)^1053 ≤ (10718885071859/50000000000000 : ℝ)^797 := by
    have hnat : (194831797 : ℕ)^1053*50000000000000^797 ≤ 10718885071859^797*625000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      194831797 625000000 10718885071859 50000000000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2816089757/5000000000 : ℝ)^1053 ≤ (23418693080451/50000000000000 : ℝ)^797 := by
    have hnat : (2816089757 : ℕ)^1053*50000000000000^797 ≤ 23418693080451^797*5000000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2816089757 5000000000 23418693080451 50000000000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (1053/256 : ℝ)) 1053 797 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(838777369/2000000000 : ℝ), (194831797/625000000 : ℝ), (2816089757/5000000000 : ℝ)] ![(15862421838613/50000000000000 : ℝ), (10718885071859/50000000000000 : ℝ), (23418693080451/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(838777369/2000000000 : ℝ)|^1053 ≤ (15862421838613/50000000000000 : ℝ)^797
        have hw : |(838777369/2000000000 : ℝ)|=(838777369/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(194831797/625000000 : ℝ)|^1053 ≤ (10718885071859/50000000000000 : ℝ)^797
        have hw : |(194831797/625000000 : ℝ)|=(194831797/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2816089757/5000000000 : ℝ)|^1053 ≤ (23418693080451/50000000000000 : ℝ)^797
        have hw : |(2816089757/5000000000 : ℝ)|=(2816089757/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1231_s0_4 (p : ℝ) (hpa : (8423/2048 : ℝ) ≤ p) (hpb : p ≤ (1053/256 : ℝ)) (x : Fin 3 → ℝ) :
    (-373769561/2000000000 : ℝ)*x 0 + (120590619/250000000 : ℝ)*x 1 + (3000428293/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (373769561/2000000000 : ℝ)^1053 ≤ (10904360286233/100000000000000 : ℝ)^797 := by
    have hnat : (373769561 : ℕ)^1053*100000000000000^797 ≤ 10904360286233^797*2000000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      373769561 2000000000 10904360286233 100000000000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (120590619/250000000 : ℝ)^1053 ≤ (7633112346351/20000000000000 : ℝ)^797 := by
    have hnat : (120590619 : ℕ)^1053*20000000000000^797 ≤ 7633112346351^797*250000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      120590619 250000000 7633112346351 20000000000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3000428293/5000000000 : ℝ)^1053 ≤ (50930077975071/100000000000000 : ℝ)^797 := by
    have hnat : (3000428293 : ℕ)^1053*100000000000000^797 ≤ 50930077975071^797*5000000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3000428293 5000000000 50930077975071 100000000000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (1053/256 : ℝ)) 1053 797 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-373769561/2000000000 : ℝ), (120590619/250000000 : ℝ), (3000428293/5000000000 : ℝ)] ![(10904360286233/100000000000000 : ℝ), (7633112346351/20000000000000 : ℝ), (50930077975071/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-373769561/2000000000 : ℝ)|^1053 ≤ (10904360286233/100000000000000 : ℝ)^797
        have hw : |(-373769561/2000000000 : ℝ)|=(373769561/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(120590619/250000000 : ℝ)|^1053 ≤ (7633112346351/20000000000000 : ℝ)^797
        have hw : |(120590619/250000000 : ℝ)|=(120590619/250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(3000428293/5000000000 : ℝ)|^1053 ≤ (50930077975071/100000000000000 : ℝ)^797
        have hw : |(3000428293/5000000000 : ℝ)|=(3000428293/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1231_s0_5 (p : ℝ) (hpa : (8423/2048 : ℝ) ≤ p) (hpb : p ≤ (1053/256 : ℝ)) (x : Fin 3 → ℝ) :
    (1293449113/2500000000 : ℝ)*x 0 + (-341312767/2500000000 : ℝ)*x 1 + (1500214683/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1293449113/2500000000 : ℝ)^1053 ≤ (41868134006293/100000000000000 : ℝ)^797 := by
    have hnat : (1293449113 : ℕ)^1053*100000000000000^797 ≤ 41868134006293^797*2500000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1293449113 2500000000 41868134006293 100000000000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (341312767/2500000000 : ℝ)^1053 ≤ (3600881968643/50000000000000 : ℝ)^797 := by
    have hnat : (341312767 : ℕ)^1053*50000000000000^797 ≤ 3600881968643^797*2500000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      341312767 2500000000 3600881968643 50000000000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1500214683/2500000000 : ℝ)^1053 ≤ (50930102038687/100000000000000 : ℝ)^797 := by
    have hnat : (1500214683 : ℕ)^1053*100000000000000^797 ≤ 50930102038687^797*2500000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1500214683 2500000000 50930102038687 100000000000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (1053/256 : ℝ)) 1053 797 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1293449113/2500000000 : ℝ), (-341312767/2500000000 : ℝ), (1500214683/2500000000 : ℝ)] ![(41868134006293/100000000000000 : ℝ), (3600881968643/50000000000000 : ℝ), (50930102038687/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1293449113/2500000000 : ℝ)|^1053 ≤ (41868134006293/100000000000000 : ℝ)^797
        have hw : |(1293449113/2500000000 : ℝ)|=(1293449113/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-341312767/2500000000 : ℝ)|^1053 ≤ (3600881968643/50000000000000 : ℝ)^797
        have hw : |(-341312767/2500000000 : ℝ)|=(341312767/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1500214683/2500000000 : ℝ)|^1053 ≤ (50930102038687/100000000000000 : ℝ)^797
        have hw : |(1500214683/2500000000 : ℝ)|=(1500214683/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1231_s0_6 (p : ℝ) (hpa : (8423/2048 : ℝ) ≤ p) (hpb : p ≤ (1053/256 : ℝ)) (x : Fin 3 → ℝ) :
    (5173797251/10000000000 : ℝ)*x 0 + (6000857087/10000000000 : ℝ)*x 1 + (-1365252489/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5173797251/10000000000 : ℝ)^1053 ≤ (41868142548913/100000000000000 : ℝ)^797 := by
    have hnat : (5173797251 : ℕ)^1053*100000000000000^797 ≤ 41868142548913^797*10000000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5173797251 10000000000 41868142548913 100000000000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (6000857087/10000000000 : ℝ)^1053 ≤ (10186016718581/20000000000000 : ℝ)^797 := by
    have hnat : (6000857087 : ℕ)^1053*20000000000000^797 ≤ 10186016718581^797*10000000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6000857087 10000000000 10186016718581 20000000000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1365252489/10000000000 : ℝ)^1053 ≤ (7201773840829/100000000000000 : ℝ)^797 := by
    have hnat : (1365252489 : ℕ)^1053*100000000000000^797 ≤ 7201773840829^797*10000000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1365252489 10000000000 7201773840829 100000000000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (1053/256 : ℝ)) 1053 797 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5173797251/10000000000 : ℝ), (6000857087/10000000000 : ℝ), (-1365252489/10000000000 : ℝ)] ![(41868142548913/100000000000000 : ℝ), (10186016718581/20000000000000 : ℝ), (7201773840829/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5173797251/10000000000 : ℝ)|^1053 ≤ (41868142548913/100000000000000 : ℝ)^797
        have hw : |(5173797251/10000000000 : ℝ)|=(5173797251/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(6000857087/10000000000 : ℝ)|^1053 ≤ (10186016718581/20000000000000 : ℝ)^797
        have hw : |(6000857087/10000000000 : ℝ)|=(6000857087/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1365252489/10000000000 : ℝ)|^1053 ≤ (7201773840829/100000000000000 : ℝ)^797
        have hw : |(-1365252489/10000000000 : ℝ)|=(1365252489/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1231_s0_7 (p : ℝ) (hpa : (8423/2048 : ℝ) ≤ p) (hpb : p ≤ (1053/256 : ℝ)) (x : Fin 3 → ℝ) :
    (2101891669/5000000000 : ℝ)*x 0 + (1391851653/2500000000 : ℝ)*x 1 + (796092447/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2101891669/5000000000 : ℝ)^1053 ≤ (7955947441047/25000000000000 : ℝ)^797 := by
    have hnat : (2101891669 : ℕ)^1053*25000000000000^797 ≤ 7955947441047^797*5000000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2101891669 5000000000 7955947441047 25000000000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1391851653/2500000000 : ℝ)^1053 ≤ (46127032572189/100000000000000 : ℝ)^797 := by
    have hnat : (1391851653 : ℕ)^1053*100000000000000^797 ≤ 46127032572189^797*2500000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1391851653 2500000000 46127032572189 100000000000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (796092447/2500000000 : ℝ)^1053 ≤ (22049177650577/100000000000000 : ℝ)^797 := by
    have hnat : (796092447 : ℕ)^1053*100000000000000^797 ≤ 22049177650577^797*2500000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      796092447 2500000000 22049177650577 100000000000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (1053/256 : ℝ)) 1053 797 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2101891669/5000000000 : ℝ), (1391851653/2500000000 : ℝ), (796092447/2500000000 : ℝ)] ![(7955947441047/25000000000000 : ℝ), (46127032572189/100000000000000 : ℝ), (22049177650577/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2101891669/5000000000 : ℝ)|^1053 ≤ (7955947441047/25000000000000 : ℝ)^797
        have hw : |(2101891669/5000000000 : ℝ)|=(2101891669/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1391851653/2500000000 : ℝ)|^1053 ≤ (46127032572189/100000000000000 : ℝ)^797
        have hw : |(1391851653/2500000000 : ℝ)|=(1391851653/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(796092447/2500000000 : ℝ)|^1053 ≤ (22049177650577/100000000000000 : ℝ)^797
        have hw : |(796092447/2500000000 : ℝ)|=(796092447/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1231_s0 (p A d : ℝ) (hA : A ≤ 3) (hpa : (8423/2048 : ℝ) ≤ p) (hpb : p ≤ (1053/256 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (151213139/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2/5 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (0 : ℝ)*pair X i i ≤ pair X i h) :
    (387/50000 : ℝ)*pair X 0 0 ≤ pair X 0 1 ∧ pair X 0 1 ≤ (27477/100000 : ℝ)*pair X 0 0 := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (2/5 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (0 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (2/5 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (0 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (2/5 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (0 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (2/5 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (0 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (2/5 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (0 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (2/5 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (0 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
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
  have base1 : ((1 : ℝ)*N 0+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 0]
  have base19 : ((1 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    linarith only [(f.coord 1 2).2]
  have base23 : ((1 : ℝ)*X 2 1+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    linarith only [(f.coord 2 1).2]
  have base24 : ((-1 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    linarith only [(f.coord 2 2).1]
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
  have hpowlo : (0 : ℝ) ^ (8423/2048 : ℝ) ≤ (0 : ℝ) := by
    have hpowers : (0 : ℝ)^8423 ≤ (0 : ℝ)^2048 := by
      have hnat : (0 : ℕ)^8423*1^2048 ≤ 0^2048*1^8423 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        0 1 0 1 8423 2048 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (0 : ℝ)) (X := (0 : ℝ)) (by norm_num) (by norm_num) 8423 2048 (by norm_num) hpowers
    exact h
  have hpowhi : (2/5 : ℝ) ^ (8423/2048 : ℝ) ≤ (1154317114248009611/50000000000000000000 : ℝ) := by
    have hpowers : (2/5 : ℝ)^8423 ≤ (1154317114248009611/50000000000000000000 : ℝ)^2048 := by
      have hnat : (2 : ℕ)^8423*50000000000000000000^2048 ≤ 1154317114248009611^2048*5^8423 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2 5 1154317114248009611 50000000000000000000 8423 2048 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (2/5 : ℝ)) (X := (1154317114248009611/50000000000000000000 : ℝ)) (by norm_num) (by norm_num) 8423 2048 (by norm_num) hpowers
    exact h
  have hcorner00 : (1 : ℝ) ≤ (1 : ℝ) ^ (8423/2048 : ℝ) := by
    have hpowers : (1 : ℝ)^2048 ≤ (1 : ℝ)^8423 := by
      have hnat : (1 : ℕ)^2048*1^8423 ≤ 1^8423*1^2048 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1 1 1 1 2048 8423 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (1 : ℝ)) (X := (1 : ℝ)) (by norm_num) 8423 2048 (by norm_num) hpowers
    exact h
  have hcorner10 : (51154317114248009611/50000000000000000000 : ℝ) ≤ (10055649123022059/10000000000000000 : ℝ) ^ (8423/2048 : ℝ) := by
    have hpowers : (51154317114248009611/50000000000000000000 : ℝ)^2048 ≤ (10055649123022059/10000000000000000 : ℝ)^8423 := by
      have hnat : (51154317114248009611 : ℕ)^2048*10000000000000000^8423 ≤ 10055649123022059^8423*50000000000000000000^2048 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        51154317114248009611 50000000000000000000 10055649123022059 10000000000000000 2048 8423 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10055649123022059/10000000000000000 : ℝ)) (X := (51154317114248009611/50000000000000000000 : ℝ)) (by norm_num) 8423 2048 (by norm_num) hpowers
    exact h
  have hcorner11 : (26154317114248009611/25000000000000000000 : ℝ) ≤ (5055649123022059/5000000000000000 : ℝ) ^ (8423/2048 : ℝ) := by
    have hpowers : (26154317114248009611/25000000000000000000 : ℝ)^2048 ≤ (5055649123022059/5000000000000000 : ℝ)^8423 := by
      have hnat : (26154317114248009611 : ℕ)^2048*5000000000000000^8423 ≤ 5055649123022059^8423*25000000000000000000^2048 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        26154317114248009611 25000000000000000000 5055649123022059 5000000000000000 2048 8423 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5055649123022059/5000000000000000 : ℝ)) (X := (26154317114248009611/25000000000000000000 : ℝ)) (by norm_num) 8423 2048 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(0 : ℝ) ≤ ((1 : ℝ)+2*(55649123022059/4000000000000000 : ℝ)*(0 : ℝ))^(8423/2048 : ℝ) := by
    rw [show (1 : ℝ)+2*(55649123022059/4000000000000000 : ℝ)*(0 : ℝ)=(1 : ℝ) by norm_num, show 1+2*(0 : ℝ)=(1 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(1154317114248009611/50000000000000000000 : ℝ)+(0 : ℝ) ≤ ((1 : ℝ)+(55649123022059/4000000000000000 : ℝ)*((2/5 : ℝ)+(0 : ℝ)))^(8423/2048 : ℝ) := by
    rw [show (1 : ℝ)+(55649123022059/4000000000000000 : ℝ)*((2/5 : ℝ)+(0 : ℝ))=(10055649123022059/10000000000000000 : ℝ) by norm_num, show 1+(1154317114248009611/50000000000000000000 : ℝ)+(0 : ℝ)=(51154317114248009611/50000000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(1154317114248009611/50000000000000000000 : ℝ) ≤ ((1 : ℝ)+2*(55649123022059/4000000000000000 : ℝ)*(2/5 : ℝ))^(8423/2048 : ℝ) := by
    rw [show (1 : ℝ)+2*(55649123022059/4000000000000000 : ℝ)*(2/5 : ℝ)=(5055649123022059/5000000000000000 : ℝ) by norm_num, show 1+2*(1154317114248009611/50000000000000000000 : ℝ)=(26154317114248009611/25000000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (1 : ℝ)*(X 1 0+X 2 0)+(55649123022059/4000000000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (8423/2048 : ℝ)) (lo := (0 : ℝ)) (hi := (2/5 : ℝ)) (c := (1 : ℝ)) (alpha := (55649123022059/4000000000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (1 : ℝ)*(X 0 1+X 2 1)+(55649123022059/4000000000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (8423/2048 : ℝ)) (lo := (0 : ℝ)) (hi := (2/5 : ℝ)) (c := (1 : ℝ)) (alpha := (55649123022059/4000000000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (1 : ℝ)*(X 0 2+X 1 2)+(55649123022059/4000000000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (8423/2048 : ℝ)) (lo := (0 : ℝ)) (hi := (2/5 : ℝ)) (c := (1 : ℝ)) (alpha := (55649123022059/4000000000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-1863958971/10000000000 : ℝ)*X 0 0+(1508496987/2500000000 : ℝ)*X 0 1+(4791624101/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1231_s0_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((344486201/625000000 : ℝ)*X 1 0+(-2574485657/10000000000 : ℝ)*X 1 1+(1197906013/2500000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1231_s0_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((1377944789/2500000000 : ℝ)*X 2 0+(4791624117/10000000000 : ℝ)*X 2 1+(-2574485653/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1231_s0_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((838777369/2000000000 : ℝ)*X 0 0+(194831797/625000000 : ℝ)*X 0 1+(2816089757/5000000000 : ℝ)*X 0 2+(838777369/2000000000 : ℝ)*X 1 0+(194831797/625000000 : ℝ)*X 1 1+(2816089757/5000000000 : ℝ)*X 1 2+(838777369/2000000000 : ℝ)*X 2 0+(194831797/625000000 : ℝ)*X 2 1+(2816089757/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1231_s0_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-373769561/2000000000 : ℝ)*X 0 0+(120590619/250000000 : ℝ)*X 0 1+(3000428293/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1231_s0_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((1293449113/2500000000 : ℝ)*X 1 0+(-341312767/2500000000 : ℝ)*X 1 1+(1500214683/2500000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1231_s0_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((5173797251/10000000000 : ℝ)*X 2 0+(6000857087/10000000000 : ℝ)*X 2 1+(-1365252489/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1231_s0_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((2101891669/5000000000 : ℝ)*X 0 0+(1391851653/2500000000 : ℝ)*X 0 1+(796092447/2500000000 : ℝ)*X 0 2+(2101891669/5000000000 : ℝ)*X 1 0+(1391851653/2500000000 : ℝ)*X 1 1+(796092447/2500000000 : ℝ)*X 1 2+(2101891669/5000000000 : ℝ)*X 2 0+(1391851653/2500000000 : ℝ)*X 2 1+(796092447/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1231_s0_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  simp only [pair0,Pi.add_apply]
  constructor
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (80838666773058944493123/12500000000000000000000000000 : ℝ) := by norm_num
    linear_combination (77671323/100000000000000 : ℝ)*(base1) + (24660387/1562500000000 : ℝ)*(base19) + (146319519/10000000000000 : ℝ)*(base23) + (106307351/100000000000000 : ℝ)*(base24) + (2784899/781250000000 : ℝ)*(upper3) + (150320667136601/25000000000000 : ℝ)*(major0) + (150320667136601/25000000000000 : ℝ)*(major1) + (150320667136601/25000000000000 : ℝ)*(major2) + (40246126056317/5000000000000 : ℝ)*(sp0) + (804924374782023/100000000000000 : ℝ)*(sp1) + (3219697534177/400000000000 : ℝ)*(sp2) + (79527270761833/20000000000000 : ℝ)*(sp3) + (3509591773/100000000000000 : ℝ)*(sp4) + (2736995741/100000000000000 : ℝ)*(sp7) + (99409792119057/25000000000000 : ℝ)*(f.failure) + (804925953046791/100000000000000 : ℝ)*(f.sum) + (61662384618541/50000000000000000000000000000 : ℝ)*base66 + (617247152081459/100000000000000000000000000000 : ℝ)*base67 + (681256685681459/100000000000000000000000000000 : ℝ)*base69 + (307594104181459/100000000000000000000000000000 : ℝ)*base71 + (23616916231459/50000000000000000000000000000 : ℝ)*base73 + (73693697881459/100000000000000000000000000000 : ℝ)*base75 + (542412200981459/100000000000000000000000000000 : ℝ)*base77 + (461624407081459/100000000000000000000000000000 : ℝ)*base79 + (111053615881459/50000000000000000000000000000 : ℝ)*base81 + (1/100000000000000 : ℝ)*base84 + (29310077/2500000000000000000000 : ℝ)*base90 + (29310077/2500000000000000000000 : ℝ)*base92 + (29310077/2500000000000000000000 : ℝ)*base94 + (1/100000000000000 : ℝ)*base95 + hcertificate_margin
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (172453487419002368948589/100000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (41515559/100000000000000 : ℝ)*(base1) + (254339607/50000000000000 : ℝ)*(base19) + (302553823/50000000000000 : ℝ)*(base23) + (4169251/3125000000000 : ℝ)*(upper3) + (634541795655443/100000000000000 : ℝ)*(major0) + (634541795655443/100000000000000 : ℝ)*(major1) + (634541795655443/100000000000000 : ℝ)*(major2) + (1880453371/100000000000000 : ℝ)*(sp1) + (1348451593/100000000000000 : ℝ)*(sp2) + (480913767/100000000000000 : ℝ)*(sp3) + (849449540990311/100000000000000 : ℝ)*(sp4) + (424723555171083/50000000000000 : ℝ)*(sp5) + (849447545915513/100000000000000 : ℝ)*(sp6) + (419633511922307/100000000000000 : ℝ)*(sp7) + (419634034351633/100000000000000 : ℝ)*(f.failure) + (849449499474751/100000000000000 : ℝ)*(f.sum) + (114757147217137/200000000000000000000000000000 : ℝ)*base65 + (487323641217137/400000000000000000000000000000 : ℝ)*base67 + (1404830507582863/400000000000000000000000000000 : ℝ)*base70 + (1006777632817137/400000000000000000000000000000 : ℝ)*base71 + (95646925817137/200000000000000000000000000000 : ℝ)*base73 + (2286995669217137/400000000000000000000000000000 : ℝ)*base75 + (80549608382863/400000000000000000000000000000 : ℝ)*base78 + (1025140180417137/400000000000000000000000000000 : ℝ)*base79 + (601717761182863/200000000000000000000000000000 : ℝ)*base82 + (1/100000000000000 : ℝ)*base83 + (1/100000000000000 : ℝ)*base87 + (44294013/10000000000000000000000 : ℝ)*base90 + (44294013/10000000000000000000000 : ℝ)*base92 + (44294013/10000000000000000000000 : ℝ)*base94 + hcertificate_margin
theorem rectangle_w1231_s0 (p A d : ℝ) (hA : A ≤ 3) (hpa : (8423/2048 : ℝ) ≤ p) (hpb : p ≤ (1053/256 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (151213139/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2/5 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (0 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (387/50000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (27477/100000 : ℝ)*pair X i i := by
  exact frame_interval_of_base (base_rectangle_w1231_s0 p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 40000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle HlawkaSchatten.DiagonalCutoff6
theorem support_rectangle_w1231_s1_0 (p : ℝ) (hpa : (8423/2048 : ℝ) ≤ p) (hpb : p ≤ (1053/256 : ℝ)) (x : Fin 3 → ℝ) :
    (-1031087157/5000000000 : ℝ)*x 0 + (2839183573/5000000000 : ℝ)*x 1 + (5020364587/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1031087157/5000000000 : ℝ)^1053 ≤ (3104728257789/25000000000000 : ℝ)^797 := by
    have hnat : (1031087157 : ℕ)^1053*25000000000000^797 ≤ 3104728257789^797*5000000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1031087157 5000000000 3104728257789 25000000000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2839183573/5000000000 : ℝ)^1053 ≤ (4734552508267/10000000000000 : ℝ)^797 := by
    have hnat : (2839183573 : ℕ)^1053*10000000000000^797 ≤ 4734552508267^797*5000000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2839183573 5000000000 4734552508267 10000000000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5020364587/10000000000 : ℝ)^1053 ≤ (40235561867917/100000000000000 : ℝ)^797 := by
    have hnat : (5020364587 : ℕ)^1053*100000000000000^797 ≤ 40235561867917^797*10000000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5020364587 10000000000 40235561867917 100000000000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (1053/256 : ℝ)) 1053 797 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1031087157/5000000000 : ℝ), (2839183573/5000000000 : ℝ), (5020364587/10000000000 : ℝ)] ![(3104728257789/25000000000000 : ℝ), (4734552508267/10000000000000 : ℝ), (40235561867917/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1031087157/5000000000 : ℝ)|^1053 ≤ (3104728257789/25000000000000 : ℝ)^797
        have hw : |(-1031087157/5000000000 : ℝ)|=(1031087157/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2839183573/5000000000 : ℝ)|^1053 ≤ (4734552508267/10000000000000 : ℝ)^797
        have hw : |(2839183573/5000000000 : ℝ)|=(2839183573/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5020364587/10000000000 : ℝ)|^1053 ≤ (40235561867917/100000000000000 : ℝ)^797
        have hw : |(5020364587/10000000000 : ℝ)|=(5020364587/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1231_s1_1 (p : ℝ) (hpa : (8423/2048 : ℝ) ≤ p) (hpb : p ≤ (1053/256 : ℝ)) (x : Fin 3 → ℝ) :
    (2707126803/5000000000 : ℝ)*x 0 + (-483140247/2000000000 : ℝ)*x 1 + (1255091173/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2707126803/5000000000 : ℝ)^1053 ≤ (44458006745361/100000000000000 : ℝ)^797 := by
    have hnat : (2707126803 : ℕ)^1053*100000000000000^797 ≤ 44458006745361^797*5000000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2707126803 5000000000 44458006745361 100000000000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (483140247/2000000000 : ℝ)^1053 ≤ (3061286053369/20000000000000 : ℝ)^797 := by
    have hnat : (483140247 : ℕ)^1053*20000000000000^797 ≤ 3061286053369^797*2000000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      483140247 2000000000 3061286053369 20000000000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1255091173/2500000000 : ℝ)^1053 ≤ (40235562979737/100000000000000 : ℝ)^797 := by
    have hnat : (1255091173 : ℕ)^1053*100000000000000^797 ≤ 40235562979737^797*2500000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1255091173 2500000000 40235562979737 100000000000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (1053/256 : ℝ)) 1053 797 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2707126803/5000000000 : ℝ), (-483140247/2000000000 : ℝ), (1255091173/2500000000 : ℝ)] ![(44458006745361/100000000000000 : ℝ), (3061286053369/20000000000000 : ℝ), (40235562979737/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2707126803/5000000000 : ℝ)|^1053 ≤ (44458006745361/100000000000000 : ℝ)^797
        have hw : |(2707126803/5000000000 : ℝ)|=(2707126803/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-483140247/2000000000 : ℝ)|^1053 ≤ (3061286053369/20000000000000 : ℝ)^797
        have hw : |(-483140247/2000000000 : ℝ)|=(483140247/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1255091173/2500000000 : ℝ)|^1053 ≤ (40235562979737/100000000000000 : ℝ)^797
        have hw : |(1255091173/2500000000 : ℝ)|=(1255091173/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1231_s1_2 (p : ℝ) (hpa : (8423/2048 : ℝ) ≤ p) (hpb : p ≤ (1053/256 : ℝ)) (x : Fin 3 → ℝ) :
    (5414253719/10000000000 : ℝ)*x 0 + (5020364623/10000000000 : ℝ)*x 1 + (-96628047/400000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5414253719/10000000000 : ℝ)^1053 ≤ (1778320318851/4000000000000 : ℝ)^797 := by
    have hnat : (5414253719 : ℕ)^1053*4000000000000^797 ≤ 1778320318851^797*10000000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5414253719 10000000000 1778320318851 4000000000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5020364623/10000000000 : ℝ)^1053 ≤ (40235562249113/100000000000000 : ℝ)^797 := by
    have hnat : (5020364623 : ℕ)^1053*100000000000000^797 ≤ 40235562249113^797*10000000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5020364623 10000000000 40235562249113 100000000000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (96628047/400000000 : ℝ)^1053 ≤ (7653214882279/50000000000000 : ℝ)^797 := by
    have hnat : (96628047 : ℕ)^1053*50000000000000^797 ≤ 7653214882279^797*400000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      96628047 400000000 7653214882279 50000000000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (1053/256 : ℝ)) 1053 797 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5414253719/10000000000 : ℝ), (5020364623/10000000000 : ℝ), (-96628047/400000000 : ℝ)] ![(1778320318851/4000000000000 : ℝ), (40235562249113/100000000000000 : ℝ), (7653214882279/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5414253719/10000000000 : ℝ)|^1053 ≤ (1778320318851/4000000000000 : ℝ)^797
        have hw : |(5414253719/10000000000 : ℝ)|=(5414253719/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5020364623/10000000000 : ℝ)|^1053 ≤ (40235562249113/100000000000000 : ℝ)^797
        have hw : |(5020364623/10000000000 : ℝ)|=(5020364623/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-96628047/400000000 : ℝ)|^1053 ≤ (7653214882279/50000000000000 : ℝ)^797
        have hw : |(-96628047/400000000 : ℝ)|=(96628047/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1231_s1_3 (p : ℝ) (hpa : (8423/2048 : ℝ) ≤ p) (hpb : p ≤ (1053/256 : ℝ)) (x : Fin 3 → ℝ) :
    (2154905797/5000000000 : ℝ)*x 0 + (1846736141/5000000000 : ℝ)*x 1 + (2512721539/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2154905797/5000000000 : ℝ)^1053 ≤ (6577708615437/20000000000000 : ℝ)^797 := by
    have hnat : (2154905797 : ℕ)^1053*20000000000000^797 ≤ 6577708615437^797*5000000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2154905797 5000000000 6577708615437 20000000000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1846736141/5000000000 : ℝ)^1053 ≤ (26822111419311/100000000000000 : ℝ)^797 := by
    have hnat : (1846736141 : ℕ)^1053*100000000000000^797 ≤ 26822111419311^797*5000000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1846736141 5000000000 26822111419311 100000000000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2512721539/5000000000 : ℝ)^1053 ≤ (314760511677/781250000000 : ℝ)^797 := by
    have hnat : (2512721539 : ℕ)^1053*781250000000^797 ≤ 314760511677^797*5000000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2512721539 5000000000 314760511677 781250000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (1053/256 : ℝ)) 1053 797 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2154905797/5000000000 : ℝ), (1846736141/5000000000 : ℝ), (2512721539/5000000000 : ℝ)] ![(6577708615437/20000000000000 : ℝ), (26822111419311/100000000000000 : ℝ), (314760511677/781250000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2154905797/5000000000 : ℝ)|^1053 ≤ (6577708615437/20000000000000 : ℝ)^797
        have hw : |(2154905797/5000000000 : ℝ)|=(2154905797/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1846736141/5000000000 : ℝ)|^1053 ≤ (26822111419311/100000000000000 : ℝ)^797
        have hw : |(1846736141/5000000000 : ℝ)|=(1846736141/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2512721539/5000000000 : ℝ)|^1053 ≤ (314760511677/781250000000 : ℝ)^797
        have hw : |(2512721539/5000000000 : ℝ)|=(2512721539/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1231_s1_4 (p : ℝ) (hpa : (8423/2048 : ℝ) ≤ p) (hpb : p ≤ (1053/256 : ℝ)) (x : Fin 3 → ℝ) :
    (-206286443/1000000000 : ℝ)*x 0 + (5029045387/10000000000 : ℝ)*x 1 + (5669520043/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (206286443/1000000000 : ℝ)^1053 ≤ (12424404312537/100000000000000 : ℝ)^797 := by
    have hnat : (206286443 : ℕ)^1053*100000000000000^797 ≤ 12424404312537^797*1000000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      206286443 1000000000 12424404312537 100000000000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5029045387/10000000000 : ℝ)^1053 ≤ (10081876560093/25000000000000 : ℝ)^797 := by
    have hnat : (5029045387 : ℕ)^1053*25000000000000^797 ≤ 10081876560093^797*10000000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5029045387 10000000000 10081876560093 25000000000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5669520043/10000000000 : ℝ)^1053 ≤ (47248089434513/100000000000000 : ℝ)^797 := by
    have hnat : (5669520043 : ℕ)^1053*100000000000000^797 ≤ 47248089434513^797*10000000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5669520043 10000000000 47248089434513 100000000000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (1053/256 : ℝ)) 1053 797 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-206286443/1000000000 : ℝ), (5029045387/10000000000 : ℝ), (5669520043/10000000000 : ℝ)] ![(12424404312537/100000000000000 : ℝ), (10081876560093/25000000000000 : ℝ), (47248089434513/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-206286443/1000000000 : ℝ)|^1053 ≤ (12424404312537/100000000000000 : ℝ)^797
        have hw : |(-206286443/1000000000 : ℝ)|=(206286443/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5029045387/10000000000 : ℝ)|^1053 ≤ (10081876560093/25000000000000 : ℝ)^797
        have hw : |(5029045387/10000000000 : ℝ)|=(5029045387/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5669520043/10000000000 : ℝ)|^1053 ≤ (47248089434513/100000000000000 : ℝ)^797
        have hw : |(5669520043/10000000000 : ℝ)|=(5669520043/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1231_s1_5 (p : ℝ) (hpa : (8423/2048 : ℝ) ≤ p) (hpb : p ≤ (1053/256 : ℝ)) (x : Fin 3 → ℝ) :
    (1311205283/2500000000 : ℝ)*x 0 + (-441636299/2500000000 : ℝ)*x 1 + (283476017/500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1311205283/2500000000 : ℝ)^1053 ≤ (42629173318927/100000000000000 : ℝ)^797 := by
    have hnat : (1311205283 : ℕ)^1053*100000000000000^797 ≤ 42629173318927^797*2500000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1311205283 2500000000 42629173318927 100000000000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (441636299/2500000000 : ℝ)^1053 ≤ (10122733959043/100000000000000 : ℝ)^797 := by
    have hnat : (441636299 : ℕ)^1053*100000000000000^797 ≤ 10122733959043^797*2500000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      441636299 2500000000 10122733959043 100000000000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (283476017/500000000 : ℝ)^1053 ≤ (47248092704639/100000000000000 : ℝ)^797 := by
    have hnat : (283476017 : ℕ)^1053*100000000000000^797 ≤ 47248092704639^797*500000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      283476017 500000000 47248092704639 100000000000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (1053/256 : ℝ)) 1053 797 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1311205283/2500000000 : ℝ), (-441636299/2500000000 : ℝ), (283476017/500000000 : ℝ)] ![(42629173318927/100000000000000 : ℝ), (10122733959043/100000000000000 : ℝ), (47248092704639/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1311205283/2500000000 : ℝ)|^1053 ≤ (42629173318927/100000000000000 : ℝ)^797
        have hw : |(1311205283/2500000000 : ℝ)|=(1311205283/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-441636299/2500000000 : ℝ)|^1053 ≤ (10122733959043/100000000000000 : ℝ)^797
        have hw : |(-441636299/2500000000 : ℝ)|=(441636299/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(283476017/500000000 : ℝ)|^1053 ≤ (47248092704639/100000000000000 : ℝ)^797
        have hw : |(283476017/500000000 : ℝ)|=(283476017/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1231_s1_6 (p : ℝ) (hpa : (8423/2048 : ℝ) ≤ p) (hpb : p ≤ (1053/256 : ℝ)) (x : Fin 3 → ℝ) :
    (5244821443/10000000000 : ℝ)*x 0 + (566952109/1000000000 : ℝ)*x 1 + (-353308733/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5244821443/10000000000 : ℝ)^1053 ≤ (42629176658621/100000000000000 : ℝ)^797 := by
    have hnat : (5244821443 : ℕ)^1053*100000000000000^797 ≤ 42629176658621^797*10000000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5244821443 10000000000 42629176658621 100000000000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (566952109/1000000000 : ℝ)^1053 ≤ (47248100962533/100000000000000 : ℝ)^797 := by
    have hnat : (566952109 : ℕ)^1053*100000000000000^797 ≤ 47248100962533^797*1000000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      566952109 1000000000 47248100962533 100000000000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (353308733/2000000000 : ℝ)^1053 ≤ (5061361184057/50000000000000 : ℝ)^797 := by
    have hnat : (353308733 : ℕ)^1053*50000000000000^797 ≤ 5061361184057^797*2000000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      353308733 2000000000 5061361184057 50000000000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (1053/256 : ℝ)) 1053 797 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5244821443/10000000000 : ℝ), (566952109/1000000000 : ℝ), (-353308733/2000000000 : ℝ)] ![(42629176658621/100000000000000 : ℝ), (47248100962533/100000000000000 : ℝ), (5061361184057/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5244821443/10000000000 : ℝ)|^1053 ≤ (42629176658621/100000000000000 : ℝ)^797
        have hw : |(5244821443/10000000000 : ℝ)|=(5244821443/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(566952109/1000000000 : ℝ)|^1053 ≤ (47248100962533/100000000000000 : ℝ)^797
        have hw : |(566952109/1000000000 : ℝ)|=(566952109/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-353308733/2000000000 : ℝ)|^1053 ≤ (5061361184057/50000000000000 : ℝ)^797
        have hw : |(-353308733/2000000000 : ℝ)|=(353308733/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1231_s1_7 (p : ℝ) (hpa : (8423/2048 : ℝ) ≤ p) (hpb : p ≤ (1053/256 : ℝ)) (x : Fin 3 → ℝ) :
    (134725213/312500000 : ℝ)*x 0 + (5007871583/10000000000 : ℝ)*x 1 + (463922459/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (134725213/312500000 : ℝ)^1053 ≤ (6580522150221/20000000000000 : ℝ)^797 := by
    have hnat : (134725213 : ℕ)^1053*20000000000000^797 ≤ 6580522150221^797*312500000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      134725213 312500000 6580522150221 20000000000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5007871583/10000000000 : ℝ)^1053 ≤ (20051664709353/50000000000000 : ℝ)^797 := by
    have hnat : (5007871583 : ℕ)^1053*50000000000000^797 ≤ 20051664709353^797*10000000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5007871583 10000000000 20051664709353 50000000000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (463922459/1250000000 : ℝ)^1053 ≤ (6748514953651/25000000000000 : ℝ)^797 := by
    have hnat : (463922459 : ℕ)^1053*25000000000000^797 ≤ 6748514953651^797*1250000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      463922459 1250000000 6748514953651 25000000000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (1053/256 : ℝ)) 1053 797 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(134725213/312500000 : ℝ), (5007871583/10000000000 : ℝ), (463922459/1250000000 : ℝ)] ![(6580522150221/20000000000000 : ℝ), (20051664709353/50000000000000 : ℝ), (6748514953651/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(134725213/312500000 : ℝ)|^1053 ≤ (6580522150221/20000000000000 : ℝ)^797
        have hw : |(134725213/312500000 : ℝ)|=(134725213/312500000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5007871583/10000000000 : ℝ)|^1053 ≤ (20051664709353/50000000000000 : ℝ)^797
        have hw : |(5007871583/10000000000 : ℝ)|=(5007871583/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(463922459/1250000000 : ℝ)|^1053 ≤ (6748514953651/25000000000000 : ℝ)^797
        have hw : |(463922459/1250000000 : ℝ)|=(463922459/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1231_s1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (8423/2048 : ℝ) ≤ p) (hpb : p ≤ (1053/256 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (151213139/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (27477/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (387/50000 : ℝ)*pair X i i ≤ pair X i h) :
    (6133/100000 : ℝ)*pair X 0 0 ≤ pair X 0 1 ∧ pair X 0 1 ≤ (4009/20000 : ℝ)*pair X 0 0 := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (27477/100000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (387/50000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (27477/100000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (387/50000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (27477/100000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (387/50000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (27477/100000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (387/50000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (27477/100000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (387/50000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (27477/100000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (387/50000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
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
  have base1 : ((1 : ℝ)*N 0+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 0]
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
  have hpowlo : (387/50000 : ℝ) ^ (8423/2048 : ℝ) ≤ (207409511147/100000000000000000000 : ℝ) := by
    have hpowers : (387/50000 : ℝ)^8423 ≤ (207409511147/100000000000000000000 : ℝ)^2048 := by
      have hnat : (387 : ℕ)^8423*100000000000000000000^2048 ≤ 207409511147^2048*50000^8423 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        387 50000 207409511147 100000000000000000000 8423 2048 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (387/50000 : ℝ)) (X := (207409511147/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 8423 2048 (by norm_num) hpowers
    exact h
  have hpowhi : (27477/100000 : ℝ) ^ (8423/2048 : ℝ) ≤ (246358154811396261/50000000000000000000 : ℝ) := by
    have hpowers : (27477/100000 : ℝ)^8423 ≤ (246358154811396261/50000000000000000000 : ℝ)^2048 := by
      have hnat : (27477 : ℕ)^8423*50000000000000000000^2048 ≤ 246358154811396261^2048*100000^8423 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        27477 100000 246358154811396261 50000000000000000000 8423 2048 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (27477/100000 : ℝ)) (X := (246358154811396261/50000000000000000000 : ℝ)) (by norm_num) (by norm_num) 8423 2048 (by norm_num) hpowers
    exact h
  have hcorner00 : (50000000207409511147/50000000000000000000 : ℝ) ≤ (10000000010086067/10000000000000000 : ℝ) ^ (8423/2048 : ℝ) := by
    have hpowers : (50000000207409511147/50000000000000000000 : ℝ)^2048 ≤ (10000000010086067/10000000000000000 : ℝ)^8423 := by
      have hnat : (50000000207409511147 : ℕ)^2048*10000000000000000^8423 ≤ 10000000010086067^8423*50000000000000000000^2048 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50000000207409511147 50000000000000000000 10000000010086067 10000000000000000 2048 8423 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10000000010086067/10000000000000000 : ℝ)) (X := (50000000207409511147/50000000000000000000 : ℝ)) (by norm_num) 8423 2048 (by norm_num) hpowers
    exact h
  have hcorner10 : (100492716517032303669/100000000000000000000 : ℝ) ≤ (5005978910856793/5000000000000000 : ℝ) ^ (8423/2048 : ℝ) := by
    have hpowers : (100492716517032303669/100000000000000000000 : ℝ)^2048 ≤ (5005978910856793/5000000000000000 : ℝ)^8423 := by
      have hnat : (100492716517032303669 : ℕ)^2048*5000000000000000^8423 ≤ 5005978910856793^8423*100000000000000000000^2048 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        100492716517032303669 100000000000000000000 5005978910856793 5000000000000000 2048 8423 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5005978910856793/5000000000000000 : ℝ)) (X := (100492716517032303669/100000000000000000000 : ℝ)) (by norm_num) 8423 2048 (by norm_num) hpowers
    exact h
  have hcorner11 : (25246358154811396261/25000000000000000000 : ℝ) ≤ (2004783126668221/2000000000000000 : ℝ) ^ (8423/2048 : ℝ) := by
    have hpowers : (25246358154811396261/25000000000000000000 : ℝ)^2048 ≤ (2004783126668221/2000000000000000 : ℝ)^8423 := by
      have hnat : (25246358154811396261 : ℕ)^2048*2000000000000000^8423 ≤ 2004783126668221^8423*25000000000000000000^2048 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        25246358154811396261 25000000000000000000 2004783126668221 2000000000000000 2048 8423 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2004783126668221/2000000000000000 : ℝ)) (X := (25246358154811396261/25000000000000000000 : ℝ)) (by norm_num) 8423 2048 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(207409511147/100000000000000000000 : ℝ) ≤ ((229984056483142849/230000000000000000 : ℝ)+2*(1328645736391/296700000000000 : ℝ)*(387/50000 : ℝ))^(8423/2048 : ℝ) := by
    rw [show (229984056483142849/230000000000000000 : ℝ)+2*(1328645736391/296700000000000 : ℝ)*(387/50000 : ℝ)=(10000000010086067/10000000000000000 : ℝ) by norm_num, show 1+2*(207409511147/100000000000000000000 : ℝ)=(50000000207409511147/50000000000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(246358154811396261/50000000000000000000 : ℝ)+(207409511147/100000000000000000000 : ℝ) ≤ ((229984056483142849/230000000000000000 : ℝ)+(1328645736391/296700000000000 : ℝ)*((27477/100000 : ℝ)+(387/50000 : ℝ)))^(8423/2048 : ℝ) := by
    rw [show (229984056483142849/230000000000000000 : ℝ)+(1328645736391/296700000000000 : ℝ)*((27477/100000 : ℝ)+(387/50000 : ℝ))=(5005978910856793/5000000000000000 : ℝ) by norm_num, show 1+(246358154811396261/50000000000000000000 : ℝ)+(207409511147/100000000000000000000 : ℝ)=(100492716517032303669/100000000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(246358154811396261/50000000000000000000 : ℝ) ≤ ((229984056483142849/230000000000000000 : ℝ)+2*(1328645736391/296700000000000 : ℝ)*(27477/100000 : ℝ))^(8423/2048 : ℝ) := by
    rw [show (229984056483142849/230000000000000000 : ℝ)+2*(1328645736391/296700000000000 : ℝ)*(27477/100000 : ℝ)=(2004783126668221/2000000000000000 : ℝ) by norm_num, show 1+2*(246358154811396261/50000000000000000000 : ℝ)=(25246358154811396261/25000000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (229984056483142849/230000000000000000 : ℝ)*(X 1 0+X 2 0)+(1328645736391/296700000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (8423/2048 : ℝ)) (lo := (387/50000 : ℝ)) (hi := (27477/100000 : ℝ)) (c := (229984056483142849/230000000000000000 : ℝ)) (alpha := (1328645736391/296700000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (229984056483142849/230000000000000000 : ℝ)*(X 0 1+X 2 1)+(1328645736391/296700000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (8423/2048 : ℝ)) (lo := (387/50000 : ℝ)) (hi := (27477/100000 : ℝ)) (c := (229984056483142849/230000000000000000 : ℝ)) (alpha := (1328645736391/296700000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (229984056483142849/230000000000000000 : ℝ)*(X 0 2+X 1 2)+(1328645736391/296700000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (8423/2048 : ℝ)) (lo := (387/50000 : ℝ)) (hi := (27477/100000 : ℝ)) (c := (229984056483142849/230000000000000000 : ℝ)) (alpha := (1328645736391/296700000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-1031087157/5000000000 : ℝ)*X 0 0+(2839183573/5000000000 : ℝ)*X 0 1+(5020364587/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1231_s1_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((2707126803/5000000000 : ℝ)*X 1 0+(-483140247/2000000000 : ℝ)*X 1 1+(1255091173/2500000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1231_s1_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((5414253719/10000000000 : ℝ)*X 2 0+(5020364623/10000000000 : ℝ)*X 2 1+(-96628047/400000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1231_s1_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((2154905797/5000000000 : ℝ)*X 0 0+(1846736141/5000000000 : ℝ)*X 0 1+(2512721539/5000000000 : ℝ)*X 0 2+(2154905797/5000000000 : ℝ)*X 1 0+(1846736141/5000000000 : ℝ)*X 1 1+(2512721539/5000000000 : ℝ)*X 1 2+(2154905797/5000000000 : ℝ)*X 2 0+(1846736141/5000000000 : ℝ)*X 2 1+(2512721539/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1231_s1_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-206286443/1000000000 : ℝ)*X 0 0+(5029045387/10000000000 : ℝ)*X 0 1+(5669520043/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1231_s1_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((1311205283/2500000000 : ℝ)*X 1 0+(-441636299/2500000000 : ℝ)*X 1 1+(283476017/500000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1231_s1_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((5244821443/10000000000 : ℝ)*X 2 0+(566952109/1000000000 : ℝ)*X 2 1+(-353308733/2000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1231_s1_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((134725213/312500000 : ℝ)*X 0 0+(5007871583/10000000000 : ℝ)*X 0 1+(463922459/1250000000 : ℝ)*X 0 2+(134725213/312500000 : ℝ)*X 1 0+(5007871583/10000000000 : ℝ)*X 1 1+(463922459/1250000000 : ℝ)*X 1 2+(134725213/312500000 : ℝ)*X 2 0+(5007871583/10000000000 : ℝ)*X 2 1+(463922459/1250000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1231_s1_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  simp only [pair0,Pi.add_apply]
  constructor
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (484401471714051225377263787/61812500000000000000000000000000 : ℝ) := by norm_num
    linear_combination (17822233/20000000000000 : ℝ)*(base1) + (431949971/25000000000000 : ℝ)*(base19) + (879759359/50000000000000 : ℝ)*(base23) + (37583507/20000000000000 : ℝ)*(upper3) + (218375947/100000000000000 : ℝ)*(upper5) + (283818432234347/25000000000000 : ℝ)*(major0) + (283818432234347/25000000000000 : ℝ)*(major1) + (283818432234347/25000000000000 : ℝ)*(major2) + (759880098936663/50000000000000 : ℝ)*(sp0) + (759884148340779/50000000000000 : ℝ)*(sp1) + (379942066240681/25000000000000 : ℝ)*(sp2) + (187693033143719/25000000000000 : ℝ)*(sp3) + (9915719281/100000000000000 : ℝ)*(sp4) + (1237621601/25000000000000 : ℝ)*(sp7) + (187694293043111/25000000000000 : ℝ)*(f.failure) + (759885012240721/50000000000000 : ℝ)*(f.sum) + (36197256009491/7417500000000000000000000000 : ℝ)*base66 + (2393038490064286213/741750000000000000000000000000000 : ℝ)*base68 + (1493031939643786213/741750000000000000000000000000000 : ℝ)*base70 + (196009288489963787/741750000000000000000000000000000 : ℝ)*base71 + (52498707775841/7417500000000000000000000000 : ℝ)*base74 + (2677899451693036213/741750000000000000000000000000000 : ℝ)*base76 + (1716350095144036213/741750000000000000000000000000000 : ℝ)*base78 + (653752462465036213/741750000000000000000000000000000 : ℝ)*base80 + (5800344892447/927187500000000000000000000 : ℝ)*base82 + (23364571/2500000000000000000000 : ℝ)*base90 + (23364571/2500000000000000000000 : ℝ)*base92 + (23364571/2500000000000000000000 : ℝ)*base94 + (1/100000000000000 : ℝ)*base95 + hcertificate_margin
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (4321898613236696756765187/11500000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (367826643/50000000000000 : ℝ)*(base19) + (252386703/20000000000000 : ℝ)*(base23) + (64864009/50000000000000 : ℝ)*(upper2) + (170903001/100000000000000 : ℝ)*(upper3) + (22567011/100000000000000 : ℝ)*(upper5) + (1166326591086879/100000000000000 : ℝ)*(major0) + (1166326591086879/100000000000000 : ℝ)*(major1) + (1166326591086879/100000000000000 : ℝ)*(major2) + (373642981/12500000000000 : ℝ)*(sp1) + (1094719933/12500000000000 : ℝ)*(sp2) + (780670087378653/50000000000000 : ℝ)*(sp4) + (1561336449960171/100000000000000 : ℝ)*(sp5) + (1561330155064327/100000000000000 : ℝ)*(sp6) + (771312994889207/100000000000000 : ℝ)*(sp7) + (771312994889207/100000000000000 : ℝ)*(f.failure) + (780670087378653/50000000000000 : ℝ)*(f.sum) + (446615842177/4945000000000000000000000000 : ℝ)*base66 + (582956840167834347/989000000000000000000000000000000 : ℝ)*base68 + (397407054581165653/989000000000000000000000000000000 : ℝ)*base69 + (363682045791165653/989000000000000000000000000000000 : ℝ)*base71 + (6003653303381/2472500000000000000000000000 : ℝ)*base74 + (3903502253359165653/989000000000000000000000000000000 : ℝ)*base75 + (1671245800021834347/989000000000000000000000000000000 : ℝ)*base78 + (941733941712165653/989000000000000000000000000000000 : ℝ)*base79 + (2948212044629/2472500000000000000000000000 : ℝ)*base81 + (1/100000000000000 : ℝ)*base86 + (47690773/10000000000000000000000 : ℝ)*base89 + (47690773/10000000000000000000000 : ℝ)*base91 + (47690773/10000000000000000000000 : ℝ)*base93 + hcertificate_margin
theorem rectangle_w1231_s1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (8423/2048 : ℝ) ≤ p) (hpb : p ≤ (1053/256 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (151213139/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (27477/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (387/50000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (6133/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (4009/20000 : ℝ)*pair X i i := by
  exact frame_interval_of_base (base_rectangle_w1231_s1 p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 40000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle HlawkaSchatten.DiagonalCutoff6
theorem support_rectangle_w1231_s2_0 (p : ℝ) (hpa : (8423/2048 : ℝ) ≤ p) (hpb : p ≤ (1053/256 : ℝ)) (x : Fin 3 → ℝ) :
    (-422153781/2000000000 : ℝ)*x 0 + (5494669153/10000000000 : ℝ)*x 1 + (1034616307/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (422153781/2000000000 : ℝ)^1053 ≤ (640350848709/5000000000000 : ℝ)^797 := by
    have hnat : (422153781 : ℕ)^1053*5000000000000^797 ≤ 640350848709^797*2000000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      422153781 2000000000 640350848709 5000000000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5494669153/10000000000 : ℝ)^1053 ≤ (45332492470463/100000000000000 : ℝ)^797 := by
    have hnat : (5494669153 : ℕ)^1053*100000000000000^797 ≤ 45332492470463^797*10000000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5494669153 10000000000 45332492470463 100000000000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1034616307/2000000000 : ℝ)^1053 ≤ (10465122635229/25000000000000 : ℝ)^797 := by
    have hnat : (1034616307 : ℕ)^1053*25000000000000^797 ≤ 10465122635229^797*2000000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1034616307 2000000000 10465122635229 25000000000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (1053/256 : ℝ)) 1053 797 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-422153781/2000000000 : ℝ), (5494669153/10000000000 : ℝ), (1034616307/2000000000 : ℝ)] ![(640350848709/5000000000000 : ℝ), (45332492470463/100000000000000 : ℝ), (10465122635229/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-422153781/2000000000 : ℝ)|^1053 ≤ (640350848709/5000000000000 : ℝ)^797
        have hw : |(-422153781/2000000000 : ℝ)|=(422153781/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5494669153/10000000000 : ℝ)|^1053 ≤ (45332492470463/100000000000000 : ℝ)^797
        have hw : |(5494669153/10000000000 : ℝ)|=(5494669153/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1034616307/2000000000 : ℝ)|^1053 ≤ (10465122635229/25000000000000 : ℝ)^797
        have hw : |(1034616307/2000000000 : ℝ)|=(1034616307/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1231_s2_1 (p : ℝ) (hpa : (8423/2048 : ℝ) ≤ p) (hpb : p ≤ (1053/256 : ℝ)) (x : Fin 3 → ℝ) :
    (214805281/400000000 : ℝ)*x 0 + (-2277412979/10000000000 : ℝ)*x 1 + (5173081483/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (214805281/400000000 : ℝ)^1053 ≤ (21989984224019/50000000000000 : ℝ)^797 := by
    have hnat : (214805281 : ℕ)^1053*50000000000000^797 ≤ 21989984224019^797*400000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      214805281 400000000 21989984224019 50000000000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2277412979/10000000000 : ℝ)^1053 ≤ (14159541554331/100000000000000 : ℝ)^797 := by
    have hnat : (2277412979 : ℕ)^1053*100000000000000^797 ≤ 14159541554331^797*10000000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2277412979 10000000000 14159541554331 100000000000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5173081483/10000000000 : ℝ)^1053 ≤ (2616280624061/6250000000000 : ℝ)^797 := by
    have hnat : (5173081483 : ℕ)^1053*6250000000000^797 ≤ 2616280624061^797*10000000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5173081483 10000000000 2616280624061 6250000000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (1053/256 : ℝ)) 1053 797 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(214805281/400000000 : ℝ), (-2277412979/10000000000 : ℝ), (5173081483/10000000000 : ℝ)] ![(21989984224019/50000000000000 : ℝ), (14159541554331/100000000000000 : ℝ), (2616280624061/6250000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(214805281/400000000 : ℝ)|^1053 ≤ (21989984224019/50000000000000 : ℝ)^797
        have hw : |(214805281/400000000 : ℝ)|=(214805281/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2277412979/10000000000 : ℝ)|^1053 ≤ (14159541554331/100000000000000 : ℝ)^797
        have hw : |(-2277412979/10000000000 : ℝ)|=(2277412979/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5173081483/10000000000 : ℝ)|^1053 ≤ (2616280624061/6250000000000 : ℝ)^797
        have hw : |(5173081483/10000000000 : ℝ)|=(5173081483/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1231_s2_2 (p : ℝ) (hpa : (8423/2048 : ℝ) ≤ p) (hpb : p ≤ (1053/256 : ℝ)) (x : Fin 3 → ℝ) :
    (5370131841/10000000000 : ℝ)*x 0 + (5173081643/10000000000 : ℝ)*x 1 + (-569353253/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5370131841/10000000000 : ℝ)^1053 ≤ (439799664571/1000000000000 : ℝ)^797 := by
    have hnat : (5370131841 : ℕ)^1053*1000000000000^797 ≤ 439799664571^797*10000000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5370131841 10000000000 439799664571 1000000000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5173081643/10000000000 : ℝ)^1053 ≤ (20930245847781/50000000000000 : ℝ)^797 := by
    have hnat : (5173081643 : ℕ)^1053*50000000000000^797 ≤ 20930245847781^797*10000000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5173081643 10000000000 20930245847781 50000000000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (569353253/2500000000 : ℝ)^1053 ≤ (14159541825407/100000000000000 : ℝ)^797 := by
    have hnat : (569353253 : ℕ)^1053*100000000000000^797 ≤ 14159541825407^797*2500000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      569353253 2500000000 14159541825407 100000000000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (1053/256 : ℝ)) 1053 797 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5370131841/10000000000 : ℝ), (5173081643/10000000000 : ℝ), (-569353253/2500000000 : ℝ)] ![(439799664571/1000000000000 : ℝ), (20930245847781/50000000000000 : ℝ), (14159541825407/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5370131841/10000000000 : ℝ)|^1053 ≤ (439799664571/1000000000000 : ℝ)^797
        have hw : |(5370131841/10000000000 : ℝ)|=(5370131841/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5173081643/10000000000 : ℝ)|^1053 ≤ (20930245847781/50000000000000 : ℝ)^797
        have hw : |(5173081643/10000000000 : ℝ)|=(5173081643/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-569353253/2500000000 : ℝ)|^1053 ≤ (14159541825407/100000000000000 : ℝ)^797
        have hw : |(-569353253/2500000000 : ℝ)|=(569353253/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1231_s2_3 (p : ℝ) (hpa : (8423/2048 : ℝ) ≤ p) (hpb : p ≤ (1053/256 : ℝ)) (x : Fin 3 → ℝ) :
    (868670671/2000000000 : ℝ)*x 0 + (2014853301/5000000000 : ℝ)*x 1 + (1170171161/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (868670671/2000000000 : ℝ)^1053 ≤ (16613570308771/50000000000000 : ℝ)^797 := by
    have hnat : (868670671 : ℕ)^1053*50000000000000^797 ≤ 16613570308771^797*2000000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      868670671 2000000000 16613570308771 50000000000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2014853301/5000000000 : ℝ)^1053 ≤ (30094384719511/100000000000000 : ℝ)^797 := by
    have hnat : (2014853301 : ℕ)^1053*100000000000000^797 ≤ 30094384719511^797*5000000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2014853301 5000000000 30094384719511 100000000000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1170171161/2500000000 : ℝ)^1053 ≤ (36678474646769/100000000000000 : ℝ)^797 := by
    have hnat : (1170171161 : ℕ)^1053*100000000000000^797 ≤ 36678474646769^797*2500000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1170171161 2500000000 36678474646769 100000000000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (1053/256 : ℝ)) 1053 797 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(868670671/2000000000 : ℝ), (2014853301/5000000000 : ℝ), (1170171161/2500000000 : ℝ)] ![(16613570308771/50000000000000 : ℝ), (30094384719511/100000000000000 : ℝ), (36678474646769/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(868670671/2000000000 : ℝ)|^1053 ≤ (16613570308771/50000000000000 : ℝ)^797
        have hw : |(868670671/2000000000 : ℝ)|=(868670671/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2014853301/5000000000 : ℝ)|^1053 ≤ (30094384719511/100000000000000 : ℝ)^797
        have hw : |(2014853301/5000000000 : ℝ)|=(2014853301/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1170171161/2500000000 : ℝ)|^1053 ≤ (36678474646769/100000000000000 : ℝ)^797
        have hw : |(1170171161/2500000000 : ℝ)|=(1170171161/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1231_s2_4 (p : ℝ) (hpa : (8423/2048 : ℝ) ≤ p) (hpb : p ≤ (1053/256 : ℝ)) (x : Fin 3 → ℝ) :
    (-2110849637/10000000000 : ℝ)*x 0 + (41401317/80000000 : ℝ)*x 1 + (5492566393/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2110849637/10000000000 : ℝ)^1053 ≤ (3201916038783/25000000000000 : ℝ)^797 := by
    have hnat : (2110849637 : ℕ)^1053*25000000000000^797 ≤ 3201916038783^797*10000000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2110849637 10000000000 3201916038783 25000000000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (41401317/80000000 : ℝ)^1053 ≤ (4188276264033/10000000000000 : ℝ)^797 := by
    have hnat : (41401317 : ℕ)^1053*10000000000000^797 ≤ 4188276264033^797*80000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      41401317 80000000 4188276264033 10000000000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5492566393/10000000000 : ℝ)^1053 ≤ (45309573182991/100000000000000 : ℝ)^797 := by
    have hnat : (5492566393 : ℕ)^1053*100000000000000^797 ≤ 45309573182991^797*10000000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5492566393 10000000000 45309573182991 100000000000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (1053/256 : ℝ)) 1053 797 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-2110849637/10000000000 : ℝ), (41401317/80000000 : ℝ), (5492566393/10000000000 : ℝ)] ![(3201916038783/25000000000000 : ℝ), (4188276264033/10000000000000 : ℝ), (45309573182991/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-2110849637/10000000000 : ℝ)|^1053 ≤ (3201916038783/25000000000000 : ℝ)^797
        have hw : |(-2110849637/10000000000 : ℝ)|=(2110849637/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(41401317/80000000 : ℝ)|^1053 ≤ (4188276264033/10000000000000 : ℝ)^797
        have hw : |(41401317/80000000 : ℝ)|=(41401317/80000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5492566393/10000000000 : ℝ)|^1053 ≤ (45309573182991/100000000000000 : ℝ)^797
        have hw : |(5492566393/10000000000 : ℝ)|=(5492566393/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1231_s2_5 (p : ℝ) (hpa : (8423/2048 : ℝ) ≤ p) (hpb : p ≤ (1053/256 : ℝ)) (x : Fin 3 → ℝ) :
    (13220159/25000000 : ℝ)*x 0 + (-978963941/5000000000 : ℝ)*x 1 + (5492566433/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (13220159/25000000 : ℝ)^1053 ≤ (43094149136647/100000000000000 : ℝ)^797 := by
    have hnat : (13220159 : ℕ)^1053*100000000000000^797 ≤ 43094149136647^797*25000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      13220159 25000000 43094149136647 100000000000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (978963941/5000000000 : ℝ)^1053 ≤ (90595915833/781250000000 : ℝ)^797 := by
    have hnat : (978963941 : ℕ)^1053*781250000000^797 ≤ 90595915833^797*5000000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      978963941 5000000000 90595915833 781250000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5492566433/10000000000 : ℝ)^1053 ≤ (45309573618949/100000000000000 : ℝ)^797 := by
    have hnat : (5492566433 : ℕ)^1053*100000000000000^797 ≤ 45309573618949^797*10000000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5492566433 10000000000 45309573618949 100000000000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (1053/256 : ℝ)) 1053 797 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(13220159/25000000 : ℝ), (-978963941/5000000000 : ℝ), (5492566433/10000000000 : ℝ)] ![(43094149136647/100000000000000 : ℝ), (90595915833/781250000000 : ℝ), (45309573618949/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(13220159/25000000 : ℝ)|^1053 ≤ (43094149136647/100000000000000 : ℝ)^797
        have hw : |(13220159/25000000 : ℝ)|=(13220159/25000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-978963941/5000000000 : ℝ)|^1053 ≤ (90595915833/781250000000 : ℝ)^797
        have hw : |(-978963941/5000000000 : ℝ)|=(978963941/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5492566433/10000000000 : ℝ)|^1053 ≤ (45309573618949/100000000000000 : ℝ)^797
        have hw : |(5492566433/10000000000 : ℝ)|=(5492566433/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1231_s2_6 (p : ℝ) (hpa : (8423/2048 : ℝ) ≤ p) (hpb : p ≤ (1053/256 : ℝ)) (x : Fin 3 → ℝ) :
    (5288063777/10000000000 : ℝ)*x 0 + (5492566497/10000000000 : ℝ)*x 1 + (-39158551/200000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5288063777/10000000000 : ℝ)^1053 ≤ (43094151042393/100000000000000 : ℝ)^797 := by
    have hnat : (5288063777 : ℕ)^1053*100000000000000^797 ≤ 43094151042393^797*10000000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5288063777 10000000000 43094151042393 100000000000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5492566497/10000000000 : ℝ)^1053 ≤ (22654787158241/50000000000000 : ℝ)^797 := by
    have hnat : (5492566497 : ℕ)^1053*50000000000000^797 ≤ 22654787158241^797*10000000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5492566497 10000000000 22654787158241 50000000000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (39158551/200000000 : ℝ)^1053 ≤ (11596274628679/100000000000000 : ℝ)^797 := by
    have hnat : (39158551 : ℕ)^1053*100000000000000^797 ≤ 11596274628679^797*200000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      39158551 200000000 11596274628679 100000000000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (1053/256 : ℝ)) 1053 797 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5288063777/10000000000 : ℝ), (5492566497/10000000000 : ℝ), (-39158551/200000000 : ℝ)] ![(43094151042393/100000000000000 : ℝ), (22654787158241/50000000000000 : ℝ), (11596274628679/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5288063777/10000000000 : ℝ)|^1053 ≤ (43094151042393/100000000000000 : ℝ)^797
        have hw : |(5288063777/10000000000 : ℝ)|=(5288063777/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5492566497/10000000000 : ℝ)|^1053 ≤ (22654787158241/50000000000000 : ℝ)^797
        have hw : |(5492566497/10000000000 : ℝ)|=(5492566497/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-39158551/200000000 : ℝ)|^1053 ≤ (11596274628679/100000000000000 : ℝ)^797
        have hw : |(-39158551/200000000 : ℝ)|=(39158551/200000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1231_s2_7 (p : ℝ) (hpa : (8423/2048 : ℝ) ≤ p) (hpb : p ≤ (1053/256 : ℝ)) (x : Fin 3 → ℝ) :
    (4343516233/10000000000 : ℝ)*x 0 + (584558511/1250000000 : ℝ)*x 1 + (161358509/400000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4343516233/10000000000 : ℝ)^1053 ≤ (66457573789/200000000000 : ℝ)^797 := by
    have hnat : (4343516233 : ℕ)^1053*200000000000^797 ≤ 66457573789^797*10000000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4343516233 10000000000 66457573789 200000000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (584558511/1250000000 : ℝ)^1053 ≤ (18317413192321/50000000000000 : ℝ)^797 := by
    have hnat : (584558511 : ℕ)^1053*50000000000000^797 ≤ 18317413192321^797*1250000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      584558511 1250000000 18317413192321 50000000000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (161358509/400000000 : ℝ)^1053 ≤ (7534096678309/25000000000000 : ℝ)^797 := by
    have hnat : (161358509 : ℕ)^1053*25000000000000^797 ≤ 7534096678309^797*400000000^1053 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      161358509 400000000 7534096678309 25000000000000 1053 797 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (1053/256 : ℝ)) 1053 797 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4343516233/10000000000 : ℝ), (584558511/1250000000 : ℝ), (161358509/400000000 : ℝ)] ![(66457573789/200000000000 : ℝ), (18317413192321/50000000000000 : ℝ), (7534096678309/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4343516233/10000000000 : ℝ)|^1053 ≤ (66457573789/200000000000 : ℝ)^797
        have hw : |(4343516233/10000000000 : ℝ)|=(4343516233/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(584558511/1250000000 : ℝ)|^1053 ≤ (18317413192321/50000000000000 : ℝ)^797
        have hw : |(584558511/1250000000 : ℝ)|=(584558511/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(161358509/400000000 : ℝ)|^1053 ≤ (7534096678309/25000000000000 : ℝ)^797
        have hw : |(161358509/400000000 : ℝ)|=(161358509/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1231_s2 (p A d : ℝ) (hA : A ≤ 3) (hpa : (8423/2048 : ℝ) ≤ p) (hpb : p ≤ (1053/256 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (151213139/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (4009/20000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (6133/100000 : ℝ)*pair X i i ≤ pair X i h) :
    (4727/50000 : ℝ)*pair X 0 0 ≤ pair X 0 1 ∧ pair X 0 1 ≤ (4063/25000 : ℝ)*pair X 0 0 := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (4009/20000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (6133/100000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (4009/20000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (6133/100000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (4009/20000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (6133/100000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (4009/20000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (6133/100000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (4009/20000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (6133/100000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (4009/20000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (6133/100000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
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
  have hpowlo : (6133/100000 : ℝ) ^ (8423/2048 : ℝ) ≤ (64540141121693/6250000000000000000 : ℝ) := by
    have hpowers : (6133/100000 : ℝ)^8423 ≤ (64540141121693/6250000000000000000 : ℝ)^2048 := by
      have hnat : (6133 : ℕ)^8423*6250000000000000000^2048 ≤ 64540141121693^2048*100000^8423 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        6133 100000 64540141121693 6250000000000000000 8423 2048 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (6133/100000 : ℝ)) (X := (64540141121693/6250000000000000000 : ℝ)) (by norm_num) (by norm_num) 8423 2048 (by norm_num) hpowers
    exact h
  have hpowhi : (4009/20000 : ℝ) ^ (8423/2048 : ℝ) ≤ (67338810115450033/50000000000000000000 : ℝ) := by
    have hpowers : (4009/20000 : ℝ)^8423 ≤ (67338810115450033/50000000000000000000 : ℝ)^2048 := by
      have hnat : (4009 : ℕ)^8423*50000000000000000000^2048 ≤ 67338810115450033^2048*20000^8423 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        4009 20000 67338810115450033 50000000000000000000 8423 2048 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (4009/20000 : ℝ)) (X := (67338810115450033/50000000000000000000 : ℝ)) (by norm_num) (by norm_num) 8423 2048 (by norm_num) hpowers
    exact h
  have hcorner00 : (3125064540141121693/3125000000000000000 : ℝ) ≤ (10000050215714487/10000000000000000 : ℝ) ^ (8423/2048 : ℝ) := by
    have hpowers : (3125064540141121693/3125000000000000000 : ℝ)^2048 ≤ (10000050215714487/10000000000000000 : ℝ)^8423 := by
      have hnat : (3125064540141121693 : ℕ)^2048*10000000000000000^8423 ≤ 10000050215714487^8423*3125000000000000000^2048 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        3125064540141121693 3125000000000000000 10000050215714487 10000000000000000 2048 8423 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10000050215714487/10000000000000000 : ℝ)) (X := (3125064540141121693/3125000000000000000 : ℝ)) (by norm_num) 8423 2048 (by norm_num) hpowers
    exact h
  have hcorner10 : (50067855131244423577/50000000000000000000 : ℝ) ≤ (10003298017252771/10000000000000000 : ℝ) ^ (8423/2048 : ℝ) := by
    have hpowers : (50067855131244423577/50000000000000000000 : ℝ)^2048 ≤ (10003298017252771/10000000000000000 : ℝ)^8423 := by
      have hnat : (50067855131244423577 : ℕ)^2048*10000000000000000^8423 ≤ 10003298017252771^8423*50000000000000000000^2048 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50067855131244423577 50000000000000000000 10003298017252771 10000000000000000 2048 8423 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10003298017252771/10000000000000000 : ℝ)) (X := (50067855131244423577/50000000000000000000 : ℝ)) (by norm_num) 8423 2048 (by norm_num) hpowers
    exact h
  have hcorner11 : (25067338810115450033/25000000000000000000 : ℝ) ≤ (2001309163758211/2000000000000000 : ℝ) ^ (8423/2048 : ℝ) := by
    have hpowers : (25067338810115450033/25000000000000000000 : ℝ)^2048 ≤ (2001309163758211/2000000000000000 : ℝ)^8423 := by
      have hnat : (25067338810115450033 : ℕ)^2048*2000000000000000^8423 ≤ 2001309163758211^8423*25000000000000000000^2048 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        25067338810115450033 25000000000000000000 2001309163758211 2000000000000000 2048 8423 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2001309163758211/2000000000000000 : ℝ)) (X := (25067338810115450033/25000000000000000000 : ℝ)) (by norm_num) 8423 2048 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(64540141121693/6250000000000000000 : ℝ) ≤ ((347702152668378379/347800000000000000 : ℝ)+2*(811950384571/347800000000000 : ℝ)*(6133/100000 : ℝ))^(8423/2048 : ℝ) := by
    rw [show (347702152668378379/347800000000000000 : ℝ)+2*(811950384571/347800000000000 : ℝ)*(6133/100000 : ℝ)=(10000050215714487/10000000000000000 : ℝ) by norm_num, show 1+2*(64540141121693/6250000000000000000 : ℝ)=(3125064540141121693/3125000000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(67338810115450033/50000000000000000000 : ℝ)+(64540141121693/6250000000000000000 : ℝ) ≤ ((347702152668378379/347800000000000000 : ℝ)+(811950384571/347800000000000 : ℝ)*((4009/20000 : ℝ)+(6133/100000 : ℝ)))^(8423/2048 : ℝ) := by
    rw [show (347702152668378379/347800000000000000 : ℝ)+(811950384571/347800000000000 : ℝ)*((4009/20000 : ℝ)+(6133/100000 : ℝ))=(10003298017252771/10000000000000000 : ℝ) by norm_num, show 1+(67338810115450033/50000000000000000000 : ℝ)+(64540141121693/6250000000000000000 : ℝ)=(50067855131244423577/50000000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(67338810115450033/50000000000000000000 : ℝ) ≤ ((347702152668378379/347800000000000000 : ℝ)+2*(811950384571/347800000000000 : ℝ)*(4009/20000 : ℝ))^(8423/2048 : ℝ) := by
    rw [show (347702152668378379/347800000000000000 : ℝ)+2*(811950384571/347800000000000 : ℝ)*(4009/20000 : ℝ)=(2001309163758211/2000000000000000 : ℝ) by norm_num, show 1+2*(67338810115450033/50000000000000000000 : ℝ)=(25067338810115450033/25000000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (347702152668378379/347800000000000000 : ℝ)*(X 1 0+X 2 0)+(811950384571/347800000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (8423/2048 : ℝ)) (lo := (6133/100000 : ℝ)) (hi := (4009/20000 : ℝ)) (c := (347702152668378379/347800000000000000 : ℝ)) (alpha := (811950384571/347800000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (347702152668378379/347800000000000000 : ℝ)*(X 0 1+X 2 1)+(811950384571/347800000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (8423/2048 : ℝ)) (lo := (6133/100000 : ℝ)) (hi := (4009/20000 : ℝ)) (c := (347702152668378379/347800000000000000 : ℝ)) (alpha := (811950384571/347800000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (347702152668378379/347800000000000000 : ℝ)*(X 0 2+X 1 2)+(811950384571/347800000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (8423/2048 : ℝ)) (lo := (6133/100000 : ℝ)) (hi := (4009/20000 : ℝ)) (c := (347702152668378379/347800000000000000 : ℝ)) (alpha := (811950384571/347800000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-422153781/2000000000 : ℝ)*X 0 0+(5494669153/10000000000 : ℝ)*X 0 1+(1034616307/2000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1231_s2_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((214805281/400000000 : ℝ)*X 1 0+(-2277412979/10000000000 : ℝ)*X 1 1+(5173081483/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1231_s2_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((5370131841/10000000000 : ℝ)*X 2 0+(5173081643/10000000000 : ℝ)*X 2 1+(-569353253/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1231_s2_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((868670671/2000000000 : ℝ)*X 0 0+(2014853301/5000000000 : ℝ)*X 0 1+(1170171161/2500000000 : ℝ)*X 0 2+(868670671/2000000000 : ℝ)*X 1 0+(2014853301/5000000000 : ℝ)*X 1 1+(1170171161/2500000000 : ℝ)*X 1 2+(868670671/2000000000 : ℝ)*X 2 0+(2014853301/5000000000 : ℝ)*X 2 1+(1170171161/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1231_s2_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-2110849637/10000000000 : ℝ)*X 0 0+(41401317/80000000 : ℝ)*X 0 1+(5492566393/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1231_s2_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((13220159/25000000 : ℝ)*X 1 0+(-978963941/5000000000 : ℝ)*X 1 1+(5492566433/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1231_s2_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((5288063777/10000000000 : ℝ)*X 2 0+(5492566497/10000000000 : ℝ)*X 2 1+(-39158551/200000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1231_s2_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((4343516233/10000000000 : ℝ)*X 0 0+(584558511/1250000000 : ℝ)*X 0 1+(161358509/400000000 : ℝ)*X 0 2+(4343516233/10000000000 : ℝ)*X 1 0+(584558511/1250000000 : ℝ)*X 1 1+(161358509/400000000 : ℝ)*X 1 2+(4343516233/10000000000 : ℝ)*X 2 0+(584558511/1250000000 : ℝ)*X 2 1+(161358509/400000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1231_s2_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  simp only [pair0,Pi.add_apply]
  constructor
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (173606443392006926092181631/17390000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (2002661039/100000000000000 : ℝ)*(base19) + (439342833/25000000000000 : ℝ)*(base23) + (1862673/2500000000000 : ℝ)*(lower2) + (153228127/50000000000000 : ℝ)*(upper3) + (35903559/25000000000000 : ℝ)*(upper5) + (2322893881066021/100000000000000 : ℝ)*(major0) + (2322893881066021/100000000000000 : ℝ)*(major1) + (2322893881066021/100000000000000 : ℝ)*(major2) + (1554797642102529/50000000000000 : ℝ)*(sp0) + (777403360076423/25000000000000 : ℝ)*(sp1) + (15548068427977/500000000000 : ℝ)*(sp2) + (96010014744447/6250000000000 : ℝ)*(sp3) + (20158761673/100000000000000 : ℝ)*(sp4) + (1175048351/10000000000000 : ℝ)*(sp7) + (768085993197331/50000000000000 : ℝ)*(f.failure) + (777403860741683/25000000000000 : ℝ)*(f.sum) + (64095002374619/17390000000000000000000000000 : ℝ)*base66 + (239742384700789041/34780000000000000000000000000000 : ℝ)*base68 + (97733080510509041/34780000000000000000000000000000 : ℝ)*base70 + (249872797280249041/34780000000000000000000000000000 : ℝ)*base72 + (136844838197249/17390000000000000000000000000 : ℝ)*base74 + (57215831427769041/34780000000000000000000000000000 : ℝ)*base76 + (186717363858249041/34780000000000000000000000000000 : ℝ)*base78 + (345148346521569041/34780000000000000000000000000000 : ℝ)*base80 + (27353421279171/17390000000000000000000000000 : ℝ)*base81 + (1/100000000000000 : ℝ)*base84 + (1/100000000000000 : ℝ)*base86 + (16932009/5000000000000000000000 : ℝ)*base89 + (16932009/5000000000000000000000 : ℝ)*base91 + (16932009/5000000000000000000000 : ℝ)*base93 + hcertificate_margin
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (110719731924619778945587659/17390000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (827604913/50000000000000 : ℝ)*(base19) + (1917425751/100000000000000 : ℝ)*(base23) + (7139647/20000000000000 : ℝ)*(upper2) + (45326807/20000000000000 : ℝ)*(upper3) + (126149021/100000000000000 : ℝ)*(upper5) + (2353493956837893/100000000000000 : ℝ)*(major0) + (2353493956837893/100000000000000 : ℝ)*(major1) + (2353493956837893/100000000000000 : ℝ)*(major2) + (8326575569/50000000000000 : ℝ)*(sp1) + (22404303627/100000000000000 : ℝ)*(sp2) + (98455604006411/3125000000000 : ℝ)*(sp4) + (3150561019844187/100000000000000 : ℝ)*(sp5) + (1575277503237887/50000000000000 : ℝ)*(sp6) + (778204186620943/50000000000000 : ℝ)*(sp7) + (778204186620943/50000000000000 : ℝ)*(f.failure) + (98455604006411/3125000000000 : ℝ)*(f.sum) + (22798595721443/17390000000000000000000000000 : ℝ)*base65 + (400158187390978447/34780000000000000000000000000000 : ℝ)*base67 + (40879136433061553/34780000000000000000000000000000 : ℝ)*base70 + (197747591237378447/34780000000000000000000000000000 : ℝ)*base71 + (104264027651423/17390000000000000000000000000 : ℝ)*base73 + (337878684547518447/34780000000000000000000000000000 : ℝ)*base75 + (60203080315521553/34780000000000000000000000000000 : ℝ)*base78 + (261962819290558447/34780000000000000000000000000000 : ℝ)*base79 + (47733673067763/17390000000000000000000000000 : ℝ)*base81 + (1/100000000000000 : ℝ)*base86 + (55829923/5000000000000000000000 : ℝ)*base90 + (55829923/5000000000000000000000 : ℝ)*base92 + (55829923/5000000000000000000000 : ℝ)*base94 + hcertificate_margin
theorem rectangle_w1231_s2 (p A d : ℝ) (hA : A ≤ 3) (hpa : (8423/2048 : ℝ) ≤ p) (hpb : p ≤ (1053/256 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (151213139/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (4009/20000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (6133/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (4727/50000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (4063/25000 : ℝ)*pair X i i := by
  exact frame_interval_of_base (base_rectangle_w1231_s2 p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
theorem rectangle_block_w1231_b0 (p A d : ℝ) (hA : A ≤ 3) (hpa : (8423/2048 : ℝ) ≤ p) (hpb : p ≤ (1053/256 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (151213139/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2/5 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (0 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (4727/50000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (4063/25000 : ℝ)*pair X i i := by
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have h0 := rectangle_w1231_s0 p A d hA hpa hpb X hX hsign hratio hlower
  have h1 := rectangle_w1231_s1 p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h0 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h0 i h hih).1; nlinarith only [hh,hmain i])
  have h2 := rectangle_w1231_s2 p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h1 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h1 i h hih).1; nlinarith only [hh,hmain i])
  exact h2
end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem solution (p A d : ℝ) (hA : A ≤ 3) (hpa : (8423/2048 : ℝ) ≤ p) (hpb : p ≤ (1053/256 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (151213139/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2/5 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (0 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (4727/50000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (4063/25000 : ℝ)*pair X i i := by
  exact HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1231_b0 p A d hA hpa hpb X hX hsign hratio hlower

#print axioms solution
