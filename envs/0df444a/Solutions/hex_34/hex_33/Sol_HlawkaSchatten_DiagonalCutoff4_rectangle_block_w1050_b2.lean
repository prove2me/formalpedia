-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1050_b2
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T13:54:42.543074+00:00
-- url     : https://prove2.me/submissions/f9bab040-585b-449d-989d-a809069754af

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
theorem support_rectangle_w1050_s6_0 (p : ℝ) (hpa : (4121/1024 : ℝ) ≤ p) (hpb : p ≤ (8243/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (-2211619953/10000000000 : ℝ)*x 0 + (2697622763/5000000000 : ℝ)*x 1 + (5263578017/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2211619953/10000000000 : ℝ)^8243 ≤ (13430088595501/100000000000000 : ℝ)^6195 := by
    have hnat : (2211619953 : ℕ)^8243*100000000000000^6195 ≤ 13430088595501^6195*10000000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2211619953 10000000000 13430088595501 100000000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2697622763/5000000000 : ℝ)^8243 ≤ (43996387527391/100000000000000 : ℝ)^6195 := by
    have hnat : (2697622763 : ℕ)^8243*100000000000000^6195 ≤ 43996387527391^6195*5000000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2697622763 5000000000 43996387527391 100000000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5263578017/10000000000 : ℝ)^8243 ≤ (21286761931471/50000000000000 : ℝ)^6195 := by
    have hnat : (5263578017 : ℕ)^8243*50000000000000^6195 ≤ 21286761931471^6195*10000000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5263578017 10000000000 21286761931471 50000000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8243/2048 : ℝ)) 8243 6195 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-2211619953/10000000000 : ℝ), (2697622763/5000000000 : ℝ), (5263578017/10000000000 : ℝ)] ![(13430088595501/100000000000000 : ℝ), (43996387527391/100000000000000 : ℝ), (21286761931471/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-2211619953/10000000000 : ℝ)|^8243 ≤ (13430088595501/100000000000000 : ℝ)^6195
        have hw : |(-2211619953/10000000000 : ℝ)|=(2211619953/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2697622763/5000000000 : ℝ)|^8243 ≤ (43996387527391/100000000000000 : ℝ)^6195
        have hw : |(2697622763/5000000000 : ℝ)|=(2697622763/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5263578017/10000000000 : ℝ)|^8243 ≤ (21286761931471/50000000000000 : ℝ)^6195
        have hw : |(5263578017/10000000000 : ℝ)|=(5263578017/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1050_s6_1 (p : ℝ) (hpa : (4121/1024 : ℝ) ≤ p) (hpb : p ≤ (8243/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (1336291291/2500000000 : ℝ)*x 0 + (-1139218531/5000000000 : ℝ)*x 1 + (657947251/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1336291291/2500000000 : ℝ)^8243 ≤ (5431728247729/12500000000000 : ℝ)^6195 := by
    have hnat : (1336291291 : ℕ)^8243*12500000000000^6195 ≤ 5431728247729^6195*2500000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1336291291 2500000000 5431728247729 12500000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1139218531/5000000000 : ℝ)^8243 ≤ (3493162559213/25000000000000 : ℝ)^6195 := by
    have hnat : (1139218531 : ℕ)^8243*25000000000000^6195 ≤ 3493162559213^6195*5000000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1139218531 5000000000 3493162559213 25000000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (657947251/1250000000 : ℝ)^8243 ≤ (21286761883041/50000000000000 : ℝ)^6195 := by
    have hnat : (657947251 : ℕ)^8243*50000000000000^6195 ≤ 21286761883041^6195*1250000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      657947251 1250000000 21286761883041 50000000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8243/2048 : ℝ)) 8243 6195 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1336291291/2500000000 : ℝ), (-1139218531/5000000000 : ℝ), (657947251/1250000000 : ℝ)] ![(5431728247729/12500000000000 : ℝ), (3493162559213/25000000000000 : ℝ), (21286761883041/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1336291291/2500000000 : ℝ)|^8243 ≤ (5431728247729/12500000000000 : ℝ)^6195
        have hw : |(1336291291/2500000000 : ℝ)|=(1336291291/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1139218531/5000000000 : ℝ)|^8243 ≤ (3493162559213/25000000000000 : ℝ)^6195
        have hw : |(-1139218531/5000000000 : ℝ)|=(1139218531/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(657947251/1250000000 : ℝ)|^8243 ≤ (21286761883041/50000000000000 : ℝ)^6195
        have hw : |(657947251/1250000000 : ℝ)|=(657947251/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1050_s6_2 (p : ℝ) (hpa : (4121/1024 : ℝ) ≤ p) (hpb : p ≤ (8243/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (334072811/625000000 : ℝ)*x 0 + (5263578133/10000000000 : ℝ)*x 1 + (-1139218573/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (334072811/625000000 : ℝ)^8243 ≤ (43453823948217/100000000000000 : ℝ)^6195 := by
    have hnat : (334072811 : ℕ)^8243*100000000000000^6195 ≤ 43453823948217^6195*625000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      334072811 625000000 43453823948217 100000000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5263578133/10000000000 : ℝ)^8243 ≤ (21286762555681/50000000000000 : ℝ)^6195 := by
    have hnat : (5263578133 : ℕ)^8243*50000000000000^6195 ≤ 21286762555681^6195*10000000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5263578133 10000000000 21286762555681 50000000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1139218573/5000000000 : ℝ)^8243 ≤ (2794530184457/20000000000000 : ℝ)^6195 := by
    have hnat : (1139218573 : ℕ)^8243*20000000000000^6195 ≤ 2794530184457^6195*5000000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1139218573 5000000000 2794530184457 20000000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8243/2048 : ℝ)) 8243 6195 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(334072811/625000000 : ℝ), (5263578133/10000000000 : ℝ), (-1139218573/5000000000 : ℝ)] ![(43453823948217/100000000000000 : ℝ), (21286762555681/50000000000000 : ℝ), (2794530184457/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(334072811/625000000 : ℝ)|^8243 ≤ (43453823948217/100000000000000 : ℝ)^6195
        have hw : |(334072811/625000000 : ℝ)|=(334072811/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5263578133/10000000000 : ℝ)|^8243 ≤ (21286762555681/50000000000000 : ℝ)^6195
        have hw : |(5263578133/10000000000 : ℝ)|=(5263578133/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1139218573/5000000000 : ℝ)|^8243 ≤ (2794530184457/20000000000000 : ℝ)^6195
        have hw : |(-1139218573/5000000000 : ℝ)|=(1139218573/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1050_s6_3 (p : ℝ) (hpa : (4121/1024 : ℝ) ≤ p) (hpb : p ≤ (8243/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (4377767891/10000000000 : ℝ)*x 0 + (2125536891/5000000000 : ℝ)*x 1 + (225415229/500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4377767891/10000000000 : ℝ)^8243 ≤ (8329036652243/25000000000000 : ℝ)^6195 := by
    have hnat : (4377767891 : ℕ)^8243*25000000000000^6195 ≤ 8329036652243^6195*10000000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4377767891 10000000000 8329036652243 25000000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2125536891/5000000000 : ℝ)^8243 ≤ (32039395376421/100000000000000 : ℝ)^6195 := by
    have hnat : (2125536891 : ℕ)^8243*100000000000000^6195 ≤ 32039395376421^6195*5000000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2125536891 5000000000 32039395376421 100000000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (225415229/500000000 : ℝ)^8243 ≤ (34644457995829/100000000000000 : ℝ)^6195 := by
    have hnat : (225415229 : ℕ)^8243*100000000000000^6195 ≤ 34644457995829^6195*500000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      225415229 500000000 34644457995829 100000000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8243/2048 : ℝ)) 8243 6195 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4377767891/10000000000 : ℝ), (2125536891/5000000000 : ℝ), (225415229/500000000 : ℝ)] ![(8329036652243/25000000000000 : ℝ), (32039395376421/100000000000000 : ℝ), (34644457995829/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4377767891/10000000000 : ℝ)|^8243 ≤ (8329036652243/25000000000000 : ℝ)^6195
        have hw : |(4377767891/10000000000 : ℝ)|=(4377767891/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2125536891/5000000000 : ℝ)|^8243 ≤ (32039395376421/100000000000000 : ℝ)^6195
        have hw : |(2125536891/5000000000 : ℝ)|=(2125536891/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(225415229/500000000 : ℝ)|^8243 ≤ (34644457995829/100000000000000 : ℝ)^6195
        have hw : |(225415229/500000000 : ℝ)|=(225415229/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1050_s6_4 (p : ℝ) (hpa : (4121/1024 : ℝ) ≤ p) (hpb : p ≤ (8243/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (-442325037/2000000000 : ℝ)*x 0 + (5263910637/10000000000 : ℝ)*x 1 + (5394911709/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (442325037/2000000000 : ℝ)^8243 ≤ (419691589693/3125000000000 : ℝ)^6195 := by
    have hnat : (442325037 : ℕ)^8243*3125000000000^6195 ≤ 419691589693^6195*2000000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      442325037 2000000000 419691589693 3125000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5263910637/10000000000 : ℝ)^8243 ≤ (10644275908843/25000000000000 : ℝ)^6195 := by
    have hnat : (5263910637 : ℕ)^8243*25000000000000^6195 ≤ 10644275908843^6195*10000000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5263910637 10000000000 10644275908843 25000000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5394911709/10000000000 : ℝ)^8243 ≤ (8798553096543/20000000000000 : ℝ)^6195 := by
    have hnat : (5394911709 : ℕ)^8243*20000000000000^6195 ≤ 8798553096543^6195*10000000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5394911709 10000000000 8798553096543 20000000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8243/2048 : ℝ)) 8243 6195 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-442325037/2000000000 : ℝ), (5263910637/10000000000 : ℝ), (5394911709/10000000000 : ℝ)] ![(419691589693/3125000000000 : ℝ), (10644275908843/25000000000000 : ℝ), (8798553096543/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-442325037/2000000000 : ℝ)|^8243 ≤ (419691589693/3125000000000 : ℝ)^6195
        have hw : |(-442325037/2000000000 : ℝ)|=(442325037/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5263910637/10000000000 : ℝ)|^8243 ≤ (10644275908843/25000000000000 : ℝ)^6195
        have hw : |(5263910637/10000000000 : ℝ)|=(5263910637/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5394911709/10000000000 : ℝ)|^8243 ≤ (8798553096543/20000000000000 : ℝ)^6195
        have hw : |(5394911709/10000000000 : ℝ)|=(5394911709/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1050_s6_5 (p : ℝ) (hpa : (4121/1024 : ℝ) ≤ p) (hpb : p ≤ (8243/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (5312043189/10000000000 : ℝ)*x 0 + (-1073551693/5000000000 : ℝ)*x 1 + (2697455903/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5312043189/10000000000 : ℝ)^8243 ≤ (43095909723773/100000000000000 : ℝ)^6195 := by
    have hnat : (5312043189 : ℕ)^8243*100000000000000^6195 ≤ 43095909723773^6195*10000000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5312043189 10000000000 43095909723773 100000000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1073551693/5000000000 : ℝ)^8243 ≤ (12911323729907/100000000000000 : ℝ)^6195 := by
    have hnat : (1073551693 : ℕ)^8243*100000000000000^6195 ≤ 12911323729907^6195*5000000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1073551693 5000000000 12911323729907 100000000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2697455903/5000000000 : ℝ)^8243 ≤ (5499095816899/12500000000000 : ℝ)^6195 := by
    have hnat : (2697455903 : ℕ)^8243*12500000000000^6195 ≤ 5499095816899^6195*5000000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2697455903 5000000000 5499095816899 12500000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8243/2048 : ℝ)) 8243 6195 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5312043189/10000000000 : ℝ), (-1073551693/5000000000 : ℝ), (2697455903/5000000000 : ℝ)] ![(43095909723773/100000000000000 : ℝ), (12911323729907/100000000000000 : ℝ), (5499095816899/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5312043189/10000000000 : ℝ)|^8243 ≤ (43095909723773/100000000000000 : ℝ)^6195
        have hw : |(5312043189/10000000000 : ℝ)|=(5312043189/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1073551693/5000000000 : ℝ)|^8243 ≤ (12911323729907/100000000000000 : ℝ)^6195
        have hw : |(-1073551693/5000000000 : ℝ)|=(1073551693/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2697455903/5000000000 : ℝ)|^8243 ≤ (5499095816899/12500000000000 : ℝ)^6195
        have hw : |(2697455903/5000000000 : ℝ)|=(2697455903/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1050_s6_6 (p : ℝ) (hpa : (4121/1024 : ℝ) ≤ p) (hpb : p ≤ (8243/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (664005387/1250000000 : ℝ)*x 0 + (674363989/1250000000 : ℝ)*x 1 + (-268387921/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (664005387/1250000000 : ℝ)^8243 ≤ (43095908719847/100000000000000 : ℝ)^6195 := by
    have hnat : (664005387 : ℕ)^8243*100000000000000^6195 ≤ 43095908719847^6195*1250000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      664005387 1250000000 43095908719847 100000000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (674363989/1250000000 : ℝ)^8243 ≤ (21996383842661/50000000000000 : ℝ)^6195 := by
    have hnat : (674363989 : ℕ)^8243*50000000000000^6195 ≤ 21996383842661^6195*1250000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      674363989 1250000000 21996383842661 50000000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (268387921/1250000000 : ℝ)^8243 ≤ (3227830896471/25000000000000 : ℝ)^6195 := by
    have hnat : (268387921 : ℕ)^8243*25000000000000^6195 ≤ 3227830896471^6195*1250000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      268387921 1250000000 3227830896471 25000000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8243/2048 : ℝ)) 8243 6195 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(664005387/1250000000 : ℝ), (674363989/1250000000 : ℝ), (-268387921/1250000000 : ℝ)] ![(43095908719847/100000000000000 : ℝ), (21996383842661/50000000000000 : ℝ), (3227830896471/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(664005387/1250000000 : ℝ)|^8243 ≤ (43095908719847/100000000000000 : ℝ)^6195
        have hw : |(664005387/1250000000 : ℝ)|=(664005387/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(674363989/1250000000 : ℝ)|^8243 ≤ (21996383842661/50000000000000 : ℝ)^6195
        have hw : |(674363989/1250000000 : ℝ)|=(674363989/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-268387921/1250000000 : ℝ)|^8243 ≤ (3227830896471/25000000000000 : ℝ)^6195
        have hw : |(-268387921/1250000000 : ℝ)|=(268387921/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1050_s6_7 (p : ℝ) (hpa : (4121/1024 : ℝ) ≤ p) (hpb : p ≤ (8243/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (1094444569/2500000000 : ℝ)*x 0 + (2253827303/5000000000 : ℝ)*x 1 + (850345197/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1094444569/2500000000 : ℝ)^8243 ≤ (6663250353897/20000000000000 : ℝ)^6195 := by
    have hnat : (1094444569 : ℕ)^8243*20000000000000^6195 ≤ 6663250353897^6195*2500000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1094444569 2500000000 6663250353897 20000000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2253827303/5000000000 : ℝ)^8243 ≤ (4329726518973/12500000000000 : ℝ)^6195 := by
    have hnat : (2253827303 : ℕ)^8243*12500000000000^6195 ≤ 4329726518973^6195*5000000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2253827303 5000000000 4329726518973 12500000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (850345197/2000000000 : ℝ)^8243 ≤ (32045936064877/100000000000000 : ℝ)^6195 := by
    have hnat : (850345197 : ℕ)^8243*100000000000000^6195 ≤ 32045936064877^6195*2000000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      850345197 2000000000 32045936064877 100000000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8243/2048 : ℝ)) 8243 6195 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1094444569/2500000000 : ℝ), (2253827303/5000000000 : ℝ), (850345197/2000000000 : ℝ)] ![(6663250353897/20000000000000 : ℝ), (4329726518973/12500000000000 : ℝ), (32045936064877/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1094444569/2500000000 : ℝ)|^8243 ≤ (6663250353897/20000000000000 : ℝ)^6195
        have hw : |(1094444569/2500000000 : ℝ)|=(1094444569/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2253827303/5000000000 : ℝ)|^8243 ≤ (4329726518973/12500000000000 : ℝ)^6195
        have hw : |(2253827303/5000000000 : ℝ)|=(2253827303/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(850345197/2000000000 : ℝ)|^8243 ≤ (32045936064877/100000000000000 : ℝ)^6195
        have hw : |(850345197/2000000000 : ℝ)|=(850345197/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1050_s6 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4121/1024 : ℝ) ≤ p) (hpb : p ≤ (8243/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (73840941/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (3513/25000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (2793/25000 : ℝ)*pair X i i ≤ pair X i h) :
    (11217/100000 : ℝ)*pair X 0 0 ≤ pair X 0 1 ∧ pair X 0 1 ≤ (7003/50000 : ℝ)*pair X 0 0 := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (3513/25000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (2793/25000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (3513/25000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (2793/25000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (3513/25000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (2793/25000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (3513/25000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (2793/25000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (3513/25000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (2793/25000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (3513/25000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (2793/25000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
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
  have hpowlo : (2793/25000 : ℝ) ^ (4121/1024 : ℝ) ≤ (14766743019733557/100000000000000000000 : ℝ) := by
    have hpowers : (2793/25000 : ℝ)^4121 ≤ (14766743019733557/100000000000000000000 : ℝ)^1024 := by
      have hnat : (2793 : ℕ)^4121*100000000000000000000^1024 ≤ 14766743019733557^1024*25000^4121 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2793 25000 14766743019733557 100000000000000000000 4121 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (2793/25000 : ℝ)) (X := (14766743019733557/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 4121 1024 (by norm_num) hpowers
    exact h
  have hpowhi : (3513/25000 : ℝ) ^ (4121/1024 : ℝ) ≤ (9291490749716137/25000000000000000000 : ℝ) := by
    have hpowers : (3513/25000 : ℝ)^4121 ≤ (9291490749716137/25000000000000000000 : ℝ)^1024 := by
      have hnat : (3513 : ℕ)^4121*25000000000000000000^1024 ≤ 9291490749716137^1024*25000^4121 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        3513 25000 9291490749716137 25000000000000000000 4121 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (3513/25000 : ℝ)) (X := (9291490749716137/25000000000000000000 : ℝ)) (by norm_num) (by norm_num) 4121 1024 (by norm_num) hpowers
    exact h
  have hcorner00 : (50014766743019733557/50000000000000000000 : ℝ) ≤ (5000366888305741/5000000000000000 : ℝ) ^ (4121/1024 : ℝ) := by
    have hpowers : (50014766743019733557/50000000000000000000 : ℝ)^1024 ≤ (5000366888305741/5000000000000000 : ℝ)^4121 := by
      have hnat : (50014766743019733557 : ℕ)^1024*5000000000000000^4121 ≤ 5000366888305741^4121*50000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50014766743019733557 50000000000000000000 5000366888305741 5000000000000000 1024 4121 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5000366888305741/5000000000000000 : ℝ)) (X := (50014766743019733557/50000000000000000000 : ℝ)) (by norm_num) 4121 1024 (by norm_num) hpowers
    exact h
  have hcorner10 : (20010386541203719621/20000000000000000000 : ℝ) ≤ (1250161273709849/1250000000000000 : ℝ) ^ (4121/1024 : ℝ) := by
    have hpowers : (20010386541203719621/20000000000000000000 : ℝ)^1024 ≤ (1250161273709849/1250000000000000 : ℝ)^4121 := by
      have hnat : (20010386541203719621 : ℕ)^1024*1250000000000000^4121 ≤ 1250161273709849^4121*20000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        20010386541203719621 20000000000000000000 1250161273709849 1250000000000000 1024 4121 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (1250161273709849/1250000000000000 : ℝ)) (X := (20010386541203719621/20000000000000000000 : ℝ)) (by norm_num) 4121 1024 (by norm_num) hpowers
    exact h
  have hcorner11 : (12509291490749716137/12500000000000000000 : ℝ) ≤ (5000923301373051/5000000000000000 : ℝ) ^ (4121/1024 : ℝ) := by
    have hpowers : (12509291490749716137/12500000000000000000 : ℝ)^1024 ≤ (5000923301373051/5000000000000000 : ℝ)^4121 := by
      have hnat : (12509291490749716137 : ℕ)^1024*5000000000000000^4121 ≤ 5000923301373051^4121*12500000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        12509291490749716137 12500000000000000000 5000923301373051 5000000000000000 1024 4121 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5000923301373051/5000000000000000 : ℝ)) (X := (12509291490749716137/12500000000000000000 : ℝ)) (by norm_num) 4121 1024 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(14766743019733557/100000000000000000000 : ℝ) ≤ ((119957003262771223/120000000000000000 : ℝ)+2*(55641306731/28800000000000 : ℝ)*(2793/25000 : ℝ))^(4121/1024 : ℝ) := by
    rw [show (119957003262771223/120000000000000000 : ℝ)+2*(55641306731/28800000000000 : ℝ)*(2793/25000 : ℝ)=(5000366888305741/5000000000000000 : ℝ) by norm_num, show 1+2*(14766743019733557/100000000000000000000 : ℝ)=(50014766743019733557/50000000000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(9291490749716137/25000000000000000000 : ℝ)+(14766743019733557/100000000000000000000 : ℝ) ≤ ((119957003262771223/120000000000000000 : ℝ)+(55641306731/28800000000000 : ℝ)*((3513/25000 : ℝ)+(2793/25000 : ℝ)))^(4121/1024 : ℝ) := by
    rw [show (119957003262771223/120000000000000000 : ℝ)+(55641306731/28800000000000 : ℝ)*((3513/25000 : ℝ)+(2793/25000 : ℝ))=(1250161273709849/1250000000000000 : ℝ) by norm_num, show 1+(9291490749716137/25000000000000000000 : ℝ)+(14766743019733557/100000000000000000000 : ℝ)=(20010386541203719621/20000000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(9291490749716137/25000000000000000000 : ℝ) ≤ ((119957003262771223/120000000000000000 : ℝ)+2*(55641306731/28800000000000 : ℝ)*(3513/25000 : ℝ))^(4121/1024 : ℝ) := by
    rw [show (119957003262771223/120000000000000000 : ℝ)+2*(55641306731/28800000000000 : ℝ)*(3513/25000 : ℝ)=(5000923301373051/5000000000000000 : ℝ) by norm_num, show 1+2*(9291490749716137/25000000000000000000 : ℝ)=(12509291490749716137/12500000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (119957003262771223/120000000000000000 : ℝ)*(X 1 0+X 2 0)+(55641306731/28800000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4121/1024 : ℝ)) (lo := (2793/25000 : ℝ)) (hi := (3513/25000 : ℝ)) (c := (119957003262771223/120000000000000000 : ℝ)) (alpha := (55641306731/28800000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (119957003262771223/120000000000000000 : ℝ)*(X 0 1+X 2 1)+(55641306731/28800000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4121/1024 : ℝ)) (lo := (2793/25000 : ℝ)) (hi := (3513/25000 : ℝ)) (c := (119957003262771223/120000000000000000 : ℝ)) (alpha := (55641306731/28800000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (119957003262771223/120000000000000000 : ℝ)*(X 0 2+X 1 2)+(55641306731/28800000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4121/1024 : ℝ)) (lo := (2793/25000 : ℝ)) (hi := (3513/25000 : ℝ)) (c := (119957003262771223/120000000000000000 : ℝ)) (alpha := (55641306731/28800000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-2211619953/10000000000 : ℝ)*X 0 0+(2697622763/5000000000 : ℝ)*X 0 1+(5263578017/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1050_s6_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((1336291291/2500000000 : ℝ)*X 1 0+(-1139218531/5000000000 : ℝ)*X 1 1+(657947251/1250000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1050_s6_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((334072811/625000000 : ℝ)*X 2 0+(5263578133/10000000000 : ℝ)*X 2 1+(-1139218573/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1050_s6_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((4377767891/10000000000 : ℝ)*X 0 0+(2125536891/5000000000 : ℝ)*X 0 1+(225415229/500000000 : ℝ)*X 0 2+(4377767891/10000000000 : ℝ)*X 1 0+(2125536891/5000000000 : ℝ)*X 1 1+(225415229/500000000 : ℝ)*X 1 2+(4377767891/10000000000 : ℝ)*X 2 0+(2125536891/5000000000 : ℝ)*X 2 1+(225415229/500000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1050_s6_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-442325037/2000000000 : ℝ)*X 0 0+(5263910637/10000000000 : ℝ)*X 0 1+(5394911709/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1050_s6_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((5312043189/10000000000 : ℝ)*X 1 0+(-1073551693/5000000000 : ℝ)*X 1 1+(2697455903/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1050_s6_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((664005387/1250000000 : ℝ)*X 2 0+(674363989/1250000000 : ℝ)*X 2 1+(-268387921/1250000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1050_s6_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((1094444569/2500000000 : ℝ)*X 0 0+(2253827303/5000000000 : ℝ)*X 0 1+(850345197/2000000000 : ℝ)*X 0 2+(1094444569/2500000000 : ℝ)*X 1 0+(2253827303/5000000000 : ℝ)*X 1 1+(850345197/2000000000 : ℝ)*X 1 2+(1094444569/2500000000 : ℝ)*X 2 0+(2253827303/5000000000 : ℝ)*X 2 1+(850345197/2000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1050_s6_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  simp only [pair0,Pi.add_apply]
  constructor
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (391477024941247168127/80000000000000000000000000 : ℝ) := by norm_num
    linear_combination (222779609/20000000000000 : ℝ)*(base19) + (416177541/50000000000000 : ℝ)*(base23) + (7704389/100000000000000 : ℝ)*(lower2) + (214920799/100000000000000 : ℝ)*(upper3) + (4472871/20000000000000 : ℝ)*(upper5) + (2870634661033209/50000000000000 : ℝ)*(major0) + (2870634661033209/50000000000000 : ℝ)*(major1) + (2870634661033209/50000000000000 : ℝ)*(major2) + (151898459932041/2000000000000 : ℝ)*(sp0) + (7594945169407231/100000000000000 : ℝ)*(sp1) + (1518989090190039/20000000000000 : ℝ)*(sp2) + (1943787242517437/50000000000000 : ℝ)*(sp3) + (23286703227/100000000000000 : ℝ)*(sp4) + (3542535449/20000000000000 : ℝ)*(sp7) + (1943796098856059/50000000000000 : ℝ)*(f.failure) + (1898736570826319/25000000000000 : ℝ)*(f.sum) + (266593746433/240000000000000000000000000 : ℝ)*base65 + (27681217292042893/6000000000000000000000000000000 : ℝ)*base68 + (40844865501957107/6000000000000000000000000000000 : ℝ)*base69 + (5662622301957107/6000000000000000000000000000000 : ℝ)*base71 + (120582391247/240000000000000000000000000 : ℝ)*base74 + (184483329171957107/6000000000000000000000000000000 : ℝ)*base75 + (45718194314042893/6000000000000000000000000000000 : ℝ)*base78 + (26131009508042893/6000000000000000000000000000000 : ℝ)*base80 + (704256290593/240000000000000000000000000 : ℝ)*base81 + (1/100000000000000 : ℝ)*base83 + (1/100000000000000 : ℝ)*base87 + (29888481/2500000000000000000000 : ℝ)*base90 + (29888481/2500000000000000000000 : ℝ)*base92 + (29888481/2500000000000000000000 : ℝ)*base94 + (1/100000000000000 : ℝ)*base95 + hcertificate_margin
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (27419442956535003395287717/3000000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (205319259/12500000000000 : ℝ)*(base19) + (347073537/20000000000000 : ℝ)*(base23) + (55305711/25000000000000 : ℝ)*(upper3) + (20554017/20000000000000 : ℝ)*(lower4) + (45841709/20000000000000 : ℝ)*(upper5) + (5770429924052657/100000000000000 : ℝ)*(major0) + (5770429924052657/100000000000000 : ℝ)*(major1) + (5770429924052657/100000000000000 : ℝ)*(major2) + (46388131933/100000000000000 : ℝ)*(sp1) + (51679221997/100000000000000 : ℝ)*(sp2) + (1908380448571759/25000000000000 : ℝ)*(sp4) + (763347376360103/10000000000000 : ℝ)*(sp5) + (3816734189848677/50000000000000 : ℝ)*(sp6) + (781467549831557/20000000000000 : ℝ)*(sp7) + (781467549831557/20000000000000 : ℝ)*(f.failure) + (1908380448571759/25000000000000 : ℝ)*(f.sum) + (8555677654267/1440000000000000000000000000 : ℝ)*base65 + (114315263955206033/36000000000000000000000000000000 : ℝ)*base67 + (428161892103206033/36000000000000000000000000000000 : ℝ)*base69 + (442529578755206033/36000000000000000000000000000000 : ℝ)*base71 + (3538224765307/1440000000000000000000000000 : ℝ)*base73 + (977565627783206033/36000000000000000000000000000000 : ℝ)*base75 + (1922042708793967/36000000000000000000000000000000 : ℝ)*base78 + (1076247125343206033/36000000000000000000000000000000 : ℝ)*base79 + (8731822211227/1440000000000000000000000000 : ℝ)*base81 + (1/100000000000000 : ℝ)*base86 + (9624863/1000000000000000000000 : ℝ)*base90 + (9624863/1000000000000000000000 : ℝ)*base92 + (9624863/1000000000000000000000 : ℝ)*base94 + hcertificate_margin
theorem rectangle_w1050_s6 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4121/1024 : ℝ) ≤ p) (hpb : p ≤ (8243/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (73840941/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (3513/25000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (2793/25000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (11217/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (7003/50000 : ℝ)*pair X i i := by
  exact frame_interval_of_base (base_rectangle_w1050_s6 p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 40000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle HlawkaSchatten.DiagonalCutoff6
theorem support_rectangle_w1050_s7_0 (p : ℝ) (hpa : (4121/1024 : ℝ) ≤ p) (hpb : p ≤ (8243/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (-110583007/500000000 : ℝ)*x 0 + (5394746487/10000000000 : ℝ)*x 1 + (5264050963/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (110583007/500000000 : ℝ)^8243 ≤ (13430413308189/100000000000000 : ℝ)^6195 := by
    have hnat : (110583007 : ℕ)^8243*100000000000000^6195 ≤ 13430413308189^6195*500000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      110583007 500000000 13430413308189 100000000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5394746487/10000000000 : ℝ)^8243 ≤ (43990972786971/100000000000000 : ℝ)^6195 := by
    have hnat : (5394746487 : ℕ)^8243*100000000000000^6195 ≤ 43990972786971^6195*10000000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5394746487 10000000000 43990972786971 100000000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5264050963/10000000000 : ℝ)^8243 ≤ (42578613895147/100000000000000 : ℝ)^6195 := by
    have hnat : (5264050963 : ℕ)^8243*100000000000000^6195 ≤ 42578613895147^6195*10000000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5264050963 10000000000 42578613895147 100000000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8243/2048 : ℝ)) 8243 6195 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-110583007/500000000 : ℝ), (5394746487/10000000000 : ℝ), (5264050963/10000000000 : ℝ)] ![(13430413308189/100000000000000 : ℝ), (43990972786971/100000000000000 : ℝ), (42578613895147/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-110583007/500000000 : ℝ)|^8243 ≤ (13430413308189/100000000000000 : ℝ)^6195
        have hw : |(-110583007/500000000 : ℝ)|=(110583007/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5394746487/10000000000 : ℝ)|^8243 ≤ (43990972786971/100000000000000 : ℝ)^6195
        have hw : |(5394746487/10000000000 : ℝ)|=(5394746487/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5264050963/10000000000 : ℝ)|^8243 ≤ (42578613895147/100000000000000 : ℝ)^6195
        have hw : |(5264050963/10000000000 : ℝ)|=(5264050963/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1050_s7_1 (p : ℝ) (hpa : (4121/1024 : ℝ) ≤ p) (hpb : p ≤ (8243/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (534504171/1000000000 : ℝ)*x 0 + (-2277976643/10000000000 : ℝ)*x 1 + (2632025581/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (534504171/1000000000 : ℝ)^8243 ≤ (10863122643139/25000000000000 : ℝ)^6195 := by
    have hnat : (534504171 : ℕ)^8243*25000000000000^6195 ≤ 10863122643139^6195*1000000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      534504171 1000000000 10863122643139 25000000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2277976643/10000000000 : ℝ)^8243 ≤ (13968893381529/100000000000000 : ℝ)^6195 := by
    have hnat : (2277976643 : ℕ)^8243*100000000000000^6195 ≤ 13968893381529^6195*10000000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2277976643 10000000000 13968893381529 100000000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2632025581/5000000000 : ℝ)^8243 ≤ (1330581751153/3125000000000 : ℝ)^6195 := by
    have hnat : (2632025581 : ℕ)^8243*3125000000000^6195 ≤ 1330581751153^6195*5000000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2632025581 5000000000 1330581751153 3125000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8243/2048 : ℝ)) 8243 6195 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(534504171/1000000000 : ℝ), (-2277976643/10000000000 : ℝ), (2632025581/5000000000 : ℝ)] ![(10863122643139/25000000000000 : ℝ), (13968893381529/100000000000000 : ℝ), (1330581751153/3125000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(534504171/1000000000 : ℝ)|^8243 ≤ (10863122643139/25000000000000 : ℝ)^6195
        have hw : |(534504171/1000000000 : ℝ)|=(534504171/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2277976643/10000000000 : ℝ)|^8243 ≤ (13968893381529/100000000000000 : ℝ)^6195
        have hw : |(-2277976643/10000000000 : ℝ)|=(2277976643/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2632025581/5000000000 : ℝ)|^8243 ≤ (1330581751153/3125000000000 : ℝ)^6195
        have hw : |(2632025581/5000000000 : ℝ)|=(2632025581/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1050_s7_2 (p : ℝ) (hpa : (4121/1024 : ℝ) ≤ p) (hpb : p ≤ (8243/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (41758139/78125000 : ℝ)*x 0 + (5264051021/10000000000 : ℝ)*x 1 + (-28474709/125000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (41758139/78125000 : ℝ)^8243 ≤ (1357890358111/3125000000000 : ℝ)^6195 := by
    have hnat : (41758139 : ℕ)^8243*3125000000000^6195 ≤ 1357890358111^6195*78125000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      41758139 78125000 1357890358111 3125000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5264051021/10000000000 : ℝ)^8243 ≤ (2661163407461/6250000000000 : ℝ)^6195 := by
    have hnat : (5264051021 : ℕ)^8243*6250000000000^6195 ≤ 2661163407461^6195*10000000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5264051021 10000000000 2661163407461 6250000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (28474709/125000000 : ℝ)^8243 ≤ (13968894009801/100000000000000 : ℝ)^6195 := by
    have hnat : (28474709 : ℕ)^8243*100000000000000^6195 ≤ 13968894009801^6195*125000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      28474709 125000000 13968894009801 100000000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8243/2048 : ℝ)) 8243 6195 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(41758139/78125000 : ℝ), (5264051021/10000000000 : ℝ), (-28474709/125000000 : ℝ)] ![(1357890358111/3125000000000 : ℝ), (2661163407461/6250000000000 : ℝ), (13968894009801/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(41758139/78125000 : ℝ)|^8243 ≤ (1357890358111/3125000000000 : ℝ)^6195
        have hw : |(41758139/78125000 : ℝ)|=(41758139/78125000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5264051021/10000000000 : ℝ)|^8243 ≤ (2661163407461/6250000000000 : ℝ)^6195
        have hw : |(5264051021/10000000000 : ℝ)|=(5264051021/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-28474709/125000000 : ℝ)|^8243 ≤ (13968894009801/100000000000000 : ℝ)^6195
        have hw : |(-28474709/125000000 : ℝ)|=(28474709/125000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1050_s7_3 (p : ℝ) (hpa : (4121/1024 : ℝ) ≤ p) (hpb : p ≤ (8243/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (35022343/80000000 : ℝ)*x 0 + (2126010119/5000000000 : ℝ)*x 1 + (4507351519/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (35022343/80000000 : ℝ)^8243 ≤ (33316399601913/100000000000000 : ℝ)^6195 := by
    have hnat : (35022343 : ℕ)^8243*100000000000000^6195 ≤ 33316399601913^6195*80000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      35022343 80000000 33316399601913 100000000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2126010119/5000000000 : ℝ)^8243 ≤ (32048887121557/100000000000000 : ℝ)^6195 := by
    have hnat : (2126010119 : ℕ)^8243*100000000000000^6195 ≤ 32048887121557^6195*5000000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2126010119 5000000000 32048887121557 100000000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4507351519/10000000000 : ℝ)^8243 ≤ (17317356630421/50000000000000 : ℝ)^6195 := by
    have hnat : (4507351519 : ℕ)^8243*50000000000000^6195 ≤ 17317356630421^6195*10000000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4507351519 10000000000 17317356630421 50000000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8243/2048 : ℝ)) 8243 6195 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(35022343/80000000 : ℝ), (2126010119/5000000000 : ℝ), (4507351519/10000000000 : ℝ)] ![(33316399601913/100000000000000 : ℝ), (32048887121557/100000000000000 : ℝ), (17317356630421/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(35022343/80000000 : ℝ)|^8243 ≤ (33316399601913/100000000000000 : ℝ)^6195
        have hw : |(35022343/80000000 : ℝ)|=(35022343/80000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2126010119/5000000000 : ℝ)|^8243 ≤ (32048887121557/100000000000000 : ℝ)^6195
        have hw : |(2126010119/5000000000 : ℝ)|=(2126010119/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4507351519/10000000000 : ℝ)|^8243 ≤ (17317356630421/50000000000000 : ℝ)^6195
        have hw : |(4507351519/10000000000 : ℝ)|=(4507351519/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1050_s7_4 (p : ℝ) (hpa : (4121/1024 : ℝ) ≤ p) (hpb : p ≤ (8243/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (-2211665161/10000000000 : ℝ)*x 0 + (13160947/25000000 : ℝ)*x 1 + (5394417551/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2211665161/10000000000 : ℝ)^8243 ≤ (6715226939111/50000000000000 : ℝ)^6195 := by
    have hnat : (2211665161 : ℕ)^8243*50000000000000^6195 ≤ 6715226939111^6195*10000000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2211665161 10000000000 6715226939111 50000000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (13160947/25000000 : ℝ)^8243 ≤ (42582142295533/100000000000000 : ℝ)^6195 := by
    have hnat : (13160947 : ℕ)^8243*100000000000000^6195 ≤ 42582142295533^6195*25000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      13160947 25000000 42582142295533 100000000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5394417551/10000000000 : ℝ)^8243 ≤ (43987403811659/100000000000000 : ℝ)^6195 := by
    have hnat : (5394417551 : ℕ)^8243*100000000000000^6195 ≤ 43987403811659^6195*10000000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5394417551 10000000000 43987403811659 100000000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8243/2048 : ℝ)) 8243 6195 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-2211665161/10000000000 : ℝ), (13160947/25000000 : ℝ), (5394417551/10000000000 : ℝ)] ![(6715226939111/50000000000000 : ℝ), (42582142295533/100000000000000 : ℝ), (43987403811659/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-2211665161/10000000000 : ℝ)|^8243 ≤ (6715226939111/50000000000000 : ℝ)^6195
        have hw : |(-2211665161/10000000000 : ℝ)|=(2211665161/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(13160947/25000000 : ℝ)|^8243 ≤ (42582142295533/100000000000000 : ℝ)^6195
        have hw : |(13160947/25000000 : ℝ)|=(13160947/25000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5394417551/10000000000 : ℝ)|^8243 ≤ (43987403811659/100000000000000 : ℝ)^6195
        have hw : |(5394417551/10000000000 : ℝ)|=(5394417551/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1050_s7_5 (p : ℝ) (hpa : (4121/1024 : ℝ) ≤ p) (hpb : p ≤ (8243/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (5312164269/10000000000 : ℝ)*x 0 + (-2147610241/10000000000 : ℝ)*x 1 + (5394417551/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5312164269/10000000000 : ℝ)^8243 ≤ (43097216774651/100000000000000 : ℝ)^6195 := by
    have hnat : (5312164269 : ℕ)^8243*100000000000000^6195 ≤ 43097216774651^6195*10000000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5312164269 10000000000 43097216774651 100000000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2147610241/10000000000 : ℝ)^8243 ≤ (6457689699359/50000000000000 : ℝ)^6195 := by
    have hnat : (2147610241 : ℕ)^8243*50000000000000^6195 ≤ 6457689699359^6195*10000000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2147610241 10000000000 6457689699359 50000000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5394417551/10000000000 : ℝ)^8243 ≤ (43987403811659/100000000000000 : ℝ)^6195 := by
    have hnat : (5394417551 : ℕ)^8243*100000000000000^6195 ≤ 43987403811659^6195*10000000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5394417551 10000000000 43987403811659 100000000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8243/2048 : ℝ)) 8243 6195 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5312164269/10000000000 : ℝ), (-2147610241/10000000000 : ℝ), (5394417551/10000000000 : ℝ)] ![(43097216774651/100000000000000 : ℝ), (6457689699359/50000000000000 : ℝ), (43987403811659/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5312164269/10000000000 : ℝ)|^8243 ≤ (43097216774651/100000000000000 : ℝ)^6195
        have hw : |(5312164269/10000000000 : ℝ)|=(5312164269/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2147610241/10000000000 : ℝ)|^8243 ≤ (6457689699359/50000000000000 : ℝ)^6195
        have hw : |(-2147610241/10000000000 : ℝ)|=(2147610241/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5394417551/10000000000 : ℝ)|^8243 ≤ (43987403811659/100000000000000 : ℝ)^6195
        have hw : |(5394417551/10000000000 : ℝ)|=(5394417551/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1050_s7_6 (p : ℝ) (hpa : (4121/1024 : ℝ) ≤ p) (hpb : p ≤ (8243/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (531216427/1000000000 : ℝ)*x 0 + (5394417551/10000000000 : ℝ)*x 1 + (-2147610241/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (531216427/1000000000 : ℝ)^8243 ≤ (8619443357089/20000000000000 : ℝ)^6195 := by
    have hnat : (531216427 : ℕ)^8243*20000000000000^6195 ≤ 8619443357089^6195*1000000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      531216427 1000000000 8619443357089 20000000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5394417551/10000000000 : ℝ)^8243 ≤ (43987403811659/100000000000000 : ℝ)^6195 := by
    have hnat : (5394417551 : ℕ)^8243*100000000000000^6195 ≤ 43987403811659^6195*10000000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5394417551 10000000000 43987403811659 100000000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2147610241/10000000000 : ℝ)^8243 ≤ (6457689699359/50000000000000 : ℝ)^6195 := by
    have hnat : (2147610241 : ℕ)^8243*50000000000000^6195 ≤ 6457689699359^6195*10000000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2147610241 10000000000 6457689699359 50000000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8243/2048 : ℝ)) 8243 6195 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(531216427/1000000000 : ℝ), (5394417551/10000000000 : ℝ), (-2147610241/10000000000 : ℝ)] ![(8619443357089/20000000000000 : ℝ), (43987403811659/100000000000000 : ℝ), (6457689699359/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(531216427/1000000000 : ℝ)|^8243 ≤ (8619443357089/20000000000000 : ℝ)^6195
        have hw : |(531216427/1000000000 : ℝ)|=(531216427/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5394417551/10000000000 : ℝ)|^8243 ≤ (43987403811659/100000000000000 : ℝ)^6195
        have hw : |(5394417551/10000000000 : ℝ)|=(5394417551/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2147610241/10000000000 : ℝ)|^8243 ≤ (6457689699359/50000000000000 : ℝ)^6195
        have hw : |(-2147610241/10000000000 : ℝ)|=(2147610241/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1050_s7_7 (p : ℝ) (hpa : (4121/1024 : ℝ) ≤ p) (hpb : p ≤ (8243/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (2188901429/5000000000 : ℝ)*x 0 + (563338919/1250000000 : ℝ)*x 1 + (850532551/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2188901429/5000000000 : ℝ)^8243 ≤ (6663300138377/20000000000000 : ℝ)^6195 := by
    have hnat : (2188901429 : ℕ)^8243*20000000000000^6195 ≤ 6663300138377^6195*5000000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2188901429 5000000000 6663300138377 20000000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (563338919/1250000000 : ℝ)^8243 ≤ (1731408407321/5000000000000 : ℝ)^6195 := by
    have hnat : (563338919 : ℕ)^8243*5000000000000^6195 ≤ 1731408407321^6195*1250000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      563338919 1250000000 1731408407321 5000000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (850532551/2000000000 : ℝ)^8243 ≤ (16027665572337/50000000000000 : ℝ)^6195 := by
    have hnat : (850532551 : ℕ)^8243*50000000000000^6195 ≤ 16027665572337^6195*2000000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      850532551 2000000000 16027665572337 50000000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8243/2048 : ℝ)) 8243 6195 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2188901429/5000000000 : ℝ), (563338919/1250000000 : ℝ), (850532551/2000000000 : ℝ)] ![(6663300138377/20000000000000 : ℝ), (1731408407321/5000000000000 : ℝ), (16027665572337/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2188901429/5000000000 : ℝ)|^8243 ≤ (6663300138377/20000000000000 : ℝ)^6195
        have hw : |(2188901429/5000000000 : ℝ)|=(2188901429/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(563338919/1250000000 : ℝ)|^8243 ≤ (1731408407321/5000000000000 : ℝ)^6195
        have hw : |(563338919/1250000000 : ℝ)|=(563338919/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(850532551/2000000000 : ℝ)|^8243 ≤ (16027665572337/50000000000000 : ℝ)^6195
        have hw : |(850532551/2000000000 : ℝ)|=(850532551/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1050_s7 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4121/1024 : ℝ) ≤ p) (hpb : p ≤ (8243/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (73840941/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (7003/50000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11217/100000 : ℝ)*pair X i i ≤ pair X i h) :
    (11227/100000 : ℝ)*pair X 0 0 ≤ pair X 0 1 ∧ pair X 0 1 ≤ (2799/20000 : ℝ)*pair X 0 0 := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (7003/50000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (11217/100000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (7003/50000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (11217/100000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (7003/50000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (11217/100000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (7003/50000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (11217/100000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (7003/50000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (11217/100000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (7003/50000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (11217/100000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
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
  have hpowlo : (11217/100000 : ℝ) ^ (4121/1024 : ℝ) ≤ (1875946822915659/12500000000000000000 : ℝ) := by
    have hpowers : (11217/100000 : ℝ)^4121 ≤ (1875946822915659/12500000000000000000 : ℝ)^1024 := by
      have hnat : (11217 : ℕ)^4121*12500000000000000000^1024 ≤ 1875946822915659^1024*100000^4121 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        11217 100000 1875946822915659 12500000000000000000 4121 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (11217/100000 : ℝ)) (X := (1875946822915659/12500000000000000000 : ℝ)) (by norm_num) (by norm_num) 4121 1024 (by norm_num) hpowers
    exact h
  have hpowhi : (7003/50000 : ℝ) ^ (4121/1024 : ℝ) ≤ (146715007105573/400000000000000000 : ℝ) := by
    have hpowers : (7003/50000 : ℝ)^4121 ≤ (146715007105573/400000000000000000 : ℝ)^1024 := by
      have hnat : (7003 : ℕ)^4121*400000000000000000^1024 ≤ 146715007105573^1024*50000^4121 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        7003 50000 146715007105573 400000000000000000 4121 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (7003/50000 : ℝ)) (X := (146715007105573/400000000000000000 : ℝ)) (by norm_num) (by norm_num) 4121 1024 (by norm_num) hpowers
    exact h
  have hcorner00 : (6251875946822915659/6250000000000000000 : ℝ) ≤ (2500186435615549/2500000000000000 : ℝ) ^ (4121/1024 : ℝ) := by
    have hpowers : (6251875946822915659/6250000000000000000 : ℝ)^1024 ≤ (2500186435615549/2500000000000000 : ℝ)^4121 := by
      have hnat : (6251875946822915659 : ℕ)^1024*2500000000000000^4121 ≤ 2500186435615549^4121*6250000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        6251875946822915659 6250000000000000000 2500186435615549 2500000000000000 1024 4121 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2500186435615549/2500000000000000 : ℝ)) (X := (6251875946822915659/6250000000000000000 : ℝ)) (by norm_num) 4121 1024 (by norm_num) hpowers
    exact h
  have hcorner10 : (50025843163179859261/50000000000000000000 : ℝ) ≤ (10001284069936417/10000000000000000 : ℝ) ^ (4121/1024 : ℝ) := by
    have hpowers : (50025843163179859261/50000000000000000000 : ℝ)^1024 ≤ (10001284069936417/10000000000000000 : ℝ)^4121 := by
      have hnat : (50025843163179859261 : ℕ)^1024*10000000000000000^4121 ≤ 10001284069936417^4121*50000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50025843163179859261 50000000000000000000 10001284069936417 10000000000000000 1024 4121 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10001284069936417/10000000000000000 : ℝ)) (X := (50025843163179859261/50000000000000000000 : ℝ)) (by norm_num) 4121 1024 (by norm_num) hpowers
    exact h
  have hcorner11 : (200146715007105573/200000000000000000 : ℝ) ≤ (5000911198705319/5000000000000000 : ℝ) ^ (4121/1024 : ℝ) := by
    have hpowers : (200146715007105573/200000000000000000 : ℝ)^1024 ≤ (5000911198705319/5000000000000000 : ℝ)^4121 := by
      have hnat : (200146715007105573 : ℕ)^1024*5000000000000000^4121 ≤ 5000911198705319^4121*200000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        200146715007105573 200000000000000000 5000911198705319 5000000000000000 1024 4121 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5000911198705319/5000000000000000 : ℝ)) (X := (200146715007105573/200000000000000000 : ℝ)) (by norm_num) 4121 1024 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(1875946822915659/12500000000000000000 : ℝ) ≤ ((2788000303717039073/2789000000000000000 : ℝ)+2*(538327474221/278900000000000 : ℝ)*(11217/100000 : ℝ))^(4121/1024 : ℝ) := by
    rw [show (2788000303717039073/2789000000000000000 : ℝ)+2*(538327474221/278900000000000 : ℝ)*(11217/100000 : ℝ)=(2500186435615549/2500000000000000 : ℝ) by norm_num, show 1+2*(1875946822915659/12500000000000000000 : ℝ)=(6251875946822915659/6250000000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(146715007105573/400000000000000000 : ℝ)+(1875946822915659/12500000000000000000 : ℝ) ≤ ((2788000303717039073/2789000000000000000 : ℝ)+(538327474221/278900000000000 : ℝ)*((7003/50000 : ℝ)+(11217/100000 : ℝ)))^(4121/1024 : ℝ) := by
    rw [show (2788000303717039073/2789000000000000000 : ℝ)+(538327474221/278900000000000 : ℝ)*((7003/50000 : ℝ)+(11217/100000 : ℝ))=(10001284069936417/10000000000000000 : ℝ) by norm_num, show 1+(146715007105573/400000000000000000 : ℝ)+(1875946822915659/12500000000000000000 : ℝ)=(50025843163179859261/50000000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(146715007105573/400000000000000000 : ℝ) ≤ ((2788000303717039073/2789000000000000000 : ℝ)+2*(538327474221/278900000000000 : ℝ)*(7003/50000 : ℝ))^(4121/1024 : ℝ) := by
    rw [show (2788000303717039073/2789000000000000000 : ℝ)+2*(538327474221/278900000000000 : ℝ)*(7003/50000 : ℝ)=(5000911198705319/5000000000000000 : ℝ) by norm_num, show 1+2*(146715007105573/400000000000000000 : ℝ)=(200146715007105573/200000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (2788000303717039073/2789000000000000000 : ℝ)*(X 1 0+X 2 0)+(538327474221/278900000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4121/1024 : ℝ)) (lo := (11217/100000 : ℝ)) (hi := (7003/50000 : ℝ)) (c := (2788000303717039073/2789000000000000000 : ℝ)) (alpha := (538327474221/278900000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (2788000303717039073/2789000000000000000 : ℝ)*(X 0 1+X 2 1)+(538327474221/278900000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4121/1024 : ℝ)) (lo := (11217/100000 : ℝ)) (hi := (7003/50000 : ℝ)) (c := (2788000303717039073/2789000000000000000 : ℝ)) (alpha := (538327474221/278900000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (2788000303717039073/2789000000000000000 : ℝ)*(X 0 2+X 1 2)+(538327474221/278900000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4121/1024 : ℝ)) (lo := (11217/100000 : ℝ)) (hi := (7003/50000 : ℝ)) (c := (2788000303717039073/2789000000000000000 : ℝ)) (alpha := (538327474221/278900000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-110583007/500000000 : ℝ)*X 0 0+(5394746487/10000000000 : ℝ)*X 0 1+(5264050963/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1050_s7_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((534504171/1000000000 : ℝ)*X 1 0+(-2277976643/10000000000 : ℝ)*X 1 1+(2632025581/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1050_s7_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((41758139/78125000 : ℝ)*X 2 0+(5264051021/10000000000 : ℝ)*X 2 1+(-28474709/125000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1050_s7_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((35022343/80000000 : ℝ)*X 0 0+(2126010119/5000000000 : ℝ)*X 0 1+(4507351519/10000000000 : ℝ)*X 0 2+(35022343/80000000 : ℝ)*X 1 0+(2126010119/5000000000 : ℝ)*X 1 1+(4507351519/10000000000 : ℝ)*X 1 2+(35022343/80000000 : ℝ)*X 2 0+(2126010119/5000000000 : ℝ)*X 2 1+(4507351519/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1050_s7_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-2211665161/10000000000 : ℝ)*X 0 0+(13160947/25000000 : ℝ)*X 0 1+(5394417551/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1050_s7_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((5312164269/10000000000 : ℝ)*X 1 0+(-2147610241/10000000000 : ℝ)*X 1 1+(5394417551/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1050_s7_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((531216427/1000000000 : ℝ)*X 2 0+(5394417551/10000000000 : ℝ)*X 2 1+(-2147610241/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1050_s7_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((2188901429/5000000000 : ℝ)*X 0 0+(563338919/1250000000 : ℝ)*X 0 1+(850532551/2000000000 : ℝ)*X 0 2+(2188901429/5000000000 : ℝ)*X 1 0+(563338919/1250000000 : ℝ)*X 1 1+(850532551/2000000000 : ℝ)*X 1 2+(2188901429/5000000000 : ℝ)*X 2 0+(563338919/1250000000 : ℝ)*X 2 1+(850532551/2000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1050_s7_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  simp only [pair0,Pi.add_apply]
  constructor
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (68854923471996365520111/13945000000000000000000000000 : ℝ) := by norm_num
    linear_combination (1246510499/100000000000000 : ℝ)*(base19) + (652535789/50000000000000 : ℝ)*(base23) + (221827441/100000000000000 : ℝ)*(upper3) + (15720393/50000000000000 : ℝ)*(upper4) + (16148681/20000000000000 : ℝ)*(upper5) + (5783986720482861/100000000000000 : ℝ)*(major0) + (5783986720482861/100000000000000 : ℝ)*(major1) + (5783986720482861/100000000000000 : ℝ)*(major2) + (3825707925569953/50000000000000 : ℝ)*(sp0) + (7651454551791453/100000000000000 : ℝ)*(sp1) + (3825727246615187/50000000000000 : ℝ)*(sp2) + (1958248550360159/50000000000000 : ℝ)*(sp3) + (19973581023/50000000000000 : ℝ)*(sp4) + (20377356553/100000000000000 : ℝ)*(sp7) + (489564684759609/12500000000000 : ℝ)*(f.failure) + (7651455798301951/100000000000000 : ℝ)*(f.sum) + (118886072640571/13945000000000000000000000000 : ℝ)*base65 + (5149705866935162147/278900000000000000000000000000000 : ℝ)*base68 + (329640225265737853/278900000000000000000000000000000 : ℝ)*base69 + (23569236996037853/278900000000000000000000000000000 : ℝ)*base71 + (16347856722659/3486250000000000000000000000 : ℝ)*base73 + (7182759850576062147/278900000000000000000000000000000 : ℝ)*base76 + (411997289291837853/278900000000000000000000000000000 : ℝ)*base77 + (5115366815379962147/278900000000000000000000000000000 : ℝ)*base80 + (29834762719629/3486250000000000000000000000 : ℝ)*base81 + (1/100000000000000 : ℝ)*base83 + (1/100000000000000 : ℝ)*base85 + (1/100000000000000 : ℝ)*base87 + (6102069/625000000000000000000 : ℝ)*base89 + (6102069/625000000000000000000 : ℝ)*base91 + (6102069/625000000000000000000 : ℝ)*base93 + (1/100000000000000 : ℝ)*base96 + hcertificate_margin
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (560284749412725708075059427/139450000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (187456019/25000000000000 : ℝ)*(base19) + (408513399/50000000000000 : ℝ)*(base23) + (16116297/20000000000000 : ℝ)*(upper3) + (14921303/50000000000000 : ℝ)*(lower4) + (41273353/50000000000000 : ℝ)*(upper5) + (5813134666525167/100000000000000 : ℝ)*(major0) + (5813134666525167/100000000000000 : ℝ)*(major1) + (5813134666525167/100000000000000 : ℝ)*(major2) + (253857779/1250000000000 : ℝ)*(sp1) + (21856007203/100000000000000 : ℝ)*(sp2) + (7690014739334157/100000000000000 : ℝ)*(sp4) + (96124921011097/1250000000000 : ℝ)*(sp5) + (7689992066300157/100000000000000 : ℝ)*(sp6) + (393625445978889/10000000000000 : ℝ)*(sp7) + (393625445978889/10000000000000 : ℝ)*(f.failure) + (7690014739334157/100000000000000 : ℝ)*(f.sum) + (29500394450443/3486250000000000000000000000 : ℝ)*base65 + (573795492643920191/278900000000000000000000000000000 : ℝ)*base67 + (1537442244718620191/278900000000000000000000000000000 : ℝ)*base69 + (1632245708761920191/278900000000000000000000000000000 : ℝ)*base71 + (49308312334707/13945000000000000000000000000 : ℝ)*base73 + (3923258242980920191/278900000000000000000000000000000 : ℝ)*base75 + (1572427834639479809/278900000000000000000000000000000 : ℝ)*base78 + (2846547137969079809/278900000000000000000000000000000 : ℝ)*base80 + (47970805612661/6972500000000000000000000000 : ℝ)*base81 + (1/100000000000000 : ℝ)*base86 + (1/100000000000000 : ℝ)*base87 + (5105451/500000000000000000000 : ℝ)*base90 + (5105451/500000000000000000000 : ℝ)*base92 + (5105451/500000000000000000000 : ℝ)*base94 + hcertificate_margin
theorem rectangle_w1050_s7 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4121/1024 : ℝ) ≤ p) (hpb : p ≤ (8243/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (73840941/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (7003/50000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11217/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (11227/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (2799/20000 : ℝ)*pair X i i := by
  exact frame_interval_of_base (base_rectangle_w1050_s7 p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 40000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle HlawkaSchatten.DiagonalCutoff6
theorem support_rectangle_w1050_s8_0 (p : ℝ) (hpa : (4121/1024 : ℝ) ≤ p) (hpb : p ≤ (8243/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (-2211671783/10000000000 : ℝ)*x 0 + (5394631793/10000000000 : ℝ)*x 1 + (658019731/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2211671783/10000000000 : ℝ)^8243 ≤ (6715253692247/50000000000000 : ℝ)^6195 := by
    have hnat : (2211671783 : ℕ)^8243*50000000000000^6195 ≤ 6715253692247^6195*10000000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2211671783 10000000000 6715253692247 50000000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5394631793/10000000000 : ℝ)^8243 ≤ (43989728342029/100000000000000 : ℝ)^6195 := by
    have hnat : (5394631793 : ℕ)^8243*100000000000000^6195 ≤ 43989728342029^6195*10000000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5394631793 10000000000 43989728342029 100000000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (658019731/1250000000 : ℝ)^8243 ≤ (10644941063701/25000000000000 : ℝ)^6195 := by
    have hnat : (658019731 : ℕ)^8243*25000000000000^6195 ≤ 10644941063701^6195*1250000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      658019731 1250000000 10644941063701 25000000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8243/2048 : ℝ)) 8243 6195 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-2211671783/10000000000 : ℝ), (5394631793/10000000000 : ℝ), (658019731/1250000000 : ℝ)] ![(6715253692247/50000000000000 : ℝ), (43989728342029/100000000000000 : ℝ), (10644941063701/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-2211671783/10000000000 : ℝ)|^8243 ≤ (6715253692247/50000000000000 : ℝ)^6195
        have hw : |(-2211671783/10000000000 : ℝ)|=(2211671783/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5394631793/10000000000 : ℝ)|^8243 ≤ (43989728342029/100000000000000 : ℝ)^6195
        have hw : |(5394631793/10000000000 : ℝ)|=(5394631793/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(658019731/1250000000 : ℝ)|^8243 ≤ (10644941063701/25000000000000 : ℝ)^6195
        have hw : |(658019731/1250000000 : ℝ)|=(658019731/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1050_s8_1 (p : ℝ) (hpa : (4121/1024 : ℝ) ≤ p) (hpb : p ≤ (8243/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (2672506313/5000000000 : ℝ)*x 0 + (-1138937239/5000000000 : ℝ)*x 1 + (1052831569/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2672506313/5000000000 : ℝ)^8243 ≤ (43452175970679/100000000000000 : ℝ)^6195 := by
    have hnat : (2672506313 : ℕ)^8243*100000000000000^6195 ≤ 43452175970679^6195*5000000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2672506313 5000000000 43452175970679 100000000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1138937239/5000000000 : ℝ)^8243 ≤ (6984029892743/50000000000000 : ℝ)^6195 := by
    have hnat : (1138937239 : ℕ)^8243*50000000000000^6195 ≤ 6984029892743^6195*5000000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1138937239 5000000000 6984029892743 50000000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1052831569/2000000000 : ℝ)^8243 ≤ (10644941055629/25000000000000 : ℝ)^6195 := by
    have hnat : (1052831569 : ℕ)^8243*25000000000000^6195 ≤ 10644941055629^6195*2000000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1052831569 2000000000 10644941055629 25000000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8243/2048 : ℝ)) 8243 6195 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2672506313/5000000000 : ℝ), (-1138937239/5000000000 : ℝ), (1052831569/2000000000 : ℝ)] ![(43452175970679/100000000000000 : ℝ), (6984029892743/50000000000000 : ℝ), (10644941055629/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2672506313/5000000000 : ℝ)|^8243 ≤ (43452175970679/100000000000000 : ℝ)^6195
        have hw : |(2672506313/5000000000 : ℝ)|=(2672506313/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1138937239/5000000000 : ℝ)|^8243 ≤ (6984029892743/50000000000000 : ℝ)^6195
        have hw : |(-1138937239/5000000000 : ℝ)|=(1138937239/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1052831569/2000000000 : ℝ)|^8243 ≤ (10644941055629/25000000000000 : ℝ)^6195
        have hw : |(1052831569/2000000000 : ℝ)|=(1052831569/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1050_s8_2 (p : ℝ) (hpa : (4121/1024 : ℝ) ≤ p) (hpb : p ≤ (8243/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (5345012627/10000000000 : ℝ)*x 0 + (5264157833/10000000000 : ℝ)*x 1 + (-1138937247/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5345012627/10000000000 : ℝ)^8243 ≤ (5431521997687/12500000000000 : ℝ)^6195 := by
    have hnat : (5345012627 : ℕ)^8243*12500000000000^6195 ≤ 5431521997687^6195*10000000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5345012627 10000000000 5431521997687 12500000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5264157833/10000000000 : ℝ)^8243 ≤ (10644941023341/25000000000000 : ℝ)^6195 := by
    have hnat : (5264157833 : ℕ)^8243*25000000000000^6195 ≤ 10644941023341^6195*10000000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5264157833 10000000000 10644941023341 25000000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1138937247/5000000000 : ℝ)^8243 ≤ (6984029958017/50000000000000 : ℝ)^6195 := by
    have hnat : (1138937247 : ℕ)^8243*50000000000000^6195 ≤ 6984029958017^6195*5000000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1138937247 5000000000 6984029958017 50000000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8243/2048 : ℝ)) 8243 6195 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5345012627/10000000000 : ℝ), (5264157833/10000000000 : ℝ), (-1138937247/5000000000 : ℝ)] ![(5431521997687/12500000000000 : ℝ), (10644941023341/25000000000000 : ℝ), (6984029958017/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5345012627/10000000000 : ℝ)|^8243 ≤ (5431521997687/12500000000000 : ℝ)^6195
        have hw : |(5345012627/10000000000 : ℝ)|=(5345012627/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5264157833/10000000000 : ℝ)|^8243 ≤ (10644941023341/25000000000000 : ℝ)^6195
        have hw : |(5264157833/10000000000 : ℝ)|=(5264157833/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1138937247/5000000000 : ℝ)|^8243 ≤ (6984029958017/50000000000000 : ℝ)^6195
        have hw : |(-1138937247/5000000000 : ℝ)|=(1138937247/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1050_s8_3 (p : ℝ) (hpa : (4121/1024 : ℝ) ≤ p) (hpb : p ≤ (8243/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (4377798481/10000000000 : ℝ)*x 0 + (531529467/1250000000 : ℝ)*x 1 + (225356729/500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4377798481/10000000000 : ℝ)^8243 ≤ (33316456369447/100000000000000 : ℝ)^6195 := by
    have hnat : (4377798481 : ℕ)^8243*100000000000000^6195 ≤ 33316456369447^6195*10000000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4377798481 10000000000 33316456369447 100000000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (531529467/1250000000 : ℝ)^8243 ≤ (32051048388953/100000000000000 : ℝ)^6195 := by
    have hnat : (531529467 : ℕ)^8243*100000000000000^6195 ≤ 32051048388953^6195*1250000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      531529467 1250000000 32051048388953 100000000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (225356729/500000000 : ℝ)^8243 ≤ (34632495226147/100000000000000 : ℝ)^6195 := by
    have hnat : (225356729 : ℕ)^8243*100000000000000^6195 ≤ 34632495226147^6195*500000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      225356729 500000000 34632495226147 100000000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8243/2048 : ℝ)) 8243 6195 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4377798481/10000000000 : ℝ), (531529467/1250000000 : ℝ), (225356729/500000000 : ℝ)] ![(33316456369447/100000000000000 : ℝ), (32051048388953/100000000000000 : ℝ), (34632495226147/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4377798481/10000000000 : ℝ)|^8243 ≤ (33316456369447/100000000000000 : ℝ)^6195
        have hw : |(4377798481/10000000000 : ℝ)|=(4377798481/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(531529467/1250000000 : ℝ)|^8243 ≤ (32051048388953/100000000000000 : ℝ)^6195
        have hw : |(531529467/1250000000 : ℝ)|=(531529467/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(225356729/500000000 : ℝ)|^8243 ≤ (34632495226147/100000000000000 : ℝ)^6195
        have hw : |(225356729/500000000 : ℝ)|=(225356729/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1050_s8_4 (p : ℝ) (hpa : (4121/1024 : ℝ) ≤ p) (hpb : p ≤ (8243/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (-276459607/1250000000 : ℝ)*x 0 + (2632242141/5000000000 : ℝ)*x 1 + (2697152103/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (276459607/1250000000 : ℝ)^8243 ≤ (6715274187381/50000000000000 : ℝ)^6195 := by
    have hnat : (276459607 : ℕ)^8243*50000000000000^6195 ≤ 6715274187381^6195*1250000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      276459607 1250000000 6715274187381 50000000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2632242141/5000000000 : ℝ)^8243 ≤ (8516655515719/20000000000000 : ℝ)^6195 := by
    have hnat : (2632242141 : ℕ)^8243*20000000000000^6195 ≤ 8516655515719^6195*5000000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2632242141 5000000000 8516655515719 20000000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2697152103/5000000000 : ℝ)^8243 ≤ (43986174028283/100000000000000 : ℝ)^6195 := by
    have hnat : (2697152103 : ℕ)^8243*100000000000000^6195 ≤ 43986174028283^6195*5000000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2697152103 5000000000 43986174028283 100000000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8243/2048 : ℝ)) 8243 6195 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-276459607/1250000000 : ℝ), (2632242141/5000000000 : ℝ), (2697152103/5000000000 : ℝ)] ![(6715274187381/50000000000000 : ℝ), (8516655515719/20000000000000 : ℝ), (43986174028283/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-276459607/1250000000 : ℝ)|^8243 ≤ (6715274187381/50000000000000 : ℝ)^6195
        have hw : |(-276459607/1250000000 : ℝ)|=(276459607/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2632242141/5000000000 : ℝ)|^8243 ≤ (8516655515719/20000000000000 : ℝ)^6195
        have hw : |(2632242141/5000000000 : ℝ)|=(2632242141/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2697152103/5000000000 : ℝ)|^8243 ≤ (43986174028283/100000000000000 : ℝ)^6195
        have hw : |(2697152103/5000000000 : ℝ)|=(2697152103/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1050_s8_5 (p : ℝ) (hpa : (4121/1024 : ℝ) ≤ p) (hpb : p ≤ (8243/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (1062438223/2000000000 : ℝ)*x 0 + (-1073863837/5000000000 : ℝ)*x 1 + (674288029/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1062438223/2000000000 : ℝ)^8243 ≤ (21548753288421/50000000000000 : ℝ)^6195 := by
    have hnat : (1062438223 : ℕ)^8243*50000000000000^6195 ≤ 21548753288421^6195*2000000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1062438223 2000000000 21548753288421 50000000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1073863837/5000000000 : ℝ)^8243 ≤ (6458159549949/50000000000000 : ℝ)^6195 := by
    have hnat : (1073863837 : ℕ)^8243*50000000000000^6195 ≤ 6458159549949^6195*5000000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1073863837 5000000000 6458159549949 50000000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (674288029/1250000000 : ℝ)^8243 ≤ (43986174310379/100000000000000 : ℝ)^6195 := by
    have hnat : (674288029 : ℕ)^8243*100000000000000^6195 ≤ 43986174310379^6195*1250000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      674288029 1250000000 43986174310379 100000000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8243/2048 : ℝ)) 8243 6195 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1062438223/2000000000 : ℝ), (-1073863837/5000000000 : ℝ), (674288029/1250000000 : ℝ)] ![(21548753288421/50000000000000 : ℝ), (6458159549949/50000000000000 : ℝ), (43986174310379/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1062438223/2000000000 : ℝ)|^8243 ≤ (21548753288421/50000000000000 : ℝ)^6195
        have hw : |(1062438223/2000000000 : ℝ)|=(1062438223/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1073863837/5000000000 : ℝ)|^8243 ≤ (6458159549949/50000000000000 : ℝ)^6195
        have hw : |(-1073863837/5000000000 : ℝ)|=(1073863837/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(674288029/1250000000 : ℝ)|^8243 ≤ (43986174310379/100000000000000 : ℝ)^6195
        have hw : |(674288029/1250000000 : ℝ)|=(674288029/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1050_s8_6 (p : ℝ) (hpa : (4121/1024 : ℝ) ≤ p) (hpb : p ≤ (8243/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (2656095129/5000000000 : ℝ)*x 0 + (5394304089/10000000000 : ℝ)*x 1 + (-2147729023/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2656095129/5000000000 : ℝ)^8243 ≤ (10774374331383/25000000000000 : ℝ)^6195 := by
    have hnat : (2656095129 : ℕ)^8243*25000000000000^6195 ≤ 10774374331383^6195*5000000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2656095129 5000000000 10774374331383 25000000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5394304089/10000000000 : ℝ)^8243 ≤ (43986172758847/100000000000000 : ℝ)^6195 := by
    have hnat : (5394304089 : ℕ)^8243*100000000000000^6195 ≤ 43986172758847^6195*10000000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5394304089 10000000000 43986172758847 100000000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2147729023/10000000000 : ℝ)^8243 ≤ (12916329894721/100000000000000 : ℝ)^6195 := by
    have hnat : (2147729023 : ℕ)^8243*100000000000000^6195 ≤ 12916329894721^6195*10000000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2147729023 10000000000 12916329894721 100000000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8243/2048 : ℝ)) 8243 6195 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2656095129/5000000000 : ℝ), (5394304089/10000000000 : ℝ), (-2147729023/10000000000 : ℝ)] ![(10774374331383/25000000000000 : ℝ), (43986172758847/100000000000000 : ℝ), (12916329894721/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2656095129/5000000000 : ℝ)|^8243 ≤ (10774374331383/25000000000000 : ℝ)^6195
        have hw : |(2656095129/5000000000 : ℝ)|=(2656095129/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5394304089/10000000000 : ℝ)|^8243 ≤ (43986172758847/100000000000000 : ℝ)^6195
        have hw : |(5394304089/10000000000 : ℝ)|=(5394304089/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2147729023/10000000000 : ℝ)|^8243 ≤ (12916329894721/100000000000000 : ℝ)^6195
        have hw : |(-2147729023/10000000000 : ℝ)|=(2147729023/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1050_s8_7 (p : ℝ) (hpa : (4121/1024 : ℝ) ≤ p) (hpb : p ≤ (8243/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (4377807579/10000000000 : ℝ)*x 0 + (4506496679/10000000000 : ℝ)*x 1 + (265804801/625000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4377807579/10000000000 : ℝ)^8243 ≤ (33316548497757/100000000000000 : ℝ)^6195 := by
    have hnat : (4377807579 : ℕ)^8243*100000000000000^6195 ≤ 33316548497757^6195*10000000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4377807579 10000000000 33316548497757 100000000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4506496679/10000000000 : ℝ)^8243 ≤ (6925194676543/20000000000000 : ℝ)^6195 := by
    have hnat : (4506496679 : ℕ)^8243*20000000000000^6195 ≤ 6925194676543^6195*10000000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4506496679 10000000000 6925194676543 20000000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (265804801/625000000 : ℝ)^8243 ≤ (32057478107261/100000000000000 : ℝ)^6195 := by
    have hnat : (265804801 : ℕ)^8243*100000000000000^6195 ≤ 32057478107261^6195*625000000^8243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      265804801 625000000 32057478107261 100000000000000 8243 6195 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8243/2048 : ℝ)) 8243 6195 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4377807579/10000000000 : ℝ), (4506496679/10000000000 : ℝ), (265804801/625000000 : ℝ)] ![(33316548497757/100000000000000 : ℝ), (6925194676543/20000000000000 : ℝ), (32057478107261/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4377807579/10000000000 : ℝ)|^8243 ≤ (33316548497757/100000000000000 : ℝ)^6195
        have hw : |(4377807579/10000000000 : ℝ)|=(4377807579/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4506496679/10000000000 : ℝ)|^8243 ≤ (6925194676543/20000000000000 : ℝ)^6195
        have hw : |(4506496679/10000000000 : ℝ)|=(4506496679/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(265804801/625000000 : ℝ)|^8243 ≤ (32057478107261/100000000000000 : ℝ)^6195
        have hw : |(265804801/625000000 : ℝ)|=(265804801/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1050_s8 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4121/1024 : ℝ) ≤ p) (hpb : p ≤ (8243/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (73840941/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2799/20000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11227/100000 : ℝ)*pair X i i ≤ pair X i h) :
    (11229/100000 : ℝ)*pair X 0 0 ≤ pair X 0 1 ∧ pair X 0 1 ≤ (13993/100000 : ℝ)*pair X 0 0 := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (2799/20000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (11227/100000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (2799/20000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (11227/100000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (2799/20000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (11227/100000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (2799/20000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (11227/100000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (2799/20000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (11227/100000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (2799/20000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (11227/100000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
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
  have hpowlo : (11227/100000 : ℝ) ^ (4121/1024 : ℝ) ≤ (7530745554257159/50000000000000000000 : ℝ) := by
    have hpowers : (11227/100000 : ℝ)^4121 ≤ (7530745554257159/50000000000000000000 : ℝ)^1024 := by
      have hnat : (11227 : ℕ)^4121*50000000000000000000^1024 ≤ 7530745554257159^1024*100000^4121 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        11227 100000 7530745554257159 50000000000000000000 4121 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (11227/100000 : ℝ)) (X := (7530745554257159/50000000000000000000 : ℝ)) (by norm_num) (by norm_num) 4121 1024 (by norm_num) hpowers
    exact h
  have hpowhi : (2799/20000 : ℝ) ^ (4121/1024 : ℝ) ≤ (1142592481438643/3125000000000000000 : ℝ) := by
    have hpowers : (2799/20000 : ℝ)^4121 ≤ (1142592481438643/3125000000000000000 : ℝ)^1024 := by
      have hnat : (2799 : ℕ)^4121*3125000000000000000^1024 ≤ 1142592481438643^1024*20000^4121 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2799 20000 1142592481438643 3125000000000000000 4121 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (2799/20000 : ℝ)) (X := (1142592481438643/3125000000000000000 : ℝ)) (by norm_num) (by norm_num) 4121 1024 (by norm_num) hpowers
    exact h
  have hcorner00 : (25007530745554257159/25000000000000000000 : ℝ) ≤ (2500187105332231/2500000000000000 : ℝ) ^ (4121/1024 : ℝ) := by
    have hpowers : (25007530745554257159/25000000000000000000 : ℝ)^1024 ≤ (2500187105332231/2500000000000000 : ℝ)^4121 := by
      have hnat : (25007530745554257159 : ℕ)^1024*2500000000000000^4121 ≤ 2500187105332231^4121*25000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        25007530745554257159 25000000000000000000 2500187105332231 2500000000000000 1024 4121 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2500187105332231/2500000000000000 : ℝ)) (X := (25007530745554257159/25000000000000000000 : ℝ)) (by norm_num) 4121 1024 (by norm_num) hpowers
    exact h
  have hcorner10 : (50025812225257275447/50000000000000000000 : ℝ) ≤ (10001282533021107/10000000000000000 : ℝ) ^ (4121/1024 : ℝ) := by
    have hpowers : (50025812225257275447/50000000000000000000 : ℝ)^1024 ≤ (10001282533021107/10000000000000000 : ℝ)^4121 := by
      have hnat : (50025812225257275447 : ℕ)^1024*10000000000000000^4121 ≤ 10001282533021107^4121*50000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50025812225257275447 50000000000000000000 10001282533021107 10000000000000000 1024 4121 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10001282533021107/10000000000000000 : ℝ)) (X := (50025812225257275447/50000000000000000000 : ℝ)) (by norm_num) 4121 1024 (by norm_num) hpowers
    exact h
  have hcorner11 : (1563642592481438643/1562500000000000000 : ℝ) ≤ (1000181664471329/1000000000000000 : ℝ) ^ (4121/1024 : ℝ) := by
    have hpowers : (1563642592481438643/1562500000000000000 : ℝ)^1024 ≤ (1000181664471329/1000000000000000 : ℝ)^4121 := by
      have hnat : (1563642592481438643 : ℕ)^1024*1000000000000000^4121 ≤ 1000181664471329^4121*1562500000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1563642592481438643 1562500000000000000 1000181664471329 1000000000000000 1024 4121 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (1000181664471329/1000000000000000 : ℝ)) (X := (1563642592481438643/1562500000000000000 : ℝ)) (by norm_num) 4121 1024 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(7530745554257159/50000000000000000000 : ℝ) ≤ ((553401573726043691/553600000000000000 : ℝ)+2*(534111692183/276800000000000 : ℝ)*(11227/100000 : ℝ))^(4121/1024 : ℝ) := by
    rw [show (553401573726043691/553600000000000000 : ℝ)+2*(534111692183/276800000000000 : ℝ)*(11227/100000 : ℝ)=(2500187105332231/2500000000000000 : ℝ) by norm_num, show 1+2*(7530745554257159/50000000000000000000 : ℝ)=(25007530745554257159/25000000000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(1142592481438643/3125000000000000000 : ℝ)+(7530745554257159/50000000000000000000 : ℝ) ≤ ((553401573726043691/553600000000000000 : ℝ)+(534111692183/276800000000000 : ℝ)*((2799/20000 : ℝ)+(11227/100000 : ℝ)))^(4121/1024 : ℝ) := by
    rw [show (553401573726043691/553600000000000000 : ℝ)+(534111692183/276800000000000 : ℝ)*((2799/20000 : ℝ)+(11227/100000 : ℝ))=(10001282533021107/10000000000000000 : ℝ) by norm_num, show 1+(1142592481438643/3125000000000000000 : ℝ)+(7530745554257159/50000000000000000000 : ℝ)=(50025812225257275447/50000000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(1142592481438643/3125000000000000000 : ℝ) ≤ ((553401573726043691/553600000000000000 : ℝ)+2*(534111692183/276800000000000 : ℝ)*(2799/20000 : ℝ))^(4121/1024 : ℝ) := by
    rw [show (553401573726043691/553600000000000000 : ℝ)+2*(534111692183/276800000000000 : ℝ)*(2799/20000 : ℝ)=(1000181664471329/1000000000000000 : ℝ) by norm_num, show 1+2*(1142592481438643/3125000000000000000 : ℝ)=(1563642592481438643/1562500000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (553401573726043691/553600000000000000 : ℝ)*(X 1 0+X 2 0)+(534111692183/276800000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4121/1024 : ℝ)) (lo := (11227/100000 : ℝ)) (hi := (2799/20000 : ℝ)) (c := (553401573726043691/553600000000000000 : ℝ)) (alpha := (534111692183/276800000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (553401573726043691/553600000000000000 : ℝ)*(X 0 1+X 2 1)+(534111692183/276800000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4121/1024 : ℝ)) (lo := (11227/100000 : ℝ)) (hi := (2799/20000 : ℝ)) (c := (553401573726043691/553600000000000000 : ℝ)) (alpha := (534111692183/276800000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (553401573726043691/553600000000000000 : ℝ)*(X 0 2+X 1 2)+(534111692183/276800000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4121/1024 : ℝ)) (lo := (11227/100000 : ℝ)) (hi := (2799/20000 : ℝ)) (c := (553401573726043691/553600000000000000 : ℝ)) (alpha := (534111692183/276800000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-2211671783/10000000000 : ℝ)*X 0 0+(5394631793/10000000000 : ℝ)*X 0 1+(658019731/1250000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1050_s8_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((2672506313/5000000000 : ℝ)*X 1 0+(-1138937239/5000000000 : ℝ)*X 1 1+(1052831569/2000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1050_s8_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((5345012627/10000000000 : ℝ)*X 2 0+(5264157833/10000000000 : ℝ)*X 2 1+(-1138937247/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1050_s8_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((4377798481/10000000000 : ℝ)*X 0 0+(531529467/1250000000 : ℝ)*X 0 1+(225356729/500000000 : ℝ)*X 0 2+(4377798481/10000000000 : ℝ)*X 1 0+(531529467/1250000000 : ℝ)*X 1 1+(225356729/500000000 : ℝ)*X 1 2+(4377798481/10000000000 : ℝ)*X 2 0+(531529467/1250000000 : ℝ)*X 2 1+(225356729/500000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1050_s8_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-276459607/1250000000 : ℝ)*X 0 0+(2632242141/5000000000 : ℝ)*X 0 1+(2697152103/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1050_s8_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((1062438223/2000000000 : ℝ)*X 1 0+(-1073863837/5000000000 : ℝ)*X 1 1+(674288029/1250000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1050_s8_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((2656095129/5000000000 : ℝ)*X 2 0+(5394304089/10000000000 : ℝ)*X 2 1+(-2147729023/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1050_s8_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((4377807579/10000000000 : ℝ)*X 0 0+(4506496679/10000000000 : ℝ)*X 0 1+(265804801/625000000 : ℝ)*X 0 2+(4377807579/10000000000 : ℝ)*X 1 0+(4506496679/10000000000 : ℝ)*X 1 1+(265804801/625000000 : ℝ)*X 1 2+(4377807579/10000000000 : ℝ)*X 2 0+(4506496679/10000000000 : ℝ)*X 2 1+(265804801/625000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1050_s8_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  simp only [pair0,Pi.add_apply]
  constructor
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (113936180414503152647349/13840000000000000000000000000 : ℝ) := by norm_num
    linear_combination (1645913203/100000000000000 : ℝ)*(base19) + (1522102943/100000000000000 : ℝ)*(base23) + (13388637/20000000000000 : ℝ)*(lower2) + (109189649/50000000000000 : ℝ)*(upper3) + (25299503/25000000000000 : ℝ)*(upper5) + (5793813265441759/100000000000000 : ℝ)*(major0) + (5793813265441759/100000000000000 : ℝ)*(major1) + (5793813265441759/100000000000000 : ℝ)*(major2) + (7664411982610847/100000000000000 : ℝ)*(sp0) + (7664453272964649/100000000000000 : ℝ)*(sp1) + (1916113349193727/25000000000000 : ℝ)*(sp2) + (1961573274047181/50000000000000 : ℝ)*(sp3) + (8587253401/20000000000000 : ℝ)*(sp4) + (24789498531/100000000000000 : ℝ)*(sp7) + (1961585668796447/50000000000000 : ℝ)*(f.failure) + (7664454918877851/100000000000000 : ℝ)*(f.sum) + (27904796935703/13840000000000000000000000000 : ℝ)*base66 + (40522060122633531/55360000000000000000000000000000 : ℝ)*base68 + (580161943384566469/55360000000000000000000000000000 : ℝ)*base69 + (60651829869513531/55360000000000000000000000000000 : ℝ)*base72 + (21708742765337/13840000000000000000000000000 : ℝ)*base73 + (100438694236726469/55360000000000000000000000000000 : ℝ)*base75 + (114910444994633531/55360000000000000000000000000000 : ℝ)*base78 + (793449751410486469/55360000000000000000000000000000 : ℝ)*base79 + (41545228006537/13840000000000000000000000000 : ℝ)*base81 + (1/100000000000000 : ℝ)*base83 + (1/100000000000000 : ℝ)*base85 + (8936627/2500000000000000000000 : ℝ)*base89 + (8936627/2500000000000000000000 : ℝ)*base91 + (8936627/2500000000000000000000 : ℝ)*base93 + (1/100000000000000 : ℝ)*base96 + hcertificate_margin
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (148769298248746530271743/13840000000000000000000000000 : ℝ) := by norm_num
    linear_combination (84385407/6250000000000 : ℝ)*(base19) + (36929629/50000000000000 : ℝ)*(base23) + (31045327/25000000000000 : ℝ)*(upper1) + (234940851/100000000000000 : ℝ)*(upper2) + (22863073/50000000000000 : ℝ)*(upper3) + (5822953774064307/100000000000000 : ℝ)*(major0) + (5822953774064307/100000000000000 : ℝ)*(major1) + (5822953774064307/100000000000000 : ℝ)*(major2) + (2167272751/10000000000000 : ℝ)*(sp0) + (38510144939/50000000000000 : ℝ)*(sp1) + (770298223389709/10000000000000 : ℝ)*(sp4) + (770292553616821/10000000000000 : ℝ)*(sp5) + (7703003832765343/100000000000000 : ℝ)*(sp6) + (78858065663929/2000000000000 : ℝ)*(sp7) + (78858065663929/2000000000000 : ℝ)*(f.failure) + (38515019533123/500000000000 : ℝ)*(f.sum) + (53562534079019/13840000000000000000000000000 : ℝ)*base66 + (349084185580399137/55360000000000000000000000000000 : ℝ)*base67 + (251744262450799137/55360000000000000000000000000000 : ℝ)*base69 + (398109400488080863/55360000000000000000000000000000 : ℝ)*base72 + (48487643379659/13840000000000000000000000000 : ℝ)*base74 + (413931980598800863/55360000000000000000000000000000 : ℝ)*base76 + (59703392765840863/55360000000000000000000000000000 : ℝ)*base78 + (485262991967279137/55360000000000000000000000000000 : ℝ)*base79 + (28556301387941/13840000000000000000000000000 : ℝ)*base81 + (1/100000000000000 : ℝ)*base87 + (117189/100000000000000000000 : ℝ)*base89 + (117189/100000000000000000000 : ℝ)*base91 + (117189/100000000000000000000 : ℝ)*base93 + hcertificate_margin
theorem rectangle_w1050_s8 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4121/1024 : ℝ) ≤ p) (hpb : p ≤ (8243/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (73840941/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2799/20000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11227/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (11229/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (13993/100000 : ℝ)*pair X i i := by
  exact frame_interval_of_base (base_rectangle_w1050_s8 p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
theorem rectangle_block_w1050_b2 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4121/1024 : ℝ) ≤ p) (hpb : p ≤ (8243/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (73840941/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (3513/25000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (2793/25000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (11229/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (13993/100000 : ℝ)*pair X i i := by
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have h0 := rectangle_w1050_s6 p A d hA hpa hpb X hX hsign hratio hlower
  have h1 := rectangle_w1050_s7 p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h0 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h0 i h hih).1; nlinarith only [hh,hmain i])
  have h2 := rectangle_w1050_s8 p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h1 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h1 i h hih).1; nlinarith only [hh,hmain i])
  exact h2
end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem solution (p A d : ℝ) (hA : A ≤ 3) (hpa : (4121/1024 : ℝ) ≤ p) (hpb : p ≤ (8243/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (73840941/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (3513/25000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (2793/25000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (11229/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (13993/100000 : ℝ)*pair X i i := by
  exact HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1050_b2 p A d hA hpa hpb X hX hsign hratio hlower

#print axioms solution
