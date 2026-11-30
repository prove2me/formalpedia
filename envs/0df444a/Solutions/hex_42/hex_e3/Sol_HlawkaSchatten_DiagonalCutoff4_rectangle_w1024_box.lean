-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.rectangle_w1024_box
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T13:15:13.22702+00:00
-- url     : https://prove2.me/submissions/7e119e6e-b5cb-4661-89f1-1e8ffeeb4461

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
theorem support_rectangle_w1024_box_0 (p : ℝ) (hpa : (1027/256 : ℝ) ≤ p) (hpb : p ≤ (8217/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (-2093681847/10000000000 : ℝ)*x 0 + (1344482563/2500000000 : ℝ)*x 1 + (1344482517/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2093681847/10000000000 : ℝ)^8217 ≤ (12458476134003/100000000000000 : ℝ)^6169 := by
    have hnat : (2093681847 : ℕ)^8217*100000000000000^6169 ≤ 12458476134003^6169*10000000000^8217 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2093681847 10000000000 12458476134003 100000000000000 8217 6169 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1344482563/2500000000 : ℝ)^8217 ≤ (43770762925223/100000000000000 : ℝ)^6169 := by
    have hnat : (1344482563 : ℕ)^8217*100000000000000^6169 ≤ 43770762925223^6169*2500000000^8217 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1344482563 2500000000 43770762925223 100000000000000 8217 6169 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1344482517/2500000000 : ℝ)^8217 ≤ (5471345116311/12500000000000 : ℝ)^6169 := by
    have hnat : (1344482517 : ℕ)^8217*12500000000000^6169 ≤ 5471345116311^6169*2500000000^8217 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1344482517 2500000000 5471345116311 12500000000000 8217 6169 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8217/2048 : ℝ)) 8217 6169 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-2093681847/10000000000 : ℝ), (1344482563/2500000000 : ℝ), (1344482517/2500000000 : ℝ)] ![(12458476134003/100000000000000 : ℝ), (43770762925223/100000000000000 : ℝ), (5471345116311/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-2093681847/10000000000 : ℝ)|^8217 ≤ (12458476134003/100000000000000 : ℝ)^6169
        have hw : |(-2093681847/10000000000 : ℝ)|=(2093681847/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1344482563/2500000000 : ℝ)|^8217 ≤ (43770762925223/100000000000000 : ℝ)^6169
        have hw : |(1344482563/2500000000 : ℝ)|=(1344482563/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1344482517/2500000000 : ℝ)|^8217 ≤ (5471345116311/12500000000000 : ℝ)^6169
        have hw : |(1344482517/2500000000 : ℝ)|=(1344482517/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1024_box_1 (p : ℝ) (hpa : (1027/256 : ℝ) ≤ p) (hpb : p ≤ (8217/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (1058940963/2000000000 : ℝ)*x 0 + (-2206229327/10000000000 : ℝ)*x 1 + (5377930271/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1058940963/2000000000 : ℝ)^8217 ≤ (669856961869/1562500000000 : ℝ)^6169 := by
    have hnat : (1058940963 : ℕ)^8217*1562500000000^6169 ≤ 669856961869^6169*2000000000^8217 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1058940963 2000000000 669856961869 1562500000000 8217 6169 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2206229327/10000000000 : ℝ)^8217 ≤ (417449728077/3125000000000 : ℝ)^6169 := by
    have hnat : (2206229327 : ℕ)^8217*3125000000000^6169 ≤ 417449728077^6169*10000000000^8217 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2206229327 10000000000 417449728077 3125000000000 8217 6169 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5377930271/10000000000 : ℝ)^8217 ≤ (21885381565601/50000000000000 : ℝ)^6169 := by
    have hnat : (5377930271 : ℕ)^8217*50000000000000^6169 ≤ 21885381565601^6169*10000000000^8217 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5377930271 10000000000 21885381565601 50000000000000 8217 6169 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8217/2048 : ℝ)) 8217 6169 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1058940963/2000000000 : ℝ), (-2206229327/10000000000 : ℝ), (5377930271/10000000000 : ℝ)] ![(669856961869/1562500000000 : ℝ), (417449728077/3125000000000 : ℝ), (21885381565601/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1058940963/2000000000 : ℝ)|^8217 ≤ (669856961869/1562500000000 : ℝ)^6169
        have hw : |(1058940963/2000000000 : ℝ)|=(1058940963/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2206229327/10000000000 : ℝ)|^8217 ≤ (417449728077/3125000000000 : ℝ)^6169
        have hw : |(-2206229327/10000000000 : ℝ)|=(2206229327/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5377930271/10000000000 : ℝ)|^8217 ≤ (21885381565601/50000000000000 : ℝ)^6169
        have hw : |(5377930271/10000000000 : ℝ)|=(5377930271/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1024_box_2 (p : ℝ) (hpa : (1027/256 : ℝ) ≤ p) (hpb : p ≤ (8217/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (1058940971/2000000000 : ℝ)*x 0 + (268896511/500000000 : ℝ)*x 1 + (-1103114671/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1058940971/2000000000 : ℝ)^8217 ≤ (8574169198203/20000000000000 : ℝ)^6169 := by
    have hnat : (1058940971 : ℕ)^8217*20000000000000^6169 ≤ 8574169198203^6169*2000000000^8217 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1058940971 2000000000 8574169198203 20000000000000 8217 6169 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (268896511/500000000 : ℝ)^8217 ≤ (43770762578313/100000000000000 : ℝ)^6169 := by
    have hnat : (268896511 : ℕ)^8217*100000000000000^6169 ≤ 43770762578313^6169*500000000^8217 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      268896511 500000000 43770762578313 100000000000000 8217 6169 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1103114671/5000000000 : ℝ)^8217 ≤ (6679195709719/50000000000000 : ℝ)^6169 := by
    have hnat : (1103114671 : ℕ)^8217*50000000000000^6169 ≤ 6679195709719^6169*5000000000^8217 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1103114671 5000000000 6679195709719 50000000000000 8217 6169 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8217/2048 : ℝ)) 8217 6169 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1058940971/2000000000 : ℝ), (268896511/500000000 : ℝ), (-1103114671/5000000000 : ℝ)] ![(8574169198203/20000000000000 : ℝ), (43770762578313/100000000000000 : ℝ), (6679195709719/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1058940971/2000000000 : ℝ)|^8217 ≤ (8574169198203/20000000000000 : ℝ)^6169
        have hw : |(1058940971/2000000000 : ℝ)|=(1058940971/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(268896511/500000000 : ℝ)|^8217 ≤ (43770762578313/100000000000000 : ℝ)^6169
        have hw : |(268896511/500000000 : ℝ)|=(268896511/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1103114671/5000000000 : ℝ)|^8217 ≤ (6679195709719/50000000000000 : ℝ)^6169
        have hw : |(-1103114671/5000000000 : ℝ)|=(1103114671/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1024_box_3 (p : ℝ) (hpa : (1027/256 : ℝ) ≤ p) (hpb : p ≤ (8217/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (4490450349/10000000000 : ℝ)*x 0 + (1082330383/2500000000 : ℝ)*x 1 + (4329321681/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4490450349/10000000000 : ℝ)^8217 ≤ (34423595705969/100000000000000 : ℝ)^6169 := by
    have hnat : (4490450349 : ℕ)^8217*100000000000000^6169 ≤ 34423595705969^6169*10000000000^8217 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4490450349 10000000000 34423595705969 100000000000000 8217 6169 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1082330383/2500000000 : ℝ)^8217 ≤ (16394100693633/50000000000000 : ℝ)^6169 := by
    have hnat : (1082330383 : ℕ)^8217*50000000000000^6169 ≤ 16394100693633^6169*2500000000^8217 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1082330383 2500000000 16394100693633 50000000000000 8217 6169 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4329321681/10000000000 : ℝ)^8217 ≤ (8197050722587/25000000000000 : ℝ)^6169 := by
    have hnat : (4329321681 : ℕ)^8217*25000000000000^6169 ≤ 8197050722587^6169*10000000000^8217 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4329321681 10000000000 8197050722587 25000000000000 8217 6169 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8217/2048 : ℝ)) 8217 6169 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4490450349/10000000000 : ℝ), (1082330383/2500000000 : ℝ), (4329321681/10000000000 : ℝ)] ![(34423595705969/100000000000000 : ℝ), (16394100693633/50000000000000 : ℝ), (8197050722587/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4490450349/10000000000 : ℝ)|^8217 ≤ (34423595705969/100000000000000 : ℝ)^6169
        have hw : |(4490450349/10000000000 : ℝ)|=(4490450349/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1082330383/2500000000 : ℝ)|^8217 ≤ (16394100693633/50000000000000 : ℝ)^6169
        have hw : |(1082330383/2500000000 : ℝ)|=(1082330383/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4329321681/10000000000 : ℝ)|^8217 ≤ (8197050722587/25000000000000 : ℝ)^6169
        have hw : |(4329321681/10000000000 : ℝ)|=(4329321681/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1024_box_4 (p : ℝ) (hpa : (1027/256 : ℝ) ≤ p) (hpb : p ≤ (8217/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (-235694431/1000000000 : ℝ)*x 0 + (2639718369/5000000000 : ℝ)*x 1 + (5279436941/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (235694431/1000000000 : ℝ)^8217 ≤ (14587480346463/100000000000000 : ℝ)^6169 := by
    have hnat : (235694431 : ℕ)^8217*100000000000000^6169 ≤ 14587480346463^6169*1000000000^8217 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      235694431 1000000000 14587480346463 100000000000000 8217 6169 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2639718369/5000000000 : ℝ)^8217 ≤ (42706258725443/100000000000000 : ℝ)^6169 := by
    have hnat : (2639718369 : ℕ)^8217*100000000000000^6169 ≤ 42706258725443^6169*5000000000^8217 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2639718369 5000000000 42706258725443 100000000000000 8217 6169 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5279436941/10000000000 : ℝ)^8217 ≤ (42706260912693/100000000000000 : ℝ)^6169 := by
    have hnat : (5279436941 : ℕ)^8217*100000000000000^6169 ≤ 42706260912693^6169*10000000000^8217 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5279436941 10000000000 42706260912693 100000000000000 8217 6169 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8217/2048 : ℝ)) 8217 6169 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-235694431/1000000000 : ℝ), (2639718369/5000000000 : ℝ), (5279436941/10000000000 : ℝ)] ![(14587480346463/100000000000000 : ℝ), (42706258725443/100000000000000 : ℝ), (42706260912693/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-235694431/1000000000 : ℝ)|^8217 ≤ (14587480346463/100000000000000 : ℝ)^6169
        have hw : |(-235694431/1000000000 : ℝ)|=(235694431/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2639718369/5000000000 : ℝ)|^8217 ≤ (42706258725443/100000000000000 : ℝ)^6169
        have hw : |(2639718369/5000000000 : ℝ)|=(2639718369/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5279436941/10000000000 : ℝ)|^8217 ≤ (42706260912693/100000000000000 : ℝ)^6169
        have hw : |(5279436941/10000000000 : ℝ)|=(5279436941/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1024_box_5 (p : ℝ) (hpa : (1027/256 : ℝ) ≤ p) (hpb : p ≤ (8217/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (2682239077/5000000000 : ℝ)*x 0 + (-1122300913/5000000000 : ℝ)*x 1 + (2639718251/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2682239077/5000000000 : ℝ)^8217 ≤ (21812494972609/50000000000000 : ℝ)^6169 := by
    have hnat : (2682239077 : ℕ)^8217*50000000000000^6169 ≤ 21812494972609^6169*5000000000^8217 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2682239077 5000000000 21812494972609 50000000000000 8217 6169 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1122300913/5000000000 : ℝ)^8217 ≤ (13668753858007/100000000000000 : ℝ)^6169 := by
    have hnat : (1122300913 : ℕ)^8217*100000000000000^6169 ≤ 13668753858007^6169*5000000000^8217 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1122300913 5000000000 13668753858007 100000000000000 8217 6169 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2639718251/5000000000 : ℝ)^8217 ≤ (4270625618263/10000000000000 : ℝ)^6169 := by
    have hnat : (2639718251 : ℕ)^8217*10000000000000^6169 ≤ 4270625618263^6169*5000000000^8217 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2639718251 5000000000 4270625618263 10000000000000 8217 6169 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8217/2048 : ℝ)) 8217 6169 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2682239077/5000000000 : ℝ), (-1122300913/5000000000 : ℝ), (2639718251/5000000000 : ℝ)] ![(21812494972609/50000000000000 : ℝ), (13668753858007/100000000000000 : ℝ), (4270625618263/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2682239077/5000000000 : ℝ)|^8217 ≤ (21812494972609/50000000000000 : ℝ)^6169
        have hw : |(2682239077/5000000000 : ℝ)|=(2682239077/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1122300913/5000000000 : ℝ)|^8217 ≤ (13668753858007/100000000000000 : ℝ)^6169
        have hw : |(-1122300913/5000000000 : ℝ)|=(1122300913/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2639718251/5000000000 : ℝ)|^8217 ≤ (4270625618263/10000000000000 : ℝ)^6169
        have hw : |(2639718251/5000000000 : ℝ)|=(2639718251/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1024_box_6 (p : ℝ) (hpa : (1027/256 : ℝ) ≤ p) (hpb : p ≤ (8217/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (2682238701/5000000000 : ℝ)*x 0 + (5279437191/10000000000 : ℝ)*x 1 + (-561150479/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2682238701/5000000000 : ℝ)^8217 ≤ (43624981799597/100000000000000 : ℝ)^6169 := by
    have hnat : (2682238701 : ℕ)^8217*100000000000000^6169 ≤ 43624981799597^6169*5000000000^8217 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2682238701 5000000000 43624981799597 100000000000000 8217 6169 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5279437191/10000000000 : ℝ)^8217 ≤ (42706263606351/100000000000000 : ℝ)^6169 := by
    have hnat : (5279437191 : ℕ)^8217*100000000000000^6169 ≤ 42706263606351^6169*10000000000^8217 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5279437191 10000000000 42706263606351 100000000000000 8217 6169 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (561150479/2500000000 : ℝ)^8217 ≤ (683437729401/5000000000000 : ℝ)^6169 := by
    have hnat : (561150479 : ℕ)^8217*5000000000000^6169 ≤ 683437729401^6169*2500000000^8217 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      561150479 2500000000 683437729401 5000000000000 8217 6169 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8217/2048 : ℝ)) 8217 6169 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2682238701/5000000000 : ℝ), (5279437191/10000000000 : ℝ), (-561150479/2500000000 : ℝ)] ![(43624981799597/100000000000000 : ℝ), (42706263606351/100000000000000 : ℝ), (683437729401/5000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2682238701/5000000000 : ℝ)|^8217 ≤ (43624981799597/100000000000000 : ℝ)^6169
        have hw : |(2682238701/5000000000 : ℝ)|=(2682238701/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5279437191/10000000000 : ℝ)|^8217 ≤ (42706263606351/100000000000000 : ℝ)^6169
        have hw : |(5279437191/10000000000 : ℝ)|=(5279437191/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-561150479/2500000000 : ℝ)|^8217 ≤ (683437729401/5000000000000 : ℝ)^6169
        have hw : |(-561150479/2500000000 : ℝ)|=(561150479/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1024_box_7 (p : ℝ) (hpa : (1027/256 : ℝ) ≤ p) (hpb : p ≤ (8217/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (33377939/78125000 : ℝ)*x 0 + (4438336743/10000000000 : ℝ)*x 1 + (177533479/400000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (33377939/78125000 : ℝ)^8217 ≤ (32215006369353/100000000000000 : ℝ)^6169 := by
    have hnat : (33377939 : ℕ)^8217*100000000000000^6169 ≤ 32215006369353^6169*78125000^8217 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      33377939 78125000 32215006369353 100000000000000 8217 6169 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4438336743/10000000000 : ℝ)^8217 ≤ (8473123906367/25000000000000 : ℝ)^6169 := by
    have hnat : (4438336743 : ℕ)^8217*25000000000000^6169 ≤ 8473123906367^6169*10000000000^8217 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4438336743 10000000000 8473123906367 25000000000000 8217 6169 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (177533479/400000000 : ℝ)^8217 ≤ (33892497985239/100000000000000 : ℝ)^6169 := by
    have hnat : (177533479 : ℕ)^8217*100000000000000^6169 ≤ 33892497985239^6169*400000000^8217 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      177533479 400000000 33892497985239 100000000000000 8217 6169 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8217/2048 : ℝ)) 8217 6169 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(33377939/78125000 : ℝ), (4438336743/10000000000 : ℝ), (177533479/400000000 : ℝ)] ![(32215006369353/100000000000000 : ℝ), (8473123906367/25000000000000 : ℝ), (33892497985239/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(33377939/78125000 : ℝ)|^8217 ≤ (32215006369353/100000000000000 : ℝ)^6169
        have hw : |(33377939/78125000 : ℝ)|=(33377939/78125000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4438336743/10000000000 : ℝ)|^8217 ≤ (8473123906367/25000000000000 : ℝ)^6169
        have hw : |(4438336743/10000000000 : ℝ)|=(4438336743/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(177533479/400000000 : ℝ)|^8217 ≤ (33892497985239/100000000000000 : ℝ)^6169
        have hw : |(177533479/400000000 : ℝ)|=(177533479/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1024_box_8 (p : ℝ) (hpa : (1027/256 : ℝ) ≤ p) (hpb : p ≤ (8217/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (-2302040527/10000000000 : ℝ)*x 0 + (5212687309/10000000000 : ℝ)*x 1 + (5387524679/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2302040527/10000000000 : ℝ)^8217 ≤ (7068310858697/50000000000000 : ℝ)^6169 := by
    have hnat : (2302040527 : ℕ)^8217*50000000000000^6169 ≤ 7068310858697^6169*10000000000^8217 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2302040527 10000000000 7068310858697 50000000000000 8217 6169 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5212687309/10000000000 : ℝ)^8217 ≤ (41988571819727/100000000000000 : ℝ)^6169 := by
    have hnat : (5212687309 : ℕ)^8217*100000000000000^6169 ≤ 41988571819727^6169*10000000000^8217 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5212687309 10000000000 41988571819727 100000000000000 8217 6169 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5387524679/10000000000 : ℝ)^8217 ≤ (10968701612101/25000000000000 : ℝ)^6169 := by
    have hnat : (5387524679 : ℕ)^8217*25000000000000^6169 ≤ 10968701612101^6169*10000000000^8217 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5387524679 10000000000 10968701612101 25000000000000 8217 6169 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8217/2048 : ℝ)) 8217 6169 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-2302040527/10000000000 : ℝ), (5212687309/10000000000 : ℝ), (5387524679/10000000000 : ℝ)] ![(7068310858697/50000000000000 : ℝ), (41988571819727/100000000000000 : ℝ), (10968701612101/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-2302040527/10000000000 : ℝ)|^8217 ≤ (7068310858697/50000000000000 : ℝ)^6169
        have hw : |(-2302040527/10000000000 : ℝ)|=(2302040527/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5212687309/10000000000 : ℝ)|^8217 ≤ (41988571819727/100000000000000 : ℝ)^6169
        have hw : |(5212687309/10000000000 : ℝ)|=(5212687309/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5387524679/10000000000 : ℝ)|^8217 ≤ (10968701612101/25000000000000 : ℝ)^6169
        have hw : |(5387524679/10000000000 : ℝ)|=(5387524679/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1024_box_9 (p : ℝ) (hpa : (1027/256 : ℝ) ≤ p) (hpb : p ≤ (8217/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (5287903909/10000000000 : ℝ)*x 0 + (-1101210167/5000000000 : ℝ)*x 1 + (5387524599/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5287903909/10000000000 : ℝ)^8217 ≤ (21398756828531/50000000000000 : ℝ)^6169 := by
    have hnat : (5287903909 : ℕ)^8217*50000000000000^6169 ≤ 21398756828531^6169*10000000000^8217 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5287903909 10000000000 21398756828531 50000000000000 8217 6169 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1101210167/5000000000 : ℝ)^8217 ≤ (13327680742883/100000000000000 : ℝ)^6169 := by
    have hnat : (1101210167 : ℕ)^8217*100000000000000^6169 ≤ 13327680742883^6169*5000000000^8217 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1101210167 5000000000 13327680742883 100000000000000 8217 6169 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5387524599/10000000000 : ℝ)^8217 ≤ (8774961116123/20000000000000 : ℝ)^6169 := by
    have hnat : (5387524599 : ℕ)^8217*20000000000000^6169 ≤ 8774961116123^6169*10000000000^8217 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5387524599 10000000000 8774961116123 20000000000000 8217 6169 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8217/2048 : ℝ)) 8217 6169 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5287903909/10000000000 : ℝ), (-1101210167/5000000000 : ℝ), (5387524599/10000000000 : ℝ)] ![(21398756828531/50000000000000 : ℝ), (13327680742883/100000000000000 : ℝ), (8774961116123/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5287903909/10000000000 : ℝ)|^8217 ≤ (21398756828531/50000000000000 : ℝ)^6169
        have hw : |(5287903909/10000000000 : ℝ)|=(5287903909/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1101210167/5000000000 : ℝ)|^8217 ≤ (13327680742883/100000000000000 : ℝ)^6169
        have hw : |(-1101210167/5000000000 : ℝ)|=(1101210167/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5387524599/10000000000 : ℝ)|^8217 ≤ (8774961116123/20000000000000 : ℝ)^6169
        have hw : |(5387524599/10000000000 : ℝ)|=(5387524599/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1024_box_10 (p : ℝ) (hpa : (1027/256 : ℝ) ≤ p) (hpb : p ≤ (8217/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (5287904213/10000000000 : ℝ)*x 0 + (1346881189/2500000000 : ℝ)*x 1 + (-2202419717/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5287904213/10000000000 : ℝ)^8217 ≤ (21398758467147/50000000000000 : ℝ)^6169 := by
    have hnat : (5287904213 : ℕ)^8217*50000000000000^6169 ≤ 21398758467147^6169*10000000000^8217 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5287904213 10000000000 21398758467147 50000000000000 8217 6169 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1346881189/2500000000 : ℝ)^8217 ≤ (10968701820913/25000000000000 : ℝ)^6169 := by
    have hnat : (1346881189 : ℕ)^8217*25000000000000^6169 ≤ 10968701820913^6169*2500000000^8217 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1346881189 2500000000 10968701820913 25000000000000 8217 6169 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2202419717/10000000000 : ℝ)^8217 ≤ (13327675769659/100000000000000 : ℝ)^6169 := by
    have hnat : (2202419717 : ℕ)^8217*100000000000000^6169 ≤ 13327675769659^6169*10000000000^8217 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2202419717 10000000000 13327675769659 100000000000000 8217 6169 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8217/2048 : ℝ)) 8217 6169 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5287904213/10000000000 : ℝ), (1346881189/2500000000 : ℝ), (-2202419717/10000000000 : ℝ)] ![(21398758467147/50000000000000 : ℝ), (10968701820913/25000000000000 : ℝ), (13327675769659/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5287904213/10000000000 : ℝ)|^8217 ≤ (21398758467147/50000000000000 : ℝ)^6169
        have hw : |(5287904213/10000000000 : ℝ)|=(5287904213/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1346881189/2500000000 : ℝ)|^8217 ≤ (10968701820913/25000000000000 : ℝ)^6169
        have hw : |(1346881189/2500000000 : ℝ)|=(1346881189/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2202419717/10000000000 : ℝ)|^8217 ≤ (13327675769659/100000000000000 : ℝ)^6169
        have hw : |(-2202419717/10000000000 : ℝ)|=(2202419717/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1024_box_11 (p : ℝ) (hpa : (1027/256 : ℝ) ≤ p) (hpb : p ≤ (8217/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (4511420249/10000000000 : ℝ)*x 0 + (4318696321/10000000000 : ℝ)*x 1 + (4318695951/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4511420249/10000000000 : ℝ)^8217 ≤ (216486771703/625000000000 : ℝ)^6169 := by
    have hnat : (4511420249 : ℕ)^8217*625000000000^6169 ≤ 216486771703^6169*10000000000^8217 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4511420249 10000000000 216486771703 625000000000 8217 6169 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4318696321/10000000000 : ℝ)^8217 ≤ (32681060120869/100000000000000 : ℝ)^6169 := by
    have hnat : (4318696321 : ℕ)^8217*100000000000000^6169 ≤ 32681060120869^6169*10000000000^8217 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4318696321 10000000000 32681060120869 100000000000000 8217 6169 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4318695951/10000000000 : ℝ)^8217 ≤ (8170264097857/25000000000000 : ℝ)^6169 := by
    have hnat : (4318695951 : ℕ)^8217*25000000000000^6169 ≤ 8170264097857^6169*10000000000^8217 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4318695951 10000000000 8170264097857 25000000000000 8217 6169 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8217/2048 : ℝ)) 8217 6169 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4511420249/10000000000 : ℝ), (4318696321/10000000000 : ℝ), (4318695951/10000000000 : ℝ)] ![(216486771703/625000000000 : ℝ), (32681060120869/100000000000000 : ℝ), (8170264097857/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4511420249/10000000000 : ℝ)|^8217 ≤ (216486771703/625000000000 : ℝ)^6169
        have hw : |(4511420249/10000000000 : ℝ)|=(4511420249/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4318696321/10000000000 : ℝ)|^8217 ≤ (32681060120869/100000000000000 : ℝ)^6169
        have hw : |(4318696321/10000000000 : ℝ)|=(4318696321/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4318695951/10000000000 : ℝ)|^8217 ≤ (8170264097857/25000000000000 : ℝ)^6169
        have hw : |(4318695951/10000000000 : ℝ)|=(4318695951/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1024_box_12 (p : ℝ) (hpa : (1027/256 : ℝ) ≤ p) (hpb : p ≤ (8217/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (-268622879/1250000000 : ℝ)*x 0 + (5443310919/10000000000 : ℝ)*x 1 + (1317864661/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (268622879/1250000000 : ℝ)^8217 ≤ (12898702566471/100000000000000 : ℝ)^6169 := by
    have hnat : (268622879 : ℕ)^8217*100000000000000^6169 ≤ 12898702566471^6169*1250000000^8217 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      268622879 1250000000 12898702566471 100000000000000 8217 6169 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5443310919/10000000000 : ℝ)^8217 ≤ (4448097815061/10000000000000 : ℝ)^6169 := by
    have hnat : (5443310919 : ℕ)^8217*10000000000000^6169 ≤ 4448097815061^6169*10000000000^8217 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5443310919 10000000000 4448097815061 10000000000000 8217 6169 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1317864661/2500000000 : ℝ)^8217 ≤ (42620319266819/100000000000000 : ℝ)^6169 := by
    have hnat : (1317864661 : ℕ)^8217*100000000000000^6169 ≤ 42620319266819^6169*2500000000^8217 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1317864661 2500000000 42620319266819 100000000000000 8217 6169 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8217/2048 : ℝ)) 8217 6169 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-268622879/1250000000 : ℝ), (5443310919/10000000000 : ℝ), (1317864661/2500000000 : ℝ)] ![(12898702566471/100000000000000 : ℝ), (4448097815061/10000000000000 : ℝ), (42620319266819/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-268622879/1250000000 : ℝ)|^8217 ≤ (12898702566471/100000000000000 : ℝ)^6169
        have hw : |(-268622879/1250000000 : ℝ)|=(268622879/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5443310919/10000000000 : ℝ)|^8217 ≤ (4448097815061/10000000000000 : ℝ)^6169
        have hw : |(5443310919/10000000000 : ℝ)|=(5443310919/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1317864661/2500000000 : ℝ)|^8217 ≤ (42620319266819/100000000000000 : ℝ)^6169
        have hw : |(1317864661/2500000000 : ℝ)|=(1317864661/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1024_box_13 (p : ℝ) (hpa : (1027/256 : ℝ) ≤ p) (hpb : p ≤ (8217/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (1074025483/2000000000 : ℝ)*x 0 + (-2247650143/10000000000 : ℝ)*x 1 + (42171671/80000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1074025483/2000000000 : ℝ)^8217 ≤ (21843096556921/50000000000000 : ℝ)^6169 := by
    have hnat : (1074025483 : ℕ)^8217*50000000000000^6169 ≤ 21843096556921^6169*2000000000^8217 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1074025483 2000000000 21843096556921 50000000000000 8217 6169 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2247650143/10000000000 : ℝ)^8217 ≤ (13693485110819/100000000000000 : ℝ)^6169 := by
    have hnat : (2247650143 : ℕ)^8217*100000000000000^6169 ≤ 13693485110819^6169*10000000000^8217 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2247650143 10000000000 13693485110819 100000000000000 8217 6169 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (42171671/80000000 : ℝ)^8217 ≤ (4262032175451/10000000000000 : ℝ)^6169 := by
    have hnat : (42171671 : ℕ)^8217*10000000000000^6169 ≤ 4262032175451^6169*80000000^8217 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      42171671 80000000 4262032175451 10000000000000 8217 6169 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8217/2048 : ℝ)) 8217 6169 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1074025483/2000000000 : ℝ), (-2247650143/10000000000 : ℝ), (42171671/80000000 : ℝ)] ![(21843096556921/50000000000000 : ℝ), (13693485110819/100000000000000 : ℝ), (4262032175451/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1074025483/2000000000 : ℝ)|^8217 ≤ (21843096556921/50000000000000 : ℝ)^6169
        have hw : |(1074025483/2000000000 : ℝ)|=(1074025483/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2247650143/10000000000 : ℝ)|^8217 ≤ (13693485110819/100000000000000 : ℝ)^6169
        have hw : |(-2247650143/10000000000 : ℝ)|=(2247650143/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(42171671/80000000 : ℝ)|^8217 ≤ (4262032175451/10000000000000 : ℝ)^6169
        have hw : |(42171671/80000000 : ℝ)|=(42171671/80000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1024_box_14 (p : ℝ) (hpa : (1027/256 : ℝ) ≤ p) (hpb : p ≤ (8217/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (671265853/1250000000 : ℝ)*x 0 + (5271459127/10000000000 : ℝ)*x 1 + (-1123825299/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (671265853/1250000000 : ℝ)^8217 ≤ (43686186709927/100000000000000 : ℝ)^6169 := by
    have hnat : (671265853 : ℕ)^8217*100000000000000^6169 ≤ 43686186709927^6169*1250000000^8217 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      671265853 1250000000 43686186709927 100000000000000 8217 6169 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5271459127/10000000000 : ℝ)^8217 ≤ (21310162234177/50000000000000 : ℝ)^6169 := by
    have hnat : (5271459127 : ℕ)^8217*50000000000000^6169 ≤ 21310162234177^6169*10000000000^8217 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5271459127 10000000000 21310162234177 50000000000000 8217 6169 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1123825299/5000000000 : ℝ)^8217 ≤ (427921525097/3125000000000 : ℝ)^6169 := by
    have hnat : (1123825299 : ℕ)^8217*3125000000000^6169 ≤ 427921525097^6169*5000000000^8217 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1123825299 5000000000 427921525097 3125000000000 8217 6169 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8217/2048 : ℝ)) 8217 6169 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(671265853/1250000000 : ℝ), (5271459127/10000000000 : ℝ), (-1123825299/5000000000 : ℝ)] ![(43686186709927/100000000000000 : ℝ), (21310162234177/50000000000000 : ℝ), (427921525097/3125000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(671265853/1250000000 : ℝ)|^8217 ≤ (43686186709927/100000000000000 : ℝ)^6169
        have hw : |(671265853/1250000000 : ℝ)|=(671265853/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5271459127/10000000000 : ℝ)|^8217 ≤ (21310162234177/50000000000000 : ℝ)^6169
        have hw : |(5271459127/10000000000 : ℝ)|=(5271459127/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1123825299/5000000000 : ℝ)|^8217 ≤ (427921525097/3125000000000 : ℝ)^6169
        have hw : |(-1123825299/5000000000 : ℝ)|=(1123825299/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1024_box_15 (p : ℝ) (hpa : (1027/256 : ℝ) ≤ p) (hpb : p ≤ (8217/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (2127242037/5000000000 : ℝ)*x 0 + (4447160821/10000000000 : ℝ)*x 1 + (4447161961/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2127242037/5000000000 : ℝ)^8217 ≤ (32035431020223/100000000000000 : ℝ)^6169 := by
    have hnat : (2127242037 : ℕ)^8217*100000000000000^6169 ≤ 32035431020223^6169*5000000000^8217 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2127242037 5000000000 32035431020223 100000000000000 8217 6169 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4447160821/10000000000 : ℝ)^8217 ≤ (1359291147319/4000000000000 : ℝ)^6169 := by
    have hnat : (4447160821 : ℕ)^8217*4000000000000^6169 ≤ 1359291147319^6169*10000000000^8217 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4447160821 10000000000 1359291147319 4000000000000 8217 6169 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4447161961/10000000000 : ℝ)^8217 ≤ (1061946571439/3125000000000 : ℝ)^6169 := by
    have hnat : (4447161961 : ℕ)^8217*3125000000000^6169 ≤ 1061946571439^6169*10000000000^8217 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4447161961 10000000000 1061946571439 3125000000000 8217 6169 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8217/2048 : ℝ)) 8217 6169 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2127242037/5000000000 : ℝ), (4447160821/10000000000 : ℝ), (4447161961/10000000000 : ℝ)] ![(32035431020223/100000000000000 : ℝ), (1359291147319/4000000000000 : ℝ), (1061946571439/3125000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2127242037/5000000000 : ℝ)|^8217 ≤ (32035431020223/100000000000000 : ℝ)^6169
        have hw : |(2127242037/5000000000 : ℝ)|=(2127242037/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4447160821/10000000000 : ℝ)|^8217 ≤ (1359291147319/4000000000000 : ℝ)^6169
        have hw : |(4447160821/10000000000 : ℝ)|=(4447160821/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4447161961/10000000000 : ℝ)|^8217 ≤ (1061946571439/3125000000000 : ℝ)^6169
        have hw : |(4447161961/10000000000 : ℝ)|=(4447161961/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1024_box (p A d : ℝ) (hA : A ≤ 3) (hpa : (1027/256 : ℝ) ≤ p) (hpb : p ≤ (8217/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (147176677/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (1747/12500 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11193/100000 : ℝ)*pair X i i ≤ pair X i h) :
    -(62223/100000 : ℝ) ≤ X 0 0 ∧ X 0 0 ≤ -(5921/10000 : ℝ) ∧ (79439/100000 : ℝ) ≤ X 0 1 ∧ X 0 1 ≤ (10357/12500 : ℝ) := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (1747/12500 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (11193/100000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (1747/12500 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (11193/100000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (1747/12500 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (11193/100000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (1747/12500 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (11193/100000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (1747/12500 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (11193/100000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (1747/12500 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (11193/100000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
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
  have hpowlo : (11193/100000 : ℝ) ^ (1027/256 : ℝ) ≤ (7649109203338953/50000000000000000000 : ℝ) := by
    have hpowers : (11193/100000 : ℝ)^1027 ≤ (7649109203338953/50000000000000000000 : ℝ)^256 := by
      have hnat : (11193 : ℕ)^1027*50000000000000000000^256 ≤ 7649109203338953^256*100000^1027 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        11193 100000 7649109203338953 50000000000000000000 1027 256 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (11193/100000 : ℝ)) (X := (7649109203338953/50000000000000000000 : ℝ)) (by norm_num) (by norm_num) 1027 256 (by norm_num) hpowers
    exact h
  have hpowhi : (1747/12500 : ℝ) ^ (1027/256 : ℝ) ≤ (72819310542033/195312500000000000 : ℝ) := by
    have hpowers : (1747/12500 : ℝ)^1027 ≤ (72819310542033/195312500000000000 : ℝ)^256 := by
      have hnat : (1747 : ℕ)^1027*195312500000000000^256 ≤ 72819310542033^256*12500^1027 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1747 12500 72819310542033 195312500000000000 1027 256 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (1747/12500 : ℝ)) (X := (72819310542033/195312500000000000 : ℝ)) (by norm_num) (by norm_num) 1027 256 (by norm_num) hpowers
    exact h
  have hcorner00 : (25007649109203338953/25000000000000000000 : ℝ) ≤ (156261915452187/156250000000000 : ℝ) ^ (1027/256 : ℝ) := by
    have hpowers : (25007649109203338953/25000000000000000000 : ℝ)^256 ≤ (156261915452187/156250000000000 : ℝ)^1027 := by
      have hnat : (25007649109203338953 : ℕ)^256*156250000000000^1027 ≤ 156261915452187^1027*25000000000000000000^256 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        25007649109203338953 25000000000000000000 156261915452187 156250000000000 256 1027 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (156261915452187/156250000000000 : ℝ)) (X := (25007649109203338953/25000000000000000000 : ℝ)) (by norm_num) 1027 256 (by norm_num) hpowers
    exact h
  have hcorner10 : (50026290852702099401/50000000000000000000 : ℝ) ≤ (10001310444067349/10000000000000000 : ℝ) ^ (1027/256 : ℝ) := by
    have hpowers : (50026290852702099401/50000000000000000000 : ℝ)^256 ≤ (10001310444067349/10000000000000000 : ℝ)^1027 := by
      have hnat : (50026290852702099401 : ℕ)^256*10000000000000000^1027 ≤ 10001310444067349^1027*50000000000000000000^256 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50026290852702099401 50000000000000000000 10001310444067349 10000000000000000 256 1027 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10001310444067349/10000000000000000 : ℝ)) (X := (50026290852702099401/50000000000000000000 : ℝ)) (by norm_num) 1027 256 (by norm_num) hpowers
    exact h
  have hcorner11 : (97729069310542033/97656250000000000 : ℝ) ≤ (1000185829919473/1000000000000000 : ℝ) ^ (1027/256 : ℝ) := by
    have hpowers : (97729069310542033/97656250000000000 : ℝ)^256 ≤ (1000185829919473/1000000000000000 : ℝ)^1027 := by
      have hnat : (97729069310542033 : ℕ)^256*1000000000000000^1027 ≤ 1000185829919473^1027*97656250000000000^256 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        97729069310542033 97656250000000000 1000185829919473 1000000000000000 256 1027 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (1000185829919473/1000000000000000 : ℝ)) (X := (97729069310542033/97656250000000000 : ℝ)) (by norm_num) 1027 256 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(7649109203338953/50000000000000000000 : ℝ) ≤ ((604779521742138693/605000000000000000 : ℝ)+2*(23819788147/12100000000000 : ℝ)*(11193/100000 : ℝ))^(1027/256 : ℝ) := by
    rw [show (604779521742138693/605000000000000000 : ℝ)+2*(23819788147/12100000000000 : ℝ)*(11193/100000 : ℝ)=(156261915452187/156250000000000 : ℝ) by norm_num, show 1+2*(7649109203338953/50000000000000000000 : ℝ)=(25007649109203338953/25000000000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(72819310542033/195312500000000000 : ℝ)+(7649109203338953/50000000000000000000 : ℝ) ≤ ((604779521742138693/605000000000000000 : ℝ)+(23819788147/12100000000000 : ℝ)*((1747/12500 : ℝ)+(11193/100000 : ℝ)))^(1027/256 : ℝ) := by
    rw [show (604779521742138693/605000000000000000 : ℝ)+(23819788147/12100000000000 : ℝ)*((1747/12500 : ℝ)+(11193/100000 : ℝ))=(10001310444067349/10000000000000000 : ℝ) by norm_num, show 1+(72819310542033/195312500000000000 : ℝ)+(7649109203338953/50000000000000000000 : ℝ)=(50026290852702099401/50000000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(72819310542033/195312500000000000 : ℝ) ≤ ((604779521742138693/605000000000000000 : ℝ)+2*(23819788147/12100000000000 : ℝ)*(1747/12500 : ℝ))^(1027/256 : ℝ) := by
    rw [show (604779521742138693/605000000000000000 : ℝ)+2*(23819788147/12100000000000 : ℝ)*(1747/12500 : ℝ)=(1000185829919473/1000000000000000 : ℝ) by norm_num, show 1+2*(72819310542033/195312500000000000 : ℝ)=(97729069310542033/97656250000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (604779521742138693/605000000000000000 : ℝ)*(X 1 0+X 2 0)+(23819788147/12100000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (1027/256 : ℝ)) (lo := (11193/100000 : ℝ)) (hi := (1747/12500 : ℝ)) (c := (604779521742138693/605000000000000000 : ℝ)) (alpha := (23819788147/12100000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (604779521742138693/605000000000000000 : ℝ)*(X 0 1+X 2 1)+(23819788147/12100000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (1027/256 : ℝ)) (lo := (11193/100000 : ℝ)) (hi := (1747/12500 : ℝ)) (c := (604779521742138693/605000000000000000 : ℝ)) (alpha := (23819788147/12100000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (604779521742138693/605000000000000000 : ℝ)*(X 0 2+X 1 2)+(23819788147/12100000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (1027/256 : ℝ)) (lo := (11193/100000 : ℝ)) (hi := (1747/12500 : ℝ)) (c := (604779521742138693/605000000000000000 : ℝ)) (alpha := (23819788147/12100000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-2093681847/10000000000 : ℝ)*X 0 0+(1344482563/2500000000 : ℝ)*X 0 1+(1344482517/2500000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1024_box_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((1058940963/2000000000 : ℝ)*X 1 0+(-2206229327/10000000000 : ℝ)*X 1 1+(5377930271/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1024_box_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((1058940971/2000000000 : ℝ)*X 2 0+(268896511/500000000 : ℝ)*X 2 1+(-1103114671/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1024_box_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((4490450349/10000000000 : ℝ)*X 0 0+(1082330383/2500000000 : ℝ)*X 0 1+(4329321681/10000000000 : ℝ)*X 0 2+(4490450349/10000000000 : ℝ)*X 1 0+(1082330383/2500000000 : ℝ)*X 1 1+(4329321681/10000000000 : ℝ)*X 1 2+(4490450349/10000000000 : ℝ)*X 2 0+(1082330383/2500000000 : ℝ)*X 2 1+(4329321681/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1024_box_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-235694431/1000000000 : ℝ)*X 0 0+(2639718369/5000000000 : ℝ)*X 0 1+(5279436941/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1024_box_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((2682239077/5000000000 : ℝ)*X 1 0+(-1122300913/5000000000 : ℝ)*X 1 1+(2639718251/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1024_box_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((2682238701/5000000000 : ℝ)*X 2 0+(5279437191/10000000000 : ℝ)*X 2 1+(-561150479/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1024_box_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((33377939/78125000 : ℝ)*X 0 0+(4438336743/10000000000 : ℝ)*X 0 1+(177533479/400000000 : ℝ)*X 0 2+(33377939/78125000 : ℝ)*X 1 0+(4438336743/10000000000 : ℝ)*X 1 1+(177533479/400000000 : ℝ)*X 1 2+(33377939/78125000 : ℝ)*X 2 0+(4438336743/10000000000 : ℝ)*X 2 1+(177533479/400000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1024_box_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp8 : ((-2302040527/10000000000 : ℝ)*X 0 0+(5212687309/10000000000 : ℝ)*X 0 1+(5387524679/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1024_box_8 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp9 : ((5287903909/10000000000 : ℝ)*X 1 0+(-1101210167/5000000000 : ℝ)*X 1 1+(5387524599/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1024_box_9 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp10 : ((5287904213/10000000000 : ℝ)*X 2 0+(1346881189/2500000000 : ℝ)*X 2 1+(-2202419717/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1024_box_10 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp11 : ((4511420249/10000000000 : ℝ)*X 0 0+(4318696321/10000000000 : ℝ)*X 0 1+(4318695951/10000000000 : ℝ)*X 0 2+(4511420249/10000000000 : ℝ)*X 1 0+(4318696321/10000000000 : ℝ)*X 1 1+(4318695951/10000000000 : ℝ)*X 1 2+(4511420249/10000000000 : ℝ)*X 2 0+(4318696321/10000000000 : ℝ)*X 2 1+(4318695951/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1024_box_11 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp12 : ((-268622879/1250000000 : ℝ)*X 0 0+(5443310919/10000000000 : ℝ)*X 0 1+(1317864661/2500000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1024_box_12 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp13 : ((1074025483/2000000000 : ℝ)*X 1 0+(-2247650143/10000000000 : ℝ)*X 1 1+(42171671/80000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1024_box_13 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp14 : ((671265853/1250000000 : ℝ)*X 2 0+(5271459127/10000000000 : ℝ)*X 2 1+(-1123825299/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1024_box_14 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp15 : ((2127242037/5000000000 : ℝ)*X 0 0+(4447160821/10000000000 : ℝ)*X 0 1+(4447161961/10000000000 : ℝ)*X 0 2+(2127242037/5000000000 : ℝ)*X 1 0+(4447160821/10000000000 : ℝ)*X 1 1+(4447161961/10000000000 : ℝ)*X 1 2+(2127242037/5000000000 : ℝ)*X 2 0+(4447160821/10000000000 : ℝ)*X 2 1+(4447161961/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1024_box_15 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  refine ⟨?_,?_,?_,?_⟩
  ·
    have hcertificate_margin : (-62223/100000 : ℝ) ≤ (-4705428965776322644200233032899/7562500000000000000000000000000 : ℝ) := by norm_num
    linear_combination (6099419/3125000000000 : ℝ)*(upper1) + (27028729/12500000000000 : ℝ)*(upper2) + (55371679/50000000000000 : ℝ)*(lower4) + (45116933/25000000000000 : ℝ)*(upper5) + (1910401478245419/50000000000000 : ℝ)*(major0) + (1910401478245419/50000000000000 : ℝ)*(major1) + (1910401478245419/50000000000000 : ℝ)*(major2) + (2764470157/100000000000000 : ℝ)*(sp1) + (11813992841/100000000000000 : ℝ)*(sp3) + (5066280581586047/100000000000000 : ℝ)*(sp4) + (506627781711589/10000000000000 : ℝ)*(sp5) + (5066219119583627/100000000000000 : ℝ)*(sp6) + (1298026850086021/50000000000000 : ℝ)*(sp7) + (61462002419/100000000000000 : ℝ)*(sp14) + (1298032757082441/50000000000000 : ℝ)*(f.failure) + (5066280581586047/100000000000000 : ℝ)*(f.sum) + (721643030371/605000000000000000000000000 : ℝ)*base65 + (318754776076452633/30250000000000000000000000000000 : ℝ)*base68 + (571530267544952633/30250000000000000000000000000000 : ℝ)*base70 + (154105910167452633/30250000000000000000000000000000 : ℝ)*base72 + (792398303091/605000000000000000000000000 : ℝ)*base73 + (261004249819952633/30250000000000000000000000000000 : ℝ)*base76 + (133914376841202633/30250000000000000000000000000000 : ℝ)*base78 + (4554039082547367/30250000000000000000000000000000 : ℝ)*base79 + (893475267101/605000000000000000000000000 : ℝ)*base81 + (1/100000000000000 : ℝ)*base88 + (18571443/5000000000000000000000 : ℝ)*base90 + (18571443/5000000000000000000000 : ℝ)*base92 + (18571443/5000000000000000000000 : ℝ)*base94 + (1/100000000000000 : ℝ)*base95 + hcertificate_margin
  ·
    have hcertificate_margin : (5921/10000 : ℝ) ≤ (8955848034192806320290573544893/15125000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (28172769/100000000000000 : ℝ)*(upper0) + (2558267/20000000000000 : ℝ)*(lower1) + (3494119/100000000000000 : ℝ)*(upper4) + (1941511599484467/50000000000000 : ℝ)*(major0) + (1941511599484467/50000000000000 : ℝ)*(major1) + (1941511599484467/50000000000000 : ℝ)*(major2) + (1276991109415549/25000000000000 : ℝ)*(sp0) + (1021591734219809/20000000000000 : ℝ)*(sp1) + (2553980549282247/50000000000000 : ℝ)*(sp2) + (1319168945980957/50000000000000 : ℝ)*(sp3) + (8921699157/100000000000000 : ℝ)*(sp5) + (1623558427/25000000000000 : ℝ)*(sp6) + (3507041771/100000000000000 : ℝ)*(sp7) + (3155136007/100000000000000 : ℝ)*(sp8) + (659585349750921/25000000000000 : ℝ)*(f.failure) + (2553983796399101/50000000000000 : ℝ)*(f.sum) + (88788973513/605000000000000000000000000 : ℝ)*base65 + (161900523398368369/30250000000000000000000000000000 : ℝ)*base68 + (275276119314368369/30250000000000000000000000000000 : ℝ)*base70 + (371682132152118369/30250000000000000000000000000000 : ℝ)*base72 + (9829646824689/302500000000000000000000000 : ℝ)*base73 + (103944114363631631/30250000000000000000000000000000 : ℝ)*base75 + (389679887925368369/30250000000000000000000000000000 : ℝ)*base78 + (1892689932423381631/30250000000000000000000000000000 : ℝ)*base79 + (965641547917/605000000000000000000000000 : ℝ)*base82 + (1/100000000000000 : ℝ)*base83 + (19530483/2500000000000000000000 : ℝ)*base90 + (19530483/2500000000000000000000 : ℝ)*base92 + (19530483/2500000000000000000000 : ℝ)*base94 + (1/100000000000000 : ℝ)*base95 + hcertificate_margin
  ·
    have hcertificate_margin : (79439/100000 : ℝ) ≤ (12015512777853327285724959389463/15125000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (4800907/6250000000000 : ℝ)*(upper0) + (32742271/100000000000000 : ℝ)*(lower3) + (4130121/1000000000000 : ℝ)*(upper4) + (2175654253422099/50000000000000 : ℝ)*(major0) + (2175654253422099/50000000000000 : ℝ)*(major1) + (2175654253422099/50000000000000 : ℝ)*(major2) + (5094183891/20000000000000 : ℝ)*(sp1) + (75421791897/20000000000000 : ℝ)*(sp2) + (1578636413/800000000000 : ℝ)*(sp3) + (3464990069/100000000000000 : ℝ)*(sp4) + (714951582652407/12500000000000 : ℝ)*(sp8) + (571959065528987/10000000000000 : ℝ)*(sp9) + (71490487715623/1250000000000 : ℝ)*(sp10) + (2956323088995533/100000000000000 : ℝ)*(sp11) + (1478260209273579/50000000000000 : ℝ)*(f.failure) + (228784645048373/4000000000000 : ℝ)*(f.sum) + (38404475297/302500000000000000000000000 : ℝ)*base66 + (259883044367923393/30250000000000000000000000000000 : ℝ)*base68 + (59928295038423393/30250000000000000000000000000000 : ℝ)*base70 + (136910498677423393/30250000000000000000000000000000 : ℝ)*base72 + (3264326616583/302500000000000000000000000 : ℝ)*base73 + (148895864668923393/30250000000000000000000000000000 : ℝ)*base76 + (193496086362423393/30250000000000000000000000000000 : ℝ)*base78 + (14035205466423393/30250000000000000000000000000000 : ℝ)*base80 + (360648328871/151250000000000000000000000 : ℝ)*base82 + (41116983/5000000000000000000000 : ℝ)*base89 + (41116983/5000000000000000000000 : ℝ)*base91 + (41116983/5000000000000000000000 : ℝ)*base93 + hcertificate_margin
  ·
    have hcertificate_margin : (-10357/12500 : ℝ) ≤ (-113923635897971442336513008397/137500000000000000000000000000 : ℝ) := by norm_num
    linear_combination (50053689/50000000000000 : ℝ)*(lower1) + (441998557/100000000000000 : ℝ)*(lower4) + (27767011/100000000000000 : ℝ)*(upper5) + (219280235096527/5000000000000 : ℝ)*(major0) + (219280235096527/5000000000000 : ℝ)*(major1) + (219280235096527/5000000000000 : ℝ)*(major2) + (32105656287/100000000000000 : ℝ)*(sp0) + (385480389589/100000000000000 : ℝ)*(sp5) + (111821474081/20000000000000 : ℝ)*(sp6) + (90069711137/100000000000000 : ℝ)*(sp7) + (2909485996511813/50000000000000 : ℝ)*(sp12) + (1454654654572581/25000000000000 : ℝ)*(sp13) + (1454611247827377/25000000000000 : ℝ)*(sp14) + (1489866543298401/50000000000000 : ℝ)*(sp15) + (1489911578153969/50000000000000 : ℝ)*(f.failure) + (5819004098679913/100000000000000 : ℝ)*(f.sum) + (29333489/88000000000000000000000 : ℝ)*base66 + (2143973800072201/275000000000000000000000000000 : ℝ)*base67 + (1560890029077799/275000000000000000000000000000 : ℝ)*base70 + (1133252065852799/275000000000000000000000000000 : ℝ)*base72 + (97919965459/11000000000000000000000000 : ℝ)*base73 + (1898790778472201/275000000000000000000000000000 : ℝ)*base75 + (1166790855752799/275000000000000000000000000000 : ℝ)*base78 + (219966144502799/275000000000000000000000000000 : ℝ)*base80 + (28186918147/11000000000000000000000000 : ℝ)*base82 + (48218987/5000000000000000000000 : ℝ)*base90 + (48218987/5000000000000000000000 : ℝ)*base92 + (48218987/5000000000000000000000 : ℝ)*base94 + (1/100000000000000 : ℝ)*base95 + hcertificate_margin
theorem rectangle_w1024_box (p A d : ℝ) (hA : A ≤ 3) (hpa : (1027/256 : ℝ) ≤ p) (hpb : p ≤ (8217/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (147176677/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (1747/12500 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11193/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(62223/100000 : ℝ) ≤ X j i ∧ X j i ≤ -(5921/10000 : ℝ) else (79439/100000 : ℝ) ≤ X j i ∧ X j i ≤ (10357/12500 : ℝ) := by
  exact frame_box_of_interval_base (base_rectangle_w1024_box p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4

theorem solution (p A d : ℝ) (hA : A ≤ 3) (hpa : (1027/256 : ℝ) ≤ p) (hpb : p ≤ (8217/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (147176677/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (1747/12500 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11193/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(62223/100000 : ℝ) ≤ X j i ∧ X j i ≤ -(5921/10000 : ℝ) else (79439/100000 : ℝ) ≤ X j i ∧ X j i ≤ (10357/12500 : ℝ) := by
  exact HlawkaSchatten.DiagonalCutoff4.rectangle_w1024_box p A d hA hpa hpb X hX hsign hratio hlower

#print axioms solution
