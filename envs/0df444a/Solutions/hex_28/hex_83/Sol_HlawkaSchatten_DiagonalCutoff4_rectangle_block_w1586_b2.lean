-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1586_b2
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-29T00:31:31.970363+00:00
-- url     : https://prove2.me/submissions/57a9ddea-5703-4a50-843b-95377b1ff6b0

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
theorem support_rectangle_w1586_box_0 (p : ℝ) (hpa : (4667/1024 : ℝ) ≤ p) (hpb : p ≤ (4669/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-781356463/5000000000 : ℝ)*x 0 + (674360137/1250000000 : ℝ)*x 1 + (5394881201/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (781356463/5000000000 : ℝ)^4669 ≤ (9277125774731/100000000000000 : ℝ)^3645 := by
    have hnat : (781356463 : ℕ)^4669*100000000000000^3645 ≤ 9277125774731^3645*5000000000^4669 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      781356463 5000000000 9277125774731 100000000000000 4669 3645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (674360137/1250000000 : ℝ)^4669 ≤ (45361436537169/100000000000000 : ℝ)^3645 := by
    have hnat : (674360137 : ℕ)^4669*100000000000000^3645 ≤ 45361436537169^3645*1250000000^4669 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      674360137 1250000000 45361436537169 100000000000000 4669 3645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5394881201/10000000000 : ℝ)^4669 ≤ (45361437668059/100000000000000 : ℝ)^3645 := by
    have hnat : (5394881201 : ℕ)^4669*100000000000000^3645 ≤ 45361437668059^3645*10000000000^4669 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5394881201 10000000000 45361437668059 100000000000000 4669 3645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4669/1024 : ℝ)) 4669 3645 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-781356463/5000000000 : ℝ), (674360137/1250000000 : ℝ), (5394881201/10000000000 : ℝ)] ![(9277125774731/100000000000000 : ℝ), (45361436537169/100000000000000 : ℝ), (45361437668059/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-781356463/5000000000 : ℝ)|^4669 ≤ (9277125774731/100000000000000 : ℝ)^3645
        have hw : |(-781356463/5000000000 : ℝ)|=(781356463/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(674360137/1250000000 : ℝ)|^4669 ≤ (45361436537169/100000000000000 : ℝ)^3645
        have hw : |(674360137/1250000000 : ℝ)|=(674360137/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5394881201/10000000000 : ℝ)|^4669 ≤ (45361437668059/100000000000000 : ℝ)^3645
        have hw : |(5394881201/10000000000 : ℝ)|=(5394881201/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1586_box_1 (p : ℝ) (hpa : (4667/1024 : ℝ) ≤ p) (hpb : p ≤ (4669/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5271122073/10000000000 : ℝ)*x 0 + (-1734835457/10000000000 : ℝ)*x 1 + (539488107/1000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5271122073/10000000000 : ℝ)^4669 ≤ (44032823077457/100000000000000 : ℝ)^3645 := by
    have hnat : (5271122073 : ℕ)^4669*100000000000000^3645 ≤ 44032823077457^3645*10000000000^4669 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5271122073 10000000000 44032823077457 100000000000000 4669 3645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1734835457/10000000000 : ℝ)^4669 ≤ (5302870324487/50000000000000 : ℝ)^3645 := by
    have hnat : (1734835457 : ℕ)^4669*50000000000000^3645 ≤ 5302870324487^3645*10000000000^4669 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1734835457 10000000000 5302870324487 50000000000000 4669 3645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (539488107/1000000000 : ℝ)^4669 ≤ (45361436257139/100000000000000 : ℝ)^3645 := by
    have hnat : (539488107 : ℕ)^4669*100000000000000^3645 ≤ 45361436257139^3645*1000000000^4669 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      539488107 1000000000 45361436257139 100000000000000 4669 3645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4669/1024 : ℝ)) 4669 3645 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5271122073/10000000000 : ℝ), (-1734835457/10000000000 : ℝ), (539488107/1000000000 : ℝ)] ![(44032823077457/100000000000000 : ℝ), (5302870324487/50000000000000 : ℝ), (45361436257139/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5271122073/10000000000 : ℝ)|^4669 ≤ (44032823077457/100000000000000 : ℝ)^3645
        have hw : |(5271122073/10000000000 : ℝ)|=(5271122073/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1734835457/10000000000 : ℝ)|^4669 ≤ (5302870324487/50000000000000 : ℝ)^3645
        have hw : |(-1734835457/10000000000 : ℝ)|=(1734835457/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(539488107/1000000000 : ℝ)|^4669 ≤ (45361436257139/100000000000000 : ℝ)^3645
        have hw : |(539488107/1000000000 : ℝ)|=(539488107/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1586_box_2 (p : ℝ) (hpa : (4667/1024 : ℝ) ≤ p) (hpb : p ≤ (4669/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (1317780473/2500000000 : ℝ)*x 0 + (5394881273/10000000000 : ℝ)*x 1 + (-867417713/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1317780473/2500000000 : ℝ)^4669 ≤ (8806564228137/20000000000000 : ℝ)^3645 := by
    have hnat : (1317780473 : ℕ)^4669*20000000000000^3645 ≤ 8806564228137^3645*2500000000^4669 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1317780473 2500000000 8806564228137 20000000000000 4669 3645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5394881273/10000000000 : ℝ)^4669 ≤ (45361438443527/100000000000000 : ℝ)^3645 := by
    have hnat : (5394881273 : ℕ)^4669*100000000000000^3645 ≤ 45361438443527^3645*10000000000^4669 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5394881273 10000000000 45361438443527 100000000000000 4669 3645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (867417713/5000000000 : ℝ)^4669 ≤ (5302870203109/50000000000000 : ℝ)^3645 := by
    have hnat : (867417713 : ℕ)^4669*50000000000000^3645 ≤ 5302870203109^3645*5000000000^4669 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      867417713 5000000000 5302870203109 50000000000000 4669 3645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4669/1024 : ℝ)) 4669 3645 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1317780473/2500000000 : ℝ), (5394881273/10000000000 : ℝ), (-867417713/5000000000 : ℝ)] ![(8806564228137/20000000000000 : ℝ), (45361438443527/100000000000000 : ℝ), (5302870203109/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1317780473/2500000000 : ℝ)|^4669 ≤ (8806564228137/20000000000000 : ℝ)^3645
        have hw : |(1317780473/2500000000 : ℝ)|=(1317780473/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5394881273/10000000000 : ℝ)|^4669 ≤ (45361438443527/100000000000000 : ℝ)^3645
        have hw : |(5394881273/10000000000 : ℝ)|=(5394881273/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-867417713/5000000000 : ℝ)|^4669 ≤ (5302870203109/50000000000000 : ℝ)^3645
        have hw : |(-867417713/5000000000 : ℝ)|=(867417713/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1586_box_3 (p : ℝ) (hpa : (4667/1024 : ℝ) ≤ p) (hpb : p ≤ (4669/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (110915627/250000000 : ℝ)*x 0 + (4143005233/10000000000 : ℝ)*x 1 + (2071502609/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (110915627/250000000 : ℝ)^4669 ≤ (8827511239137/25000000000000 : ℝ)^3645 := by
    have hnat : (110915627 : ℕ)^4669*25000000000000^3645 ≤ 8827511239137^3645*250000000^4669 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      110915627 250000000 8827511239137 25000000000000 4669 3645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4143005233/10000000000 : ℝ)^4669 ≤ (4043122198321/12500000000000 : ℝ)^3645 := by
    have hnat : (4143005233 : ℕ)^4669*12500000000000^3645 ≤ 4043122198321^3645*10000000000^4669 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4143005233 10000000000 4043122198321 12500000000000 4669 3645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2071502609/5000000000 : ℝ)^4669 ≤ (16172488718281/50000000000000 : ℝ)^3645 := by
    have hnat : (2071502609 : ℕ)^4669*50000000000000^3645 ≤ 16172488718281^3645*5000000000^4669 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2071502609 5000000000 16172488718281 50000000000000 4669 3645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4669/1024 : ℝ)) 4669 3645 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(110915627/250000000 : ℝ), (4143005233/10000000000 : ℝ), (2071502609/5000000000 : ℝ)] ![(8827511239137/25000000000000 : ℝ), (4043122198321/12500000000000 : ℝ), (16172488718281/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(110915627/250000000 : ℝ)|^4669 ≤ (8827511239137/25000000000000 : ℝ)^3645
        have hw : |(110915627/250000000 : ℝ)|=(110915627/250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4143005233/10000000000 : ℝ)|^4669 ≤ (4043122198321/12500000000000 : ℝ)^3645
        have hw : |(4143005233/10000000000 : ℝ)|=(4143005233/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2071502609/5000000000 : ℝ)|^4669 ≤ (16172488718281/50000000000000 : ℝ)^3645
        have hw : |(2071502609/5000000000 : ℝ)|=(2071502609/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1586_box_4 (p : ℝ) (hpa : (4667/1024 : ℝ) ≤ p) (hpb : p ≤ (4669/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-1970639137/10000000000 : ℝ)*x 0 + (5245305911/10000000000 : ℝ)*x 1 + (5245306453/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1970639137/10000000000 : ℝ)^4669 ≤ (124864537541/1000000000000 : ℝ)^3645 := by
    have hnat : (1970639137 : ℕ)^4669*1000000000000^3645 ≤ 124864537541^3645*10000000000^4669 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1970639137 10000000000 124864537541 1000000000000 4669 3645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5245305911/10000000000 : ℝ)^4669 ≤ (21878385110661/50000000000000 : ℝ)^3645 := by
    have hnat : (5245305911 : ℕ)^4669*50000000000000^3645 ≤ 21878385110661^3645*10000000000^4669 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5245305911 10000000000 21878385110661 50000000000000 4669 3645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5245306453/10000000000 : ℝ)^4669 ≤ (21878388006471/50000000000000 : ℝ)^3645 := by
    have hnat : (5245306453 : ℕ)^4669*50000000000000^3645 ≤ 21878388006471^3645*10000000000^4669 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5245306453 10000000000 21878388006471 50000000000000 4669 3645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4669/1024 : ℝ)) 4669 3645 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1970639137/10000000000 : ℝ), (5245305911/10000000000 : ℝ), (5245306453/10000000000 : ℝ)] ![(124864537541/1000000000000 : ℝ), (21878385110661/50000000000000 : ℝ), (21878388006471/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1970639137/10000000000 : ℝ)|^4669 ≤ (124864537541/1000000000000 : ℝ)^3645
        have hw : |(-1970639137/10000000000 : ℝ)|=(1970639137/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5245305911/10000000000 : ℝ)|^4669 ≤ (21878385110661/50000000000000 : ℝ)^3645
        have hw : |(5245305911/10000000000 : ℝ)|=(5245305911/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5245306453/10000000000 : ℝ)|^4669 ≤ (21878388006471/50000000000000 : ℝ)^3645
        have hw : |(5245306453/10000000000 : ℝ)|=(5245306453/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1586_box_5 (p : ℝ) (hpa : (4667/1024 : ℝ) ≤ p) (hpb : p ≤ (4669/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5374681697/10000000000 : ℝ)*x 0 + (-1797538059/10000000000 : ℝ)*x 1 + (2622653281/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5374681697/10000000000 : ℝ)^4669 ≤ (180575982949/400000000000 : ℝ)^3645 := by
    have hnat : (5374681697 : ℕ)^4669*400000000000^3645 ≤ 180575982949^3645*10000000000^4669 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5374681697 10000000000 180575982949 400000000000 4669 3645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1797538059/10000000000 : ℝ)^4669 ≤ (11099227061111/100000000000000 : ℝ)^3645 := by
    have hnat : (1797538059 : ℕ)^4669*100000000000000^3645 ≤ 11099227061111^3645*10000000000^4669 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1797538059 10000000000 11099227061111 100000000000000 4669 3645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2622653281/5000000000 : ℝ)^4669 ≤ (21878388588839/50000000000000 : ℝ)^3645 := by
    have hnat : (2622653281 : ℕ)^4669*50000000000000^3645 ≤ 21878388588839^3645*5000000000^4669 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2622653281 5000000000 21878388588839 50000000000000 4669 3645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4669/1024 : ℝ)) 4669 3645 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5374681697/10000000000 : ℝ), (-1797538059/10000000000 : ℝ), (2622653281/5000000000 : ℝ)] ![(180575982949/400000000000 : ℝ), (11099227061111/100000000000000 : ℝ), (21878388588839/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5374681697/10000000000 : ℝ)|^4669 ≤ (180575982949/400000000000 : ℝ)^3645
        have hw : |(5374681697/10000000000 : ℝ)|=(5374681697/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1797538059/10000000000 : ℝ)|^4669 ≤ (11099227061111/100000000000000 : ℝ)^3645
        have hw : |(-1797538059/10000000000 : ℝ)|=(1797538059/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2622653281/5000000000 : ℝ)|^4669 ≤ (21878388588839/50000000000000 : ℝ)^3645
        have hw : |(2622653281/5000000000 : ℝ)|=(2622653281/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1586_box_6 (p : ℝ) (hpa : (4667/1024 : ℝ) ≤ p) (hpb : p ≤ (4669/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (671835239/1250000000 : ℝ)*x 0 + (104906127/200000000 : ℝ)*x 1 + (-898769027/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (671835239/1250000000 : ℝ)^4669 ≤ (11285999512611/25000000000000 : ℝ)^3645 := by
    have hnat : (671835239 : ℕ)^4669*25000000000000^3645 ≤ 11285999512611^3645*1250000000^4669 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      671835239 1250000000 11285999512611 25000000000000 4669 3645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (104906127/200000000 : ℝ)^4669 ≤ (43756774912321/100000000000000 : ℝ)^3645 := by
    have hnat : (104906127 : ℕ)^4669*100000000000000^3645 ≤ 43756774912321^3645*200000000^4669 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      104906127 200000000 43756774912321 100000000000000 4669 3645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (898769027/5000000000 : ℝ)^4669 ≤ (2774806755391/25000000000000 : ℝ)^3645 := by
    have hnat : (898769027 : ℕ)^4669*25000000000000^3645 ≤ 2774806755391^3645*5000000000^4669 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      898769027 5000000000 2774806755391 25000000000000 4669 3645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4669/1024 : ℝ)) 4669 3645 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(671835239/1250000000 : ℝ), (104906127/200000000 : ℝ), (-898769027/5000000000 : ℝ)] ![(11285999512611/25000000000000 : ℝ), (43756774912321/100000000000000 : ℝ), (2774806755391/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(671835239/1250000000 : ℝ)|^4669 ≤ (11285999512611/25000000000000 : ℝ)^3645
        have hw : |(671835239/1250000000 : ℝ)|=(671835239/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(104906127/200000000 : ℝ)|^4669 ≤ (43756774912321/100000000000000 : ℝ)^3645
        have hw : |(104906127/200000000 : ℝ)|=(104906127/200000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-898769027/5000000000 : ℝ)|^4669 ≤ (2774806755391/25000000000000 : ℝ)^3645
        have hw : |(-898769027/5000000000 : ℝ)|=(898769027/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1586_box_7 (p : ℝ) (hpa : (4667/1024 : ℝ) ≤ p) (hpb : p ≤ (4669/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (252102533/625000000 : ℝ)*x 0 + (4344371219/10000000000 : ℝ)*x 1 + (4344372297/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (252102533/625000000 : ℝ)^4669 ≤ (781384180971/2500000000000 : ℝ)^3645 := by
    have hnat : (252102533 : ℕ)^4669*2500000000000^3645 ≤ 781384180971^3645*625000000^4669 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      252102533 625000000 781384180971 2500000000000 4669 3645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4344371219/10000000000 : ℝ)^4669 ≤ (34372310909671/100000000000000 : ℝ)^3645 := by
    have hnat : (4344371219 : ℕ)^4669*100000000000000^3645 ≤ 34372310909671^3645*10000000000^4669 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4344371219 10000000000 34372310909671 100000000000000 4669 3645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4344372297/10000000000 : ℝ)^4669 ≤ (4296540229351/12500000000000 : ℝ)^3645 := by
    have hnat : (4344372297 : ℕ)^4669*12500000000000^3645 ≤ 4296540229351^3645*10000000000^4669 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4344372297 10000000000 4296540229351 12500000000000 4669 3645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4669/1024 : ℝ)) 4669 3645 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(252102533/625000000 : ℝ), (4344371219/10000000000 : ℝ), (4344372297/10000000000 : ℝ)] ![(781384180971/2500000000000 : ℝ), (34372310909671/100000000000000 : ℝ), (4296540229351/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(252102533/625000000 : ℝ)|^4669 ≤ (781384180971/2500000000000 : ℝ)^3645
        have hw : |(252102533/625000000 : ℝ)|=(252102533/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4344371219/10000000000 : ℝ)|^4669 ≤ (34372310909671/100000000000000 : ℝ)^3645
        have hw : |(4344371219/10000000000 : ℝ)|=(4344371219/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4344372297/10000000000 : ℝ)|^4669 ≤ (4296540229351/12500000000000 : ℝ)^3645
        have hw : |(4344372297/10000000000 : ℝ)|=(4344372297/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1586_box_8 (p : ℝ) (hpa : (4667/1024 : ℝ) ≤ p) (hpb : p ≤ (4669/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-1884108827/10000000000 : ℝ)*x 0 + (5139762373/10000000000 : ℝ)*x 1 + (5415098653/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1884108827/10000000000 : ℝ)^4669 ≤ (2947131392337/25000000000000 : ℝ)^3645 := by
    have hnat : (1884108827 : ℕ)^4669*25000000000000^3645 ≤ 2947131392337^3645*10000000000^4669 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1884108827 10000000000 2947131392337 25000000000000 4669 3645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5139762373/10000000000 : ℝ)^4669 ≤ (42632172470409/100000000000000 : ℝ)^3645 := by
    have hnat : (5139762373 : ℕ)^4669*100000000000000^3645 ≤ 42632172470409^3645*10000000000^4669 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5139762373 10000000000 42632172470409 100000000000000 4669 3645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5415098653/10000000000 : ℝ)^4669 ≤ (11394825487477/25000000000000 : ℝ)^3645 := by
    have hnat : (5415098653 : ℕ)^4669*25000000000000^3645 ≤ 11394825487477^3645*10000000000^4669 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5415098653 10000000000 11394825487477 25000000000000 4669 3645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4669/1024 : ℝ)) 4669 3645 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1884108827/10000000000 : ℝ), (5139762373/10000000000 : ℝ), (5415098653/10000000000 : ℝ)] ![(2947131392337/25000000000000 : ℝ), (42632172470409/100000000000000 : ℝ), (11394825487477/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1884108827/10000000000 : ℝ)|^4669 ≤ (2947131392337/25000000000000 : ℝ)^3645
        have hw : |(-1884108827/10000000000 : ℝ)|=(1884108827/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5139762373/10000000000 : ℝ)|^4669 ≤ (42632172470409/100000000000000 : ℝ)^3645
        have hw : |(5139762373/10000000000 : ℝ)|=(5139762373/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5415098653/10000000000 : ℝ)|^4669 ≤ (11394825487477/25000000000000 : ℝ)^3645
        have hw : |(5415098653/10000000000 : ℝ)|=(5415098653/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1586_box_9 (p : ℝ) (hpa : (4667/1024 : ℝ) ≤ p) (hpb : p ≤ (4669/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (2628560693/5000000000 : ℝ)*x 0 + (-43153293/250000000 : ℝ)*x 1 + (1353774683/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2628560693/5000000000 : ℝ)^4669 ≤ (43883066130487/100000000000000 : ℝ)^3645 := by
    have hnat : (2628560693 : ℕ)^4669*100000000000000^3645 ≤ 43883066130487^3645*5000000000^4669 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2628560693 5000000000 43883066130487 100000000000000 4669 3645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (43153293/250000000 : ℝ)^4669 ≤ (10537631057019/100000000000000 : ℝ)^3645 := by
    have hnat : (43153293 : ℕ)^4669*100000000000000^3645 ≤ 10537631057019^3645*250000000^4669 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      43153293 250000000 10537631057019 100000000000000 4669 3645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1353774683/2500000000 : ℝ)^4669 ≤ (45579302801663/100000000000000 : ℝ)^3645 := by
    have hnat : (1353774683 : ℕ)^4669*100000000000000^3645 ≤ 45579302801663^3645*2500000000^4669 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1353774683 2500000000 45579302801663 100000000000000 4669 3645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4669/1024 : ℝ)) 4669 3645 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2628560693/5000000000 : ℝ), (-43153293/250000000 : ℝ), (1353774683/2500000000 : ℝ)] ![(43883066130487/100000000000000 : ℝ), (10537631057019/100000000000000 : ℝ), (45579302801663/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2628560693/5000000000 : ℝ)|^4669 ≤ (43883066130487/100000000000000 : ℝ)^3645
        have hw : |(2628560693/5000000000 : ℝ)|=(2628560693/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-43153293/250000000 : ℝ)|^4669 ≤ (10537631057019/100000000000000 : ℝ)^3645
        have hw : |(-43153293/250000000 : ℝ)|=(43153293/250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1353774683/2500000000 : ℝ)|^4669 ≤ (45579302801663/100000000000000 : ℝ)^3645
        have hw : |(1353774683/2500000000 : ℝ)|=(1353774683/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1586_box_10 (p : ℝ) (hpa : (4667/1024 : ℝ) ≤ p) (hpb : p ≤ (4669/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (1314280461/2500000000 : ℝ)*x 0 + (5415098139/10000000000 : ℝ)*x 1 + (-1726131911/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1314280461/2500000000 : ℝ)^4669 ≤ (43883071027607/100000000000000 : ℝ)^3645 := by
    have hnat : (1314280461 : ℕ)^4669*100000000000000^3645 ≤ 43883071027607^3645*2500000000^4669 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1314280461 2500000000 43883071027607 100000000000000 4669 3645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5415098139/10000000000 : ℝ)^4669 ≤ (45579296408109/100000000000000 : ℝ)^3645 := by
    have hnat : (5415098139 : ℕ)^4669*100000000000000^3645 ≤ 45579296408109^3645*10000000000^4669 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5415098139 10000000000 45579296408109 100000000000000 4669 3645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1726131911/10000000000 : ℝ)^4669 ≤ (52688162753/500000000000 : ℝ)^3645 := by
    have hnat : (1726131911 : ℕ)^4669*500000000000^3645 ≤ 52688162753^3645*10000000000^4669 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1726131911 10000000000 52688162753 500000000000 4669 3645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4669/1024 : ℝ)) 4669 3645 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1314280461/2500000000 : ℝ), (5415098139/10000000000 : ℝ), (-1726131911/10000000000 : ℝ)] ![(43883071027607/100000000000000 : ℝ), (45579296408109/100000000000000 : ℝ), (52688162753/500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1314280461/2500000000 : ℝ)|^4669 ≤ (43883071027607/100000000000000 : ℝ)^3645
        have hw : |(1314280461/2500000000 : ℝ)|=(1314280461/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5415098139/10000000000 : ℝ)|^4669 ≤ (45579296408109/100000000000000 : ℝ)^3645
        have hw : |(5415098139/10000000000 : ℝ)|=(5415098139/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1726131911/10000000000 : ℝ)|^4669 ≤ (52688162753/500000000000 : ℝ)^3645
        have hw : |(-1726131911/10000000000 : ℝ)|=(1726131911/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1586_box_11 (p : ℝ) (hpa : (4667/1024 : ℝ) ≤ p) (hpb : p ≤ (4669/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (4489950893/10000000000 : ℝ)*x 0 + (4115753293/10000000000 : ℝ)*x 1 + (164630147/400000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4489950893/10000000000 : ℝ)^4669 ≤ (35854597615671/100000000000000 : ℝ)^3645 := by
    have hnat : (4489950893 : ℕ)^4669*100000000000000^3645 ≤ 35854597615671^3645*10000000000^4669 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4489950893 10000000000 35854597615671 100000000000000 4669 3645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4115753293/10000000000 : ℝ)^4669 ≤ (2004543704811/6250000000000 : ℝ)^3645 := by
    have hnat : (4115753293 : ℕ)^4669*6250000000000^3645 ≤ 2004543704811^3645*10000000000^4669 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4115753293 10000000000 2004543704811 6250000000000 4669 3645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (164630147/400000000 : ℝ)^4669 ≤ (6414540618011/20000000000000 : ℝ)^3645 := by
    have hnat : (164630147 : ℕ)^4669*20000000000000^3645 ≤ 6414540618011^3645*400000000^4669 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      164630147 400000000 6414540618011 20000000000000 4669 3645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4669/1024 : ℝ)) 4669 3645 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4489950893/10000000000 : ℝ), (4115753293/10000000000 : ℝ), (164630147/400000000 : ℝ)] ![(35854597615671/100000000000000 : ℝ), (2004543704811/6250000000000 : ℝ), (6414540618011/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4489950893/10000000000 : ℝ)|^4669 ≤ (35854597615671/100000000000000 : ℝ)^3645
        have hw : |(4489950893/10000000000 : ℝ)|=(4489950893/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4115753293/10000000000 : ℝ)|^4669 ≤ (2004543704811/6250000000000 : ℝ)^3645
        have hw : |(4115753293/10000000000 : ℝ)|=(4115753293/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(164630147/400000000 : ℝ)|^4669 ≤ (6414540618011/20000000000000 : ℝ)^3645
        have hw : |(164630147/400000000 : ℝ)|=(164630147/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1586_box_12 (p : ℝ) (hpa : (4667/1024 : ℝ) ≤ p) (hpb : p ≤ (4669/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-1648833519/10000000000 : ℝ)*x 0 + (1374313211/2500000000 : ℝ)*x 1 + (2615128881/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1648833519/10000000000 : ℝ)^4669 ≤ (4968509363487/50000000000000 : ℝ)^3645 := by
    have hnat : (1648833519 : ℕ)^4669*50000000000000^3645 ≤ 4968509363487^3645*10000000000^4669 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1648833519 10000000000 4968509363487 50000000000000 4669 3645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1374313211/2500000000 : ℝ)^4669 ≤ (1452092043421/3125000000000 : ℝ)^3645 := by
    have hnat : (1374313211 : ℕ)^4669*3125000000000^3645 ≤ 1452092043421^3645*2500000000^4669 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1374313211 2500000000 1452092043421 3125000000000 4669 3645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2615128881/5000000000 : ℝ)^4669 ≤ (1743841434941/4000000000000 : ℝ)^3645 := by
    have hnat : (2615128881 : ℕ)^4669*4000000000000^3645 ≤ 1743841434941^3645*5000000000^4669 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2615128881 5000000000 1743841434941 4000000000000 4669 3645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4669/1024 : ℝ)) 4669 3645 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1648833519/10000000000 : ℝ), (1374313211/2500000000 : ℝ), (2615128881/5000000000 : ℝ)] ![(4968509363487/50000000000000 : ℝ), (1452092043421/3125000000000 : ℝ), (1743841434941/4000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1648833519/10000000000 : ℝ)|^4669 ≤ (4968509363487/50000000000000 : ℝ)^3645
        have hw : |(-1648833519/10000000000 : ℝ)|=(1648833519/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1374313211/2500000000 : ℝ)|^4669 ≤ (1452092043421/3125000000000 : ℝ)^3645
        have hw : |(1374313211/2500000000 : ℝ)|=(1374313211/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2615128881/5000000000 : ℝ)|^4669 ≤ (1743841434941/4000000000000 : ℝ)^3645
        have hw : |(2615128881/5000000000 : ℝ)|=(2615128881/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1586_box_13 (p : ℝ) (hpa : (4667/1024 : ℝ) ≤ p) (hpb : p ≤ (4669/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (673137831/1250000000 : ℝ)*x 0 + (-901839259/5000000000 : ℝ)*x 1 + (81722779/156250000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (673137831/1250000000 : ℝ)^4669 ≤ (9051229140899/20000000000000 : ℝ)^3645 := by
    have hnat : (673137831 : ℕ)^4669*20000000000000^3645 ≤ 9051229140899^3645*1250000000^4669 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      673137831 1250000000 9051229140899 20000000000000 4669 3645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (901839259/5000000000 : ℝ)^4669 ≤ (11147817406909/100000000000000 : ℝ)^3645 := by
    have hnat : (901839259 : ℕ)^4669*100000000000000^3645 ≤ 11147817406909^3645*5000000000^4669 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      901839259 5000000000 11147817406909 100000000000000 4669 3645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (81722779/156250000 : ℝ)^4669 ≤ (21798018438583/50000000000000 : ℝ)^3645 := by
    have hnat : (81722779 : ℕ)^4669*50000000000000^3645 ≤ 21798018438583^3645*156250000^4669 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      81722779 156250000 21798018438583 50000000000000 4669 3645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4669/1024 : ℝ)) 4669 3645 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(673137831/1250000000 : ℝ), (-901839259/5000000000 : ℝ), (81722779/156250000 : ℝ)] ![(9051229140899/20000000000000 : ℝ), (11147817406909/100000000000000 : ℝ), (21798018438583/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(673137831/1250000000 : ℝ)|^4669 ≤ (9051229140899/20000000000000 : ℝ)^3645
        have hw : |(673137831/1250000000 : ℝ)|=(673137831/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-901839259/5000000000 : ℝ)|^4669 ≤ (11147817406909/100000000000000 : ℝ)^3645
        have hw : |(-901839259/5000000000 : ℝ)|=(901839259/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(81722779/156250000 : ℝ)|^4669 ≤ (21798018438583/50000000000000 : ℝ)^3645
        have hw : |(81722779/156250000 : ℝ)|=(81722779/156250000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1586_box_14 (p : ℝ) (hpa : (4667/1024 : ℝ) ≤ p) (hpb : p ≤ (4669/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (1346275667/2500000000 : ℝ)*x 0 + (5230258109/10000000000 : ℝ)*x 1 + (-36073563/200000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1346275667/2500000000 : ℝ)^4669 ≤ (45256145919793/100000000000000 : ℝ)^3645 := by
    have hnat : (1346275667 : ℕ)^4669*100000000000000^3645 ≤ 45256145919793^3645*2500000000^4669 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1346275667 2500000000 45256145919793 100000000000000 4669 3645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5230258109/10000000000 : ℝ)^4669 ≤ (43596039578453/100000000000000 : ℝ)^3645 := by
    have hnat : (5230258109 : ℕ)^4669*100000000000000^3645 ≤ 43596039578453^3645*10000000000^4669 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5230258109 10000000000 43596039578453 100000000000000 4669 3645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (36073563/200000000 : ℝ)^4669 ≤ (11147814493477/100000000000000 : ℝ)^3645 := by
    have hnat : (36073563 : ℕ)^4669*100000000000000^3645 ≤ 11147814493477^3645*200000000^4669 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      36073563 200000000 11147814493477 100000000000000 4669 3645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4669/1024 : ℝ)) 4669 3645 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1346275667/2500000000 : ℝ), (5230258109/10000000000 : ℝ), (-36073563/200000000 : ℝ)] ![(45256145919793/100000000000000 : ℝ), (43596039578453/100000000000000 : ℝ), (11147814493477/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1346275667/2500000000 : ℝ)|^4669 ≤ (45256145919793/100000000000000 : ℝ)^3645
        have hw : |(1346275667/2500000000 : ℝ)|=(1346275667/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5230258109/10000000000 : ℝ)|^4669 ≤ (43596039578453/100000000000000 : ℝ)^3645
        have hw : |(5230258109/10000000000 : ℝ)|=(5230258109/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-36073563/200000000 : ℝ)|^4669 ≤ (11147814493477/100000000000000 : ℝ)^3645
        have hw : |(-36073563/200000000 : ℝ)|=(36073563/200000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1586_box_15 (p : ℝ) (hpa : (4667/1024 : ℝ) ≤ p) (hpb : p ≤ (4669/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (798446453/2000000000 : ℝ)*x 0 + (4364606019/10000000000 : ℝ)*x 1 + (2182303163/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (798446453/2000000000 : ℝ)^4669 ≤ (15422481178483/50000000000000 : ℝ)^3645 := by
    have hnat : (798446453 : ℕ)^4669*50000000000000^3645 ≤ 15422481178483^3645*2000000000^4669 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      798446453 2000000000 15422481178483 50000000000000 4669 3645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4364606019/10000000000 : ℝ)^4669 ≤ (17288758628361/50000000000000 : ℝ)^3645 := by
    have hnat : (4364606019 : ℕ)^4669*50000000000000^3645 ≤ 17288758628361^3645*10000000000^4669 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4364606019 10000000000 17288758628361 50000000000000 4669 3645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2182303163/5000000000 : ℝ)^4669 ≤ (34577520372119/100000000000000 : ℝ)^3645 := by
    have hnat : (2182303163 : ℕ)^4669*100000000000000^3645 ≤ 34577520372119^3645*5000000000^4669 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2182303163 5000000000 34577520372119 100000000000000 4669 3645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4669/1024 : ℝ)) 4669 3645 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(798446453/2000000000 : ℝ), (4364606019/10000000000 : ℝ), (2182303163/5000000000 : ℝ)] ![(15422481178483/50000000000000 : ℝ), (17288758628361/50000000000000 : ℝ), (34577520372119/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(798446453/2000000000 : ℝ)|^4669 ≤ (15422481178483/50000000000000 : ℝ)^3645
        have hw : |(798446453/2000000000 : ℝ)|=(798446453/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4364606019/10000000000 : ℝ)|^4669 ≤ (17288758628361/50000000000000 : ℝ)^3645
        have hw : |(4364606019/10000000000 : ℝ)|=(4364606019/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2182303163/5000000000 : ℝ)|^4669 ≤ (34577520372119/100000000000000 : ℝ)^3645
        have hw : |(2182303163/5000000000 : ℝ)|=(2182303163/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1586_box (p A d : ℝ) (hA : A ≤ 3) (hpa : (4667/1024 : ℝ) ≤ p) (hpb : p ≤ (4669/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (3386313/2000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (15483/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (2793/25000 : ℝ)*pair X i i ≤ pair X i h) :
    -(31929/50000 : ℝ) ≤ X 0 0 ∧ X 0 0 ≤ -(58979/100000 : ℝ) ∧ (40539/50000 : ℝ) ≤ X 0 1 ∧ X 0 1 ≤ (2702/3125 : ℝ) := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (15483/100000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (2793/25000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (15483/100000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (2793/25000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (15483/100000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (2793/25000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (15483/100000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (2793/25000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (15483/100000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (2793/25000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (15483/100000 : ℝ)*(X 0 2+X 1 2) := by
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
  have hpowlo : (2793/25000 : ℝ) ^ (4667/1024 : ℝ) ≤ (1147321577707779/25000000000000000000 : ℝ) := by
    have hpowers : (2793/25000 : ℝ)^4667 ≤ (1147321577707779/25000000000000000000 : ℝ)^1024 := by
      have hnat : (2793 : ℕ)^4667*25000000000000000000^1024 ≤ 1147321577707779^1024*25000^4667 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2793 25000 1147321577707779 25000000000000000000 4667 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (2793/25000 : ℝ)) (X := (1147321577707779/25000000000000000000 : ℝ)) (by norm_num) (by norm_num) 4667 1024 (by norm_num) hpowers
    exact h
  have hpowhi : (15483/100000 : ℝ) ^ (4667/1024 : ℝ) ≤ (5077030248659991/25000000000000000000 : ℝ) := by
    have hpowers : (15483/100000 : ℝ)^4667 ≤ (5077030248659991/25000000000000000000 : ℝ)^1024 := by
      have hnat : (15483 : ℕ)^4667*25000000000000000000^1024 ≤ 5077030248659991^1024*100000^4667 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        15483 100000 5077030248659991 25000000000000000000 4667 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (15483/100000 : ℝ)) (X := (5077030248659991/25000000000000000000 : ℝ)) (by norm_num) (by norm_num) 4667 1024 (by norm_num) hpowers
    exact h
  have hcorner00 : (12501147321577707779/12500000000000000000 : ℝ) ≤ (5000100691254383/5000000000000000 : ℝ) ^ (4667/1024 : ℝ) := by
    have hpowers : (12501147321577707779/12500000000000000000 : ℝ)^1024 ≤ (5000100691254383/5000000000000000 : ℝ)^4667 := by
      have hnat : (12501147321577707779 : ℕ)^1024*5000000000000000^4667 ≤ 5000100691254383^4667*12500000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        12501147321577707779 12500000000000000000 5000100691254383 5000000000000000 1024 4667 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5000100691254383/5000000000000000 : ℝ)) (X := (12501147321577707779/12500000000000000000 : ℝ)) (by norm_num) 4667 1024 (by norm_num) hpowers
    exact h
  have hcorner10 : (2500622435182636777/2500000000000000000 : ℝ) ≤ (2000109245631143/2000000000000000 : ℝ) ^ (4667/1024 : ℝ) := by
    have hpowers : (2500622435182636777/2500000000000000000 : ℝ)^1024 ≤ (2000109245631143/2000000000000000 : ℝ)^4667 := by
      have hnat : (2500622435182636777 : ℕ)^1024*2000000000000000^4667 ≤ 2000109245631143^4667*2500000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2500622435182636777 2500000000000000000 2000109245631143 2000000000000000 1024 4667 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2000109245631143/2000000000000000 : ℝ)) (X := (2500622435182636777/2500000000000000000 : ℝ)) (by norm_num) 4667 1024 (by norm_num) hpowers
    exact h
  have hcorner11 : (12505077030248659991/12500000000000000000 : ℝ) ≤ (1250111384225333/1250000000000000 : ℝ) ^ (4667/1024 : ℝ) := by
    have hpowers : (12505077030248659991/12500000000000000000 : ℝ)^1024 ≤ (1250111384225333/1250000000000000 : ℝ)^4667 := by
      have hnat : (12505077030248659991 : ℕ)^1024*1250000000000000^4667 ≤ 1250111384225333^4667*12500000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        12505077030248659991 12500000000000000000 1250111384225333 1250000000000000 1024 4667 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (1250111384225333/1250000000000000 : ℝ)) (X := (12505077030248659991/12500000000000000000 : ℝ)) (by norm_num) 4667 1024 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(1147321577707779/25000000000000000000 : ℝ) ≤ ((478924032542887353/479000000000000000 : ℝ)+2*(114948548983/143700000000000 : ℝ)*(2793/25000 : ℝ))^(4667/1024 : ℝ) := by
    rw [show (478924032542887353/479000000000000000 : ℝ)+2*(114948548983/143700000000000 : ℝ)*(2793/25000 : ℝ)=(5000100691254383/5000000000000000 : ℝ) by norm_num, show 1+2*(1147321577707779/25000000000000000000 : ℝ)=(12501147321577707779/12500000000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(5077030248659991/25000000000000000000 : ℝ)+(1147321577707779/25000000000000000000 : ℝ) ≤ ((478924032542887353/479000000000000000 : ℝ)+(114948548983/143700000000000 : ℝ)*((15483/100000 : ℝ)+(2793/25000 : ℝ)))^(4667/1024 : ℝ) := by
    rw [show (478924032542887353/479000000000000000 : ℝ)+(114948548983/143700000000000 : ℝ)*((15483/100000 : ℝ)+(2793/25000 : ℝ))=(2000109245631143/2000000000000000 : ℝ) by norm_num, show 1+(5077030248659991/25000000000000000000 : ℝ)+(1147321577707779/25000000000000000000 : ℝ)=(2500622435182636777/2500000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(5077030248659991/25000000000000000000 : ℝ) ≤ ((478924032542887353/479000000000000000 : ℝ)+2*(114948548983/143700000000000 : ℝ)*(15483/100000 : ℝ))^(4667/1024 : ℝ) := by
    rw [show (478924032542887353/479000000000000000 : ℝ)+2*(114948548983/143700000000000 : ℝ)*(15483/100000 : ℝ)=(1250111384225333/1250000000000000 : ℝ) by norm_num, show 1+2*(5077030248659991/25000000000000000000 : ℝ)=(12505077030248659991/12500000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (478924032542887353/479000000000000000 : ℝ)*(X 1 0+X 2 0)+(114948548983/143700000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4667/1024 : ℝ)) (lo := (2793/25000 : ℝ)) (hi := (15483/100000 : ℝ)) (c := (478924032542887353/479000000000000000 : ℝ)) (alpha := (114948548983/143700000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (478924032542887353/479000000000000000 : ℝ)*(X 0 1+X 2 1)+(114948548983/143700000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4667/1024 : ℝ)) (lo := (2793/25000 : ℝ)) (hi := (15483/100000 : ℝ)) (c := (478924032542887353/479000000000000000 : ℝ)) (alpha := (114948548983/143700000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (478924032542887353/479000000000000000 : ℝ)*(X 0 2+X 1 2)+(114948548983/143700000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4667/1024 : ℝ)) (lo := (2793/25000 : ℝ)) (hi := (15483/100000 : ℝ)) (c := (478924032542887353/479000000000000000 : ℝ)) (alpha := (114948548983/143700000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-781356463/5000000000 : ℝ)*X 0 0+(674360137/1250000000 : ℝ)*X 0 1+(5394881201/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1586_box_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((5271122073/10000000000 : ℝ)*X 1 0+(-1734835457/10000000000 : ℝ)*X 1 1+(539488107/1000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1586_box_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((1317780473/2500000000 : ℝ)*X 2 0+(5394881273/10000000000 : ℝ)*X 2 1+(-867417713/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1586_box_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((110915627/250000000 : ℝ)*X 0 0+(4143005233/10000000000 : ℝ)*X 0 1+(2071502609/5000000000 : ℝ)*X 0 2+(110915627/250000000 : ℝ)*X 1 0+(4143005233/10000000000 : ℝ)*X 1 1+(2071502609/5000000000 : ℝ)*X 1 2+(110915627/250000000 : ℝ)*X 2 0+(4143005233/10000000000 : ℝ)*X 2 1+(2071502609/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1586_box_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-1970639137/10000000000 : ℝ)*X 0 0+(5245305911/10000000000 : ℝ)*X 0 1+(5245306453/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1586_box_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((5374681697/10000000000 : ℝ)*X 1 0+(-1797538059/10000000000 : ℝ)*X 1 1+(2622653281/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1586_box_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((671835239/1250000000 : ℝ)*X 2 0+(104906127/200000000 : ℝ)*X 2 1+(-898769027/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1586_box_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((252102533/625000000 : ℝ)*X 0 0+(4344371219/10000000000 : ℝ)*X 0 1+(4344372297/10000000000 : ℝ)*X 0 2+(252102533/625000000 : ℝ)*X 1 0+(4344371219/10000000000 : ℝ)*X 1 1+(4344372297/10000000000 : ℝ)*X 1 2+(252102533/625000000 : ℝ)*X 2 0+(4344371219/10000000000 : ℝ)*X 2 1+(4344372297/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1586_box_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp8 : ((-1884108827/10000000000 : ℝ)*X 0 0+(5139762373/10000000000 : ℝ)*X 0 1+(5415098653/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1586_box_8 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp9 : ((2628560693/5000000000 : ℝ)*X 1 0+(-43153293/250000000 : ℝ)*X 1 1+(1353774683/2500000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1586_box_9 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp10 : ((1314280461/2500000000 : ℝ)*X 2 0+(5415098139/10000000000 : ℝ)*X 2 1+(-1726131911/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1586_box_10 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp11 : ((4489950893/10000000000 : ℝ)*X 0 0+(4115753293/10000000000 : ℝ)*X 0 1+(164630147/400000000 : ℝ)*X 0 2+(4489950893/10000000000 : ℝ)*X 1 0+(4115753293/10000000000 : ℝ)*X 1 1+(164630147/400000000 : ℝ)*X 1 2+(4489950893/10000000000 : ℝ)*X 2 0+(4115753293/10000000000 : ℝ)*X 2 1+(164630147/400000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1586_box_11 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp12 : ((-1648833519/10000000000 : ℝ)*X 0 0+(1374313211/2500000000 : ℝ)*X 0 1+(2615128881/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1586_box_12 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp13 : ((673137831/1250000000 : ℝ)*X 1 0+(-901839259/5000000000 : ℝ)*X 1 1+(81722779/156250000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1586_box_13 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp14 : ((1346275667/2500000000 : ℝ)*X 2 0+(5230258109/10000000000 : ℝ)*X 2 1+(-36073563/200000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1586_box_14 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp15 : ((798446453/2000000000 : ℝ)*X 0 0+(4364606019/10000000000 : ℝ)*X 0 1+(2182303163/5000000000 : ℝ)*X 0 2+(798446453/2000000000 : ℝ)*X 1 0+(4364606019/10000000000 : ℝ)*X 1 1+(2182303163/5000000000 : ℝ)*X 1 2+(798446453/2000000000 : ℝ)*X 2 0+(4364606019/10000000000 : ℝ)*X 2 1+(2182303163/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1586_box_15 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  refine ⟨?_,?_,?_,?_⟩
  ·
    have hcertificate_margin : (-31929/50000 : ℝ) ≤ (-7646661720578848904831340313961/11975000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (57940671/100000000000000 : ℝ)*(lower3) + (62118363/100000000000000 : ℝ)*(lower4) + (171644781/100000000000000 : ℝ)*(upper5) + (1165314060690779/50000000000000 : ℝ)*(major0) + (1165314060690779/50000000000000 : ℝ)*(major1) + (1165314060690779/50000000000000 : ℝ)*(major2) + (6307045911/100000000000000 : ℝ)*(sp2) + (171485269/10000000000000 : ℝ)*(sp3) + (1653019842560731/50000000000000 : ℝ)*(sp4) + (33059772368761/1000000000000 : ℝ)*(sp5) + (3306036070232571/100000000000000 : ℝ)*(sp6) + (344124305382813/25000000000000 : ℝ)*(sp7) + (2692157019/100000000000000 : ℝ)*(sp12) + (65140402381/100000000000000 : ℝ)*(sp13) + (688249468191971/50000000000000 : ℝ)*(f.failure) + (1653021188639241/50000000000000 : ℝ)*(f.sum) + (15091928450171/7185000000000000000000000000 : ℝ)*base66 + (211839541174576039/71850000000000000000000000000000 : ℝ)*base68 + (689227633554223961/71850000000000000000000000000000 : ℝ)*base69 + (501375462524623961/71850000000000000000000000000000 : ℝ)*base71 + (29092534779493/3592500000000000000000000000 : ℝ)*base74 + (396625868006023961/71850000000000000000000000000000 : ℝ)*base75 + (180005301569023961/71850000000000000000000000000000 : ℝ)*base77 + (303403502399326039/71850000000000000000000000000000 : ℝ)*base80 + (3144412543063/3592500000000000000000000000 : ℝ)*base82 + (1/100000000000000 : ℝ)*base84 + (1/100000000000000 : ℝ)*base86 + (107077/100000000000000000000 : ℝ)*base90 + (107077/100000000000000000000 : ℝ)*base92 + (107077/100000000000000000000 : ℝ)*base94 + hcertificate_margin
  ·
    have hcertificate_margin : (58979/100000 : ℝ) ≤ (3531517815717653488851403825467/5987500000000000000000000000000 : ℝ) := by norm_num
    linear_combination (4119941/50000000000000 : ℝ)*(lower0) + (20743181/100000000000000 : ℝ)*(upper2) + (8080503/100000000000000 : ℝ)*(lower5) + (602990853464771/25000000000000 : ℝ)*(major0) + (602990853464771/25000000000000 : ℝ)*(major1) + (602990853464771/25000000000000 : ℝ)*(major2) + (67594560262321/2000000000000 : ℝ)*(sp0) + (422465213751413/12500000000000 : ℝ)*(sp1) + (422465862214389/12500000000000 : ℝ)*(sp2) + (71226829666511/5000000000000 : ℝ)*(sp3) + (70531187/2500000000000 : ℝ)*(sp6) + (6311929/50000000000000 : ℝ)*(sp7) + (8008951289/100000000000000 : ℝ)*(sp9) + (852923271/50000000000000 : ℝ)*(sp12) + (1424536605954077/100000000000000 : ℝ)*(f.failure) + (3379729718962593/100000000000000 : ℝ)*(f.sum) + (19353973455119/3592500000000000000000000000 : ℝ)*base66 + (1902733229496511/35925000000000000000000000000000 : ℝ)*base68 + (139098311877246511/35925000000000000000000000000000 : ℝ)*base70 + (411518647742496511/35925000000000000000000000000000 : ℝ)*base72 + (17082292464959/3592500000000000000000000000 : ℝ)*base74 + (372486718808196511/35925000000000000000000000000000 : ℝ)*base76 + (97028823746646511/35925000000000000000000000000000 : ℝ)*base78 + (122148713587896511/35925000000000000000000000000000 : ℝ)*base80 + (20069804687459/3592500000000000000000000000 : ℝ)*base82 + (1/100000000000000 : ℝ)*base84 + (1/100000000000000 : ℝ)*base88 + (348101/200000000000000000000 : ℝ)*base89 + (348101/200000000000000000000 : ℝ)*base91 + (348101/200000000000000000000 : ℝ)*base93 + (1/100000000000000 : ℝ)*base95 + hcertificate_margin
  ·
    have hcertificate_margin : (40539/50000 : ℝ) ≤ (485471214934964689658153169/598750000000000000000000000 : ℝ) := by norm_num
    linear_combination (13167163/50000000000000 : ℝ)*(upper0) + (136604893/100000000000000 : ℝ)*(lower3) + (35164063/50000000000000 : ℝ)*(lower5) + (162258381404739/6250000000000 : ℝ)*(major0) + (162258381404739/6250000000000 : ℝ)*(major1) + (162258381404739/6250000000000 : ℝ)*(major2) + (5486013/2500000000000 : ℝ)*(sp0) + (29702550331/25000000000000 : ℝ)*(sp1) + (18813449383/100000000000000 : ℝ)*(sp3) + (1815963422475147/50000000000000 : ℝ)*(sp8) + (226988267676527/6250000000000 : ℝ)*(sp9) + (907982773256439/25000000000000 : ℝ)*(sp10) + (1533291369322159/100000000000000 : ℝ)*(sp11) + (2014317471/50000000000000 : ℝ)*(sp12) + (766655091385771/50000000000000 : ℝ)*(f.failure) + (907982773256439/25000000000000 : ℝ)*(f.sum) + (1798222294381/2395000000000000000000000000 : ℝ)*base66 + (5463462796744133/2993750000000000000000000000000 : ℝ)*base68 + (17066308743312883/2993750000000000000000000000000 : ℝ)*base70 + (704830036900383/2993750000000000000000000000000 : ℝ)*base72 + (8353520681973/1197500000000000000000000000 : ℝ)*base74 + (293194328924617/2993750000000000000000000000000 : ℝ)*base75 + (907344274724617/2993750000000000000000000000000 : ℝ)*base77 + (7569841437843367/2993750000000000000000000000000 : ℝ)*base79 + (10366404326021/2395000000000000000000000000 : ℝ)*base82 + (352323/100000000000000000000 : ℝ)*base89 + (352323/100000000000000000000 : ℝ)*base91 + (352323/100000000000000000000 : ℝ)*base93 + hcertificate_margin
  ·
    have hcertificate_margin : (-2702/3125 : ℝ) ≤ (-5176877786792239162354696484163/5987500000000000000000000000000 : ℝ) := by norm_num
    linear_combination (94209253/100000000000000 : ℝ)*(lower1) + (117174533/100000000000000 : ℝ)*(lower2) + (26808057/100000000000000 : ℝ)*(upper5) + (659254017990257/25000000000000 : ℝ)*(major0) + (659254017990257/25000000000000 : ℝ)*(major1) + (659254017990257/25000000000000 : ℝ)*(major2) + (1710862939/100000000000000 : ℝ)*(sp0) + (105253099169/100000000000000 : ℝ)*(sp5) + (2469882953/6250000000000 : ℝ)*(sp7) + (192665591/5000000000000 : ℝ)*(sp8) + (3745391454930193/100000000000000 : ℝ)*(sp12) + (1872645883002891/50000000000000 : ℝ)*(sp13) + (74907940382099/2000000000000 : ℝ)*(sp14) + (77870804074727/5000000000000 : ℝ)*(sp15) + (389363899905447/25000000000000 : ℝ)*(f.failure) + (74907940382099/2000000000000 : ℝ)*(f.sum) + (19821857472269/7185000000000000000000000000 : ℝ)*base65 + (3458446219030837/35925000000000000000000000000000 : ℝ)*base68 + (14035646130055837/35925000000000000000000000000000 : ℝ)*base70 + (98659081008844163/35925000000000000000000000000000 : ℝ)*base71 + (20485498932601/7185000000000000000000000000 : ℝ)*base74 + (30393731647819163/35925000000000000000000000000000 : ℝ)*base75 + (312941428908169163/35925000000000000000000000000000 : ℝ)*base77 + (354405903036019163/35925000000000000000000000000000 : ℝ)*base79 + (4648036447967/898125000000000000000000000 : ℝ)*base82 + (1/50000000000000 : ℝ)*base83 + (1/100000000000000 : ℝ)*base85 + (53089/50000000000000000000 : ℝ)*base90 + (53089/50000000000000000000 : ℝ)*base92 + (53089/50000000000000000000 : ℝ)*base94 + hcertificate_margin
theorem rectangle_w1586_box (p A d : ℝ) (hA : A ≤ 3) (hpa : (4667/1024 : ℝ) ≤ p) (hpb : p ≤ (4669/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (3386313/2000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (15483/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (2793/25000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(31929/50000 : ℝ) ≤ X j i ∧ X j i ≤ -(58979/100000 : ℝ) else (40539/50000 : ℝ) ≤ X j i ∧ X j i ≤ (2702/3125 : ℝ) := by
  exact frame_box_of_interval_base (base_rectangle_w1586_box p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
theorem rectangle_block_w1586_b2 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4667/1024 : ℝ) ≤ p) (hpb : p ≤ (4669/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (3386313/2000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (15483/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (2793/25000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(31929/50000 : ℝ) ≤ X j i ∧ X j i ≤ -(58979/100000 : ℝ) else (40539/50000 : ℝ) ≤ X j i ∧ X j i ≤ (2702/3125 : ℝ) := by
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have h0 := rectangle_w1586_box p A d hA hpa hpb X hX hsign hratio hlower
  exact h0
end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem solution (p A d : ℝ) (hA : A ≤ 3) (hpa : (4667/1024 : ℝ) ≤ p) (hpb : p ≤ (4669/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (3386313/2000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (15483/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (2793/25000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(31929/50000 : ℝ) ≤ X j i ∧ X j i ≤ -(58979/100000 : ℝ) else (40539/50000 : ℝ) ≤ X j i ∧ X j i ≤ (2702/3125 : ℝ) := by
  exact HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1586_b2 p A d hA hpa hpb X hX hsign hratio hlower

#print axioms solution
