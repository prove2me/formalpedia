-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1386_b1
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T21:24:20.606418+00:00
-- url     : https://prove2.me/submissions/a2cc7e8b-4d98-47f3-a54c-2b1f0d86932b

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
theorem support_rectangle_w1386_s3_0 (p : ℝ) (hpa : (4345/1024 : ℝ) ≤ p) (hpb : p ≤ (2173/512 : ℝ)) (x : Fin 3 → ℝ) :
    (-1002600193/5000000000 : ℝ)*x 0 + (677734047/1250000000 : ℝ)*x 1 + (5235321079/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1002600193/5000000000 : ℝ)^2173 ≤ (488775323523/4000000000000 : ℝ)^1661 := by
    have hnat : (1002600193 : ℕ)^2173*4000000000000^1661 ≤ 488775323523^1661*5000000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1002600193 5000000000 488775323523 4000000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (677734047/1250000000 : ℝ)^2173 ≤ (22447673346349/50000000000000 : ℝ)^1661 := by
    have hnat : (677734047 : ℕ)^2173*50000000000000^1661 ≤ 22447673346349^1661*1250000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      677734047 1250000000 22447673346349 50000000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5235321079/10000000000 : ℝ)^2173 ≤ (4288527020231/10000000000000 : ℝ)^1661 := by
    have hnat : (5235321079 : ℕ)^2173*10000000000000^1661 ≤ 4288527020231^1661*10000000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5235321079 10000000000 4288527020231 10000000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2173/512 : ℝ)) 2173 1661 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1002600193/5000000000 : ℝ), (677734047/1250000000 : ℝ), (5235321079/10000000000 : ℝ)] ![(488775323523/4000000000000 : ℝ), (22447673346349/50000000000000 : ℝ), (4288527020231/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1002600193/5000000000 : ℝ)|^2173 ≤ (488775323523/4000000000000 : ℝ)^1661
        have hw : |(-1002600193/5000000000 : ℝ)|=(1002600193/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(677734047/1250000000 : ℝ)|^2173 ≤ (22447673346349/50000000000000 : ℝ)^1661
        have hw : |(677734047/1250000000 : ℝ)|=(677734047/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5235321079/10000000000 : ℝ)|^2173 ≤ (4288527020231/10000000000000 : ℝ)^1661
        have hw : |(5235321079/10000000000 : ℝ)|=(5235321079/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1386_s3_1 (p : ℝ) (hpa : (4345/1024 : ℝ) ≤ p) (hpb : p ≤ (2173/512 : ℝ)) (x : Fin 3 → ℝ) :
    (2675564787/5000000000 : ℝ)*x 0 + (-1050221423/5000000000 : ℝ)*x 1 + (5235321329/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2675564787/5000000000 : ℝ)^2173 ≤ (44130547334183/100000000000000 : ℝ)^1661 := by
    have hnat : (2675564787 : ℕ)^2173*100000000000000^1661 ≤ 44130547334183^1661*5000000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2675564787 5000000000 44130547334183 100000000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1050221423/5000000000 : ℝ)^2173 ≤ (3246044943683/25000000000000 : ℝ)^1661 := by
    have hnat : (1050221423 : ℕ)^2173*25000000000000^1661 ≤ 3246044943683^1661*5000000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1050221423 5000000000 3246044943683 25000000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5235321329/10000000000 : ℝ)^2173 ≤ (42885272881447/100000000000000 : ℝ)^1661 := by
    have hnat : (5235321329 : ℕ)^2173*100000000000000^1661 ≤ 42885272881447^1661*10000000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5235321329 10000000000 42885272881447 100000000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2173/512 : ℝ)) 2173 1661 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2675564787/5000000000 : ℝ), (-1050221423/5000000000 : ℝ), (5235321329/10000000000 : ℝ)] ![(44130547334183/100000000000000 : ℝ), (3246044943683/25000000000000 : ℝ), (42885272881447/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2675564787/5000000000 : ℝ)|^2173 ≤ (44130547334183/100000000000000 : ℝ)^1661
        have hw : |(2675564787/5000000000 : ℝ)|=(2675564787/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1050221423/5000000000 : ℝ)|^2173 ≤ (3246044943683/25000000000000 : ℝ)^1661
        have hw : |(-1050221423/5000000000 : ℝ)|=(1050221423/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5235321329/10000000000 : ℝ)|^2173 ≤ (42885272881447/100000000000000 : ℝ)^1661
        have hw : |(5235321329/10000000000 : ℝ)|=(5235321329/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1386_s3_2 (p : ℝ) (hpa : (4345/1024 : ℝ) ≤ p) (hpb : p ≤ (2173/512 : ℝ)) (x : Fin 3 → ℝ) :
    (2675564791/5000000000 : ℝ)*x 0 + (2617660677/5000000000 : ℝ)*x 1 + (-2100442801/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2675564791/5000000000 : ℝ)^2173 ≤ (8826109484099/20000000000000 : ℝ)^1661 := by
    have hnat : (2675564791 : ℕ)^2173*20000000000000^1661 ≤ 8826109484099^1661*5000000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2675564791 5000000000 8826109484099 20000000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2617660677/5000000000 : ℝ)^2173 ≤ (42885273149361/100000000000000 : ℝ)^1661 := by
    have hnat : (2617660677 : ℕ)^2173*100000000000000^1661 ≤ 42885273149361^1661*5000000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2617660677 5000000000 42885273149361 100000000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2100442801/10000000000 : ℝ)^2173 ≤ (12984179410811/100000000000000 : ℝ)^1661 := by
    have hnat : (2100442801 : ℕ)^2173*100000000000000^1661 ≤ 12984179410811^1661*10000000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2100442801 10000000000 12984179410811 100000000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2173/512 : ℝ)) 2173 1661 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2675564791/5000000000 : ℝ), (2617660677/5000000000 : ℝ), (-2100442801/10000000000 : ℝ)] ![(8826109484099/20000000000000 : ℝ), (42885273149361/100000000000000 : ℝ), (12984179410811/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2675564791/5000000000 : ℝ)|^2173 ≤ (8826109484099/20000000000000 : ℝ)^1661
        have hw : |(2675564791/5000000000 : ℝ)|=(2675564791/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2617660677/5000000000 : ℝ)|^2173 ≤ (42885273149361/100000000000000 : ℝ)^1661
        have hw : |(2617660677/5000000000 : ℝ)|=(2617660677/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2100442801/10000000000 : ℝ)|^2173 ≤ (12984179410811/100000000000000 : ℝ)^1661
        have hw : |(-2100442801/10000000000 : ℝ)|=(2100442801/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1386_s3_3 (p : ℝ) (hpa : (4345/1024 : ℝ) ≤ p) (hpb : p ≤ (2173/512 : ℝ)) (x : Fin 3 → ℝ) :
    (4314417493/10000000000 : ℝ)*x 0 + (4119994601/10000000000 : ℝ)*x 1 + (4517216243/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4314417493/10000000000 : ℝ)^2173 ≤ (33295660976631/100000000000000 : ℝ)^1661 := by
    have hnat : (4314417493 : ℕ)^2173*100000000000000^1661 ≤ 33295660976631^1661*10000000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4314417493 10000000000 33295660976631 100000000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4119994601/10000000000 : ℝ)^2173 ≤ (31346516977011/100000000000000 : ℝ)^1661 := by
    have hnat : (4119994601 : ℕ)^2173*100000000000000^1661 ≤ 31346516977011^1661*10000000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4119994601 10000000000 31346516977011 100000000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4517216243/10000000000 : ℝ)^2173 ≤ (35357822029887/100000000000000 : ℝ)^1661 := by
    have hnat : (4517216243 : ℕ)^2173*100000000000000^1661 ≤ 35357822029887^1661*10000000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4517216243 10000000000 35357822029887 100000000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2173/512 : ℝ)) 2173 1661 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4314417493/10000000000 : ℝ), (4119994601/10000000000 : ℝ), (4517216243/10000000000 : ℝ)] ![(33295660976631/100000000000000 : ℝ), (31346516977011/100000000000000 : ℝ), (35357822029887/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4314417493/10000000000 : ℝ)|^2173 ≤ (33295660976631/100000000000000 : ℝ)^1661
        have hw : |(4314417493/10000000000 : ℝ)|=(4314417493/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4119994601/10000000000 : ℝ)|^2173 ≤ (31346516977011/100000000000000 : ℝ)^1661
        have hw : |(4119994601/10000000000 : ℝ)|=(4119994601/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4517216243/10000000000 : ℝ)|^2173 ≤ (35357822029887/100000000000000 : ℝ)^1661
        have hw : |(4517216243/10000000000 : ℝ)|=(4517216243/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1386_s3_4 (p : ℝ) (hpa : (4345/1024 : ℝ) ≤ p) (hpb : p ≤ (2173/512 : ℝ)) (x : Fin 3 → ℝ) :
    (-250652207/1250000000 : ℝ)*x 0 + (5236080471/10000000000 : ℝ)*x 1 + (5421108393/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (250652207/1250000000 : ℝ)^2173 ≤ (12219520769233/100000000000000 : ℝ)^1661 := by
    have hnat : (250652207 : ℕ)^2173*100000000000000^1661 ≤ 12219520769233^1661*1250000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      250652207 1250000000 12219520769233 100000000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5236080471/10000000000 : ℝ)^2173 ≤ (4289340844523/10000000000000 : ℝ)^1661 := by
    have hnat : (5236080471 : ℕ)^2173*10000000000000^1661 ≤ 4289340844523^1661*10000000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5236080471 10000000000 4289340844523 10000000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5421108393/10000000000 : ℝ)^2173 ≤ (5610883846321/12500000000000 : ℝ)^1661 := by
    have hnat : (5421108393 : ℕ)^2173*12500000000000^1661 ≤ 5610883846321^1661*10000000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5421108393 10000000000 5610883846321 12500000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2173/512 : ℝ)) 2173 1661 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-250652207/1250000000 : ℝ), (5236080471/10000000000 : ℝ), (5421108393/10000000000 : ℝ)] ![(12219520769233/100000000000000 : ℝ), (4289340844523/10000000000000 : ℝ), (5610883846321/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-250652207/1250000000 : ℝ)|^2173 ≤ (12219520769233/100000000000000 : ℝ)^1661
        have hw : |(-250652207/1250000000 : ℝ)|=(250652207/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5236080471/10000000000 : ℝ)|^2173 ≤ (4289340844523/10000000000000 : ℝ)^1661
        have hw : |(5236080471/10000000000 : ℝ)|=(5236080471/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5421108393/10000000000 : ℝ)|^2173 ≤ (5610883846321/12500000000000 : ℝ)^1661
        have hw : |(5421108393/10000000000 : ℝ)|=(5421108393/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1386_s3_5 (p : ℝ) (hpa : (4345/1024 : ℝ) ≤ p) (hpb : p ≤ (2173/512 : ℝ)) (x : Fin 3 → ℝ) :
    (2651421873/5000000000 : ℝ)*x 0 + (-1914655767/10000000000 : ℝ)*x 1 + (216844337/400000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2651421873/5000000000 : ℝ)^2173 ≤ (43610314269843/100000000000000 : ℝ)^1661 := by
    have hnat : (2651421873 : ℕ)^2173*100000000000000^1661 ≤ 43610314269843^1661*5000000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2651421873 5000000000 43610314269843 100000000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1914655767/10000000000 : ℝ)^2173 ≤ (11502614590501/100000000000000 : ℝ)^1661 := by
    have hnat : (1914655767 : ℕ)^2173*100000000000000^1661 ≤ 11502614590501^1661*10000000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1914655767 10000000000 11502614590501 100000000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (216844337/400000000 : ℝ)^2173 ≤ (11221767779301/25000000000000 : ℝ)^1661 := by
    have hnat : (216844337 : ℕ)^2173*25000000000000^1661 ≤ 11221767779301^1661*400000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      216844337 400000000 11221767779301 25000000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2173/512 : ℝ)) 2173 1661 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2651421873/5000000000 : ℝ), (-1914655767/10000000000 : ℝ), (216844337/400000000 : ℝ)] ![(43610314269843/100000000000000 : ℝ), (11502614590501/100000000000000 : ℝ), (11221767779301/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2651421873/5000000000 : ℝ)|^2173 ≤ (43610314269843/100000000000000 : ℝ)^1661
        have hw : |(2651421873/5000000000 : ℝ)|=(2651421873/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1914655767/10000000000 : ℝ)|^2173 ≤ (11502614590501/100000000000000 : ℝ)^1661
        have hw : |(-1914655767/10000000000 : ℝ)|=(1914655767/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(216844337/400000000 : ℝ)|^2173 ≤ (11221767779301/25000000000000 : ℝ)^1661
        have hw : |(216844337/400000000 : ℝ)|=(216844337/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1386_s3_6 (p : ℝ) (hpa : (4345/1024 : ℝ) ≤ p) (hpb : p ≤ (2173/512 : ℝ)) (x : Fin 3 → ℝ) :
    (5302843931/10000000000 : ℝ)*x 0 + (338819269/625000000 : ℝ)*x 1 + (-1914655681/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5302843931/10000000000 : ℝ)^2173 ≤ (10902579065063/25000000000000 : ℝ)^1661 := by
    have hnat : (5302843931 : ℕ)^2173*25000000000000^1661 ≤ 10902579065063^1661*10000000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5302843931 10000000000 10902579065063 25000000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (338819269/625000000 : ℝ)^2173 ≤ (5610883725811/12500000000000 : ℝ)^1661 := by
    have hnat : (338819269 : ℕ)^2173*12500000000000^1661 ≤ 5610883725811^1661*625000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      338819269 625000000 5610883725811 12500000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1914655681/10000000000 : ℝ)^2173 ≤ (11502613914583/100000000000000 : ℝ)^1661 := by
    have hnat : (1914655681 : ℕ)^2173*100000000000000^1661 ≤ 11502613914583^1661*10000000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1914655681 10000000000 11502613914583 100000000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2173/512 : ℝ)) 2173 1661 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5302843931/10000000000 : ℝ), (338819269/625000000 : ℝ), (-1914655681/10000000000 : ℝ)] ![(10902579065063/25000000000000 : ℝ), (5610883725811/12500000000000 : ℝ), (11502613914583/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5302843931/10000000000 : ℝ)|^2173 ≤ (10902579065063/25000000000000 : ℝ)^1661
        have hw : |(5302843931/10000000000 : ℝ)|=(5302843931/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(338819269/625000000 : ℝ)|^2173 ≤ (5610883725811/12500000000000 : ℝ)^1661
        have hw : |(338819269/625000000 : ℝ)|=(338819269/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1914655681/10000000000 : ℝ)|^2173 ≤ (11502613914583/100000000000000 : ℝ)^1661
        have hw : |(-1914655681/10000000000 : ℝ)|=(1914655681/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1386_s3_7 (p : ℝ) (hpa : (4345/1024 : ℝ) ≤ p) (hpb : p ≤ (2173/512 : ℝ)) (x : Fin 3 → ℝ) :
    (2157226911/5000000000 : ℝ)*x 0 + (4515600109/10000000000 : ℝ)*x 1 + (2060810103/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2157226911/5000000000 : ℝ)^2173 ≤ (8324006939987/25000000000000 : ℝ)^1661 := by
    have hnat : (2157226911 : ℕ)^2173*25000000000000^1661 ≤ 8324006939987^1661*5000000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2157226911 5000000000 8324006939987 25000000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4515600109/10000000000 : ℝ)^2173 ≤ (3534127354891/10000000000000 : ℝ)^1661 := by
    have hnat : (4515600109 : ℕ)^2173*10000000000000^1661 ≤ 3534127354891^1661*10000000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4515600109 10000000000 3534127354891 10000000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2060810103/5000000000 : ℝ)^2173 ≤ (6272539735603/20000000000000 : ℝ)^1661 := by
    have hnat : (2060810103 : ℕ)^2173*20000000000000^1661 ≤ 6272539735603^1661*5000000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2060810103 5000000000 6272539735603 20000000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2173/512 : ℝ)) 2173 1661 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2157226911/5000000000 : ℝ), (4515600109/10000000000 : ℝ), (2060810103/5000000000 : ℝ)] ![(8324006939987/25000000000000 : ℝ), (3534127354891/10000000000000 : ℝ), (6272539735603/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2157226911/5000000000 : ℝ)|^2173 ≤ (8324006939987/25000000000000 : ℝ)^1661
        have hw : |(2157226911/5000000000 : ℝ)|=(2157226911/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4515600109/10000000000 : ℝ)|^2173 ≤ (3534127354891/10000000000000 : ℝ)^1661
        have hw : |(4515600109/10000000000 : ℝ)|=(4515600109/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2060810103/5000000000 : ℝ)|^2173 ≤ (6272539735603/20000000000000 : ℝ)^1661
        have hw : |(2060810103/5000000000 : ℝ)|=(2060810103/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1386_s3 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4345/1024 : ℝ) ≤ p) (hpb : p ≤ (2173/512 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (156464961/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (797/5000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (5063/50000 : ℝ)*pair X i i ≤ pair X i h) :
    (689/6250 : ℝ)*pair X 0 0 ≤ pair X 0 1 ∧ pair X 0 1 ≤ (14973/100000 : ℝ)*pair X 0 0 := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (797/5000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (5063/50000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (797/5000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (5063/50000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (797/5000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (5063/50000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (797/5000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (5063/50000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (797/5000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (5063/50000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (797/5000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (5063/50000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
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
  have hpowlo : (5063/50000 : ℝ) ^ (4345/1024 : ℝ) ≤ (6024346418236301/100000000000000000000 : ℝ) := by
    have hpowers : (5063/50000 : ℝ)^4345 ≤ (6024346418236301/100000000000000000000 : ℝ)^1024 := by
      have hnat : (5063 : ℕ)^4345*100000000000000000000^1024 ≤ 6024346418236301^1024*50000^4345 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        5063 50000 6024346418236301 100000000000000000000 4345 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (5063/50000 : ℝ)) (X := (6024346418236301/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 4345 1024 (by norm_num) hpowers
    exact h
  have hpowhi : (797/5000 : ℝ) ^ (4345/1024 : ℝ) ≤ (20653663255832049/50000000000000000000 : ℝ) := by
    have hpowers : (797/5000 : ℝ)^4345 ≤ (20653663255832049/50000000000000000000 : ℝ)^1024 := by
      have hnat : (797 : ℕ)^4345*50000000000000000000^1024 ≤ 20653663255832049^1024*5000^4345 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        797 5000 20653663255832049 50000000000000000000 4345 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (797/5000 : ℝ)) (X := (20653663255832049/50000000000000000000 : ℝ)) (by norm_num) (by norm_num) 4345 1024 (by norm_num) hpowers
    exact h
  have hcorner00 : (50006024346418236301/50000000000000000000 : ℝ) ≤ (10000283942310689/10000000000000000 : ℝ) ^ (4345/1024 : ℝ) := by
    have hpowers : (50006024346418236301/50000000000000000000 : ℝ)^1024 ≤ (10000283942310689/10000000000000000 : ℝ)^4345 := by
      have hnat : (50006024346418236301 : ℕ)^1024*10000000000000000^4345 ≤ 10000283942310689^4345*50000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50006024346418236301 50000000000000000000 10000283942310689 10000000000000000 1024 4345 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10000283942310689/10000000000000000 : ℝ)) (X := (50006024346418236301/50000000000000000000 : ℝ)) (by norm_num) 4345 1024 (by norm_num) hpowers
    exact h
  have hcorner10 : (100047331672929900399/100000000000000000000 : ℝ) ≤ (10001115278906429/10000000000000000 : ℝ) ^ (4345/1024 : ℝ) := by
    have hpowers : (100047331672929900399/100000000000000000000 : ℝ)^1024 ≤ (10001115278906429/10000000000000000 : ℝ)^4345 := by
      have hnat : (100047331672929900399 : ℕ)^1024*10000000000000000^4345 ≤ 10001115278906429^4345*100000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        100047331672929900399 100000000000000000000 10001115278906429 10000000000000000 1024 4345 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10001115278906429/10000000000000000 : ℝ)) (X := (100047331672929900399/100000000000000000000 : ℝ)) (by norm_num) 4345 1024 (by norm_num) hpowers
    exact h
  have hcorner11 : (25020653663255832049/25000000000000000000 : ℝ) ≤ (10001946615502169/10000000000000000 : ℝ) ^ (4345/1024 : ℝ) := by
    have hpowers : (25020653663255832049/25000000000000000000 : ℝ)^1024 ≤ (10001946615502169/10000000000000000 : ℝ)^4345 := by
      have hnat : (25020653663255832049 : ℕ)^1024*10000000000000000^4345 ≤ 10001946615502169^4345*25000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        25020653663255832049 25000000000000000000 10001946615502169 10000000000000000 1024 4345 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10001946615502169/10000000000000000 : ℝ)) (X := (25020653663255832049/25000000000000000000 : ℝ)) (by norm_num) 4345 1024 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(6024346418236301/100000000000000000000 : ℝ) ≤ ((3229156367325412187/3230000000000000000 : ℝ)+2*(4618536643/3230000000000 : ℝ)*(5063/50000 : ℝ))^(4345/1024 : ℝ) := by
    rw [show (3229156367325412187/3230000000000000000 : ℝ)+2*(4618536643/3230000000000 : ℝ)*(5063/50000 : ℝ)=(10000283942310689/10000000000000000 : ℝ) by norm_num, show 1+2*(6024346418236301/100000000000000000000 : ℝ)=(50006024346418236301/50000000000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(20653663255832049/50000000000000000000 : ℝ)+(6024346418236301/100000000000000000000 : ℝ) ≤ ((3229156367325412187/3230000000000000000 : ℝ)+(4618536643/3230000000000 : ℝ)*((797/5000 : ℝ)+(5063/50000 : ℝ)))^(4345/1024 : ℝ) := by
    rw [show (3229156367325412187/3230000000000000000 : ℝ)+(4618536643/3230000000000 : ℝ)*((797/5000 : ℝ)+(5063/50000 : ℝ))=(10001115278906429/10000000000000000 : ℝ) by norm_num, show 1+(20653663255832049/50000000000000000000 : ℝ)+(6024346418236301/100000000000000000000 : ℝ)=(100047331672929900399/100000000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(20653663255832049/50000000000000000000 : ℝ) ≤ ((3229156367325412187/3230000000000000000 : ℝ)+2*(4618536643/3230000000000 : ℝ)*(797/5000 : ℝ))^(4345/1024 : ℝ) := by
    rw [show (3229156367325412187/3230000000000000000 : ℝ)+2*(4618536643/3230000000000 : ℝ)*(797/5000 : ℝ)=(10001946615502169/10000000000000000 : ℝ) by norm_num, show 1+2*(20653663255832049/50000000000000000000 : ℝ)=(25020653663255832049/25000000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (3229156367325412187/3230000000000000000 : ℝ)*(X 1 0+X 2 0)+(4618536643/3230000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4345/1024 : ℝ)) (lo := (5063/50000 : ℝ)) (hi := (797/5000 : ℝ)) (c := (3229156367325412187/3230000000000000000 : ℝ)) (alpha := (4618536643/3230000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (3229156367325412187/3230000000000000000 : ℝ)*(X 0 1+X 2 1)+(4618536643/3230000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4345/1024 : ℝ)) (lo := (5063/50000 : ℝ)) (hi := (797/5000 : ℝ)) (c := (3229156367325412187/3230000000000000000 : ℝ)) (alpha := (4618536643/3230000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (3229156367325412187/3230000000000000000 : ℝ)*(X 0 2+X 1 2)+(4618536643/3230000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4345/1024 : ℝ)) (lo := (5063/50000 : ℝ)) (hi := (797/5000 : ℝ)) (c := (3229156367325412187/3230000000000000000 : ℝ)) (alpha := (4618536643/3230000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-1002600193/5000000000 : ℝ)*X 0 0+(677734047/1250000000 : ℝ)*X 0 1+(5235321079/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1386_s3_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((2675564787/5000000000 : ℝ)*X 1 0+(-1050221423/5000000000 : ℝ)*X 1 1+(5235321329/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1386_s3_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((2675564791/5000000000 : ℝ)*X 2 0+(2617660677/5000000000 : ℝ)*X 2 1+(-2100442801/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1386_s3_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((4314417493/10000000000 : ℝ)*X 0 0+(4119994601/10000000000 : ℝ)*X 0 1+(4517216243/10000000000 : ℝ)*X 0 2+(4314417493/10000000000 : ℝ)*X 1 0+(4119994601/10000000000 : ℝ)*X 1 1+(4517216243/10000000000 : ℝ)*X 1 2+(4314417493/10000000000 : ℝ)*X 2 0+(4119994601/10000000000 : ℝ)*X 2 1+(4517216243/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1386_s3_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-250652207/1250000000 : ℝ)*X 0 0+(5236080471/10000000000 : ℝ)*X 0 1+(5421108393/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1386_s3_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((2651421873/5000000000 : ℝ)*X 1 0+(-1914655767/10000000000 : ℝ)*X 1 1+(216844337/400000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1386_s3_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((5302843931/10000000000 : ℝ)*X 2 0+(338819269/625000000 : ℝ)*X 2 1+(-1914655681/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1386_s3_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((2157226911/5000000000 : ℝ)*X 0 0+(4515600109/10000000000 : ℝ)*X 0 1+(2060810103/5000000000 : ℝ)*X 0 2+(2157226911/5000000000 : ℝ)*X 1 0+(4515600109/10000000000 : ℝ)*X 1 1+(2060810103/5000000000 : ℝ)*X 1 2+(2157226911/5000000000 : ℝ)*X 2 0+(4515600109/10000000000 : ℝ)*X 2 1+(2060810103/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1386_s3_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  simp only [pair0,Pi.add_apply]
  constructor
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (395650421888600467658644827/80750000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (39451103/6250000000000 : ℝ)*(base19) + (50015061/12500000000000 : ℝ)*(base23) + (1037347/781250000000 : ℝ)*(lower2) + (64341667/50000000000000 : ℝ)*(upper3) + (2414469/50000000000000 : ℝ)*(lower4) + (1969495275944907/50000000000000 : ℝ)*(major0) + (1969495275944907/50000000000000 : ℝ)*(major1) + (1969495275944907/50000000000000 : ℝ)*(major2) + (5360473950869689/100000000000000 : ℝ)*(sp0) + (26802448973059/500000000000 : ℝ)*(sp1) + (33503062660681/625000000000 : ℝ)*(sp2) + (1258743514022807/50000000000000 : ℝ)*(sp3) + (16474959759/100000000000000 : ℝ)*(sp4) + (3486581373/100000000000000 : ℝ)*(sp7) + (2517490514626987/100000000000000 : ℝ)*(f.failure) + (670061303228681/12500000000000 : ℝ)*(f.sum) + (887518965273/161500000000000000000000000 : ℝ)*base66 + (526522025203381609/161500000000000000000000000000000 : ℝ)*base67 + (1082257888537618391/161500000000000000000000000000000 : ℝ)*base70 + (650438179162618391/161500000000000000000000000000000 : ℝ)*base72 + (327396640529/323000000000000000000000000 : ℝ)*base74 + (2496844541380618391/161500000000000000000000000000000 : ℝ)*base76 + (1360385155357381609/161500000000000000000000000000000 : ℝ)*base77 + (232778992147118391/161500000000000000000000000000000 : ℝ)*base80 + (276603399759/80750000000000000000000000 : ℝ)*base82 + (50502507/10000000000000000000000 : ℝ)*base89 + (50502507/10000000000000000000000 : ℝ)*base91 + (50502507/10000000000000000000000 : ℝ)*base93 + hcertificate_margin
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (695675351979445800702622389/80750000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (711205861/50000000000000 : ℝ)*(base19) + (351640301/20000000000000 : ℝ)*(base23) + (204082839/100000000000000 : ℝ)*(upper3) + (50627179/100000000000000 : ℝ)*(lower4) + (22945011/12500000000000 : ℝ)*(upper5) + (1985697747111017/50000000000000 : ℝ)*(major0) + (1985697747111017/50000000000000 : ℝ)*(major1) + (1985697747111017/50000000000000 : ℝ)*(major2) + (25002745747/100000000000000 : ℝ)*(sp1) + (30688174923/100000000000000 : ℝ)*(sp2) + (5404589516265021/100000000000000 : ℝ)*(sp4) + (168892596597111/3125000000000 : ℝ)*(sp5) + (5404557069888593/100000000000000 : ℝ)*(sp6) + (634550296251637/25000000000000 : ℝ)*(sp7) + (634550296251637/25000000000000 : ℝ)*(f.failure) + (5404589516265021/100000000000000 : ℝ)*(f.sum) + (27555670229/80750000000000000000000000 : ℝ)*base66 + (1766783596290264179/161500000000000000000000000000000 : ℝ)*base67 + (2776011386133264179/161500000000000000000000000000000 : ℝ)*base69 + (1256831292705764179/161500000000000000000000000000000 : ℝ)*base71 + (214700747977/161500000000000000000000000 : ℝ)*base74 + (2742735585368264179/161500000000000000000000000000000 : ℝ)*base75 + (1582890151317264179/161500000000000000000000000000000 : ℝ)*base77 + (762596440925764179/161500000000000000000000000000000 : ℝ)*base79 + (21096492339/40375000000000000000000000 : ℝ)*base82 + (20608843/2500000000000000000000 : ℝ)*base90 + (20608843/2500000000000000000000 : ℝ)*base92 + (20608843/2500000000000000000000 : ℝ)*base94 + hcertificate_margin
theorem rectangle_w1386_s3 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4345/1024 : ℝ) ≤ p) (hpb : p ≤ (2173/512 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (156464961/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (797/5000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (5063/50000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (689/6250 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (14973/100000 : ℝ)*pair X i i := by
  exact frame_interval_of_base (base_rectangle_w1386_s3 p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 40000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle HlawkaSchatten.DiagonalCutoff6
theorem support_rectangle_w1386_s4_0 (p : ℝ) (hpa : (4345/1024 : ℝ) ≤ p) (hpb : p ≤ (2173/512 : ℝ)) (x : Fin 3 → ℝ) :
    (-2006344431/10000000000 : ℝ)*x 0 + (5412308603/10000000000 : ℝ)*x 1 + (5244132563/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2006344431/10000000000 : ℝ)^2173 ≤ (3057126129283/25000000000000 : ℝ)^1661 := by
    have hnat : (2006344431 : ℕ)^2173*25000000000000^1661 ≤ 3057126129283^1661*10000000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2006344431 10000000000 3057126129283 25000000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5412308603/10000000000 : ℝ)^2173 ≤ (44791772093947/100000000000000 : ℝ)^1661 := by
    have hnat : (5412308603 : ℕ)^2173*100000000000000^1661 ≤ 44791772093947^1661*10000000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5412308603 10000000000 44791772093947 100000000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5244132563/10000000000 : ℝ)^2173 ≤ (42979723381201/100000000000000 : ℝ)^1661 := by
    have hnat : (5244132563 : ℕ)^2173*100000000000000^1661 ≤ 42979723381201^1661*10000000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5244132563 10000000000 42979723381201 100000000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2173/512 : ℝ)) 2173 1661 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-2006344431/10000000000 : ℝ), (5412308603/10000000000 : ℝ), (5244132563/10000000000 : ℝ)] ![(3057126129283/25000000000000 : ℝ), (44791772093947/100000000000000 : ℝ), (42979723381201/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-2006344431/10000000000 : ℝ)|^2173 ≤ (3057126129283/25000000000000 : ℝ)^1661
        have hw : |(-2006344431/10000000000 : ℝ)|=(2006344431/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5412308603/10000000000 : ℝ)|^2173 ≤ (44791772093947/100000000000000 : ℝ)^1661
        have hw : |(5412308603/10000000000 : ℝ)|=(5412308603/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5244132563/10000000000 : ℝ)|^2173 ≤ (42979723381201/100000000000000 : ℝ)^1661
        have hw : |(5244132563/10000000000 : ℝ)|=(5244132563/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1386_s4_1 (p : ℝ) (hpa : (4345/1024 : ℝ) ≤ p) (hpb : p ≤ (2173/512 : ℝ)) (x : Fin 3 → ℝ) :
    (668584479/1250000000 : ℝ)*x 0 + (-523007793/2500000000 : ℝ)*x 1 + (1048826613/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (668584479/1250000000 : ℝ)^2173 ≤ (22052037807719/50000000000000 : ℝ)^1661 := by
    have hnat : (668584479 : ℕ)^2173*50000000000000^1661 ≤ 22052037807719^1661*1250000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      668584479 1250000000 22052037807719 50000000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (523007793/2500000000 : ℝ)^2173 ≤ (103329564849/800000000000 : ℝ)^1661 := by
    have hnat : (523007793 : ℕ)^2173*800000000000^1661 ≤ 103329564849^1661*2500000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      523007793 2500000000 103329564849 800000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1048826613/2000000000 : ℝ)^2173 ≤ (21489864381849/50000000000000 : ℝ)^1661 := by
    have hnat : (1048826613 : ℕ)^2173*50000000000000^1661 ≤ 21489864381849^1661*2000000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1048826613 2000000000 21489864381849 50000000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2173/512 : ℝ)) 2173 1661 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(668584479/1250000000 : ℝ), (-523007793/2500000000 : ℝ), (1048826613/2000000000 : ℝ)] ![(22052037807719/50000000000000 : ℝ), (103329564849/800000000000 : ℝ), (21489864381849/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(668584479/1250000000 : ℝ)|^2173 ≤ (22052037807719/50000000000000 : ℝ)^1661
        have hw : |(668584479/1250000000 : ℝ)|=(668584479/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-523007793/2500000000 : ℝ)|^2173 ≤ (103329564849/800000000000 : ℝ)^1661
        have hw : |(-523007793/2500000000 : ℝ)|=(523007793/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1048826613/2000000000 : ℝ)|^2173 ≤ (21489864381849/50000000000000 : ℝ)^1661
        have hw : |(1048826613/2000000000 : ℝ)|=(1048826613/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1386_s4_2 (p : ℝ) (hpa : (4345/1024 : ℝ) ≤ p) (hpb : p ≤ (2173/512 : ℝ)) (x : Fin 3 → ℝ) :
    (334292287/625000000 : ℝ)*x 0 + (2622066221/5000000000 : ℝ)*x 1 + (-261503873/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (334292287/625000000 : ℝ)^2173 ≤ (4410408381397/10000000000000 : ℝ)^1661 := by
    have hnat : (334292287 : ℕ)^2173*10000000000000^1661 ≤ 4410408381397^1661*625000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      334292287 625000000 4410408381397 10000000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2622066221/5000000000 : ℝ)^2173 ≤ (21489861041913/50000000000000 : ℝ)^1661 := by
    have hnat : (2622066221 : ℕ)^2173*50000000000000^1661 ≤ 21489861041913^1661*5000000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2622066221 5000000000 21489861041913 50000000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (261503873/1250000000 : ℝ)^2173 ≤ (12916194087627/100000000000000 : ℝ)^1661 := by
    have hnat : (261503873 : ℕ)^2173*100000000000000^1661 ≤ 12916194087627^1661*1250000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      261503873 1250000000 12916194087627 100000000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2173/512 : ℝ)) 2173 1661 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(334292287/625000000 : ℝ), (2622066221/5000000000 : ℝ), (-261503873/1250000000 : ℝ)] ![(4410408381397/10000000000000 : ℝ), (21489861041913/50000000000000 : ℝ), (12916194087627/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(334292287/625000000 : ℝ)|^2173 ≤ (4410408381397/10000000000000 : ℝ)^1661
        have hw : |(334292287/625000000 : ℝ)|=(334292287/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2622066221/5000000000 : ℝ)|^2173 ≤ (21489861041913/50000000000000 : ℝ)^1661
        have hw : |(2622066221/5000000000 : ℝ)|=(2622066221/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-261503873/1250000000 : ℝ)|^2173 ≤ (12916194087627/100000000000000 : ℝ)^1661
        have hw : |(-261503873/1250000000 : ℝ)|=(261503873/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1386_s4_3 (p : ℝ) (hpa : (4345/1024 : ℝ) ≤ p) (hpb : p ≤ (2173/512 : ℝ)) (x : Fin 3 → ℝ) :
    (539389433/1250000000 : ℝ)*x 0 + (4139472803/10000000000 : ℝ)*x 1 + (4497567777/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (539389433/1250000000 : ℝ)^2173 ≤ (33302707968543/100000000000000 : ℝ)^1661 := by
    have hnat : (539389433 : ℕ)^2173*100000000000000^1661 ≤ 33302707968543^1661*1250000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      539389433 1250000000 33302707968543 100000000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4139472803/10000000000 : ℝ)^2173 ≤ (7885134366657/25000000000000 : ℝ)^1661 := by
    have hnat : (4139472803 : ℕ)^2173*25000000000000^1661 ≤ 7885134366657^1661*10000000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4139472803 10000000000 7885134366657 25000000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4497567777/10000000000 : ℝ)^2173 ≤ (35156754551919/100000000000000 : ℝ)^1661 := by
    have hnat : (4497567777 : ℕ)^2173*100000000000000^1661 ≤ 35156754551919^1661*10000000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4497567777 10000000000 35156754551919 100000000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2173/512 : ℝ)) 2173 1661 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(539389433/1250000000 : ℝ), (4139472803/10000000000 : ℝ), (4497567777/10000000000 : ℝ)] ![(33302707968543/100000000000000 : ℝ), (7885134366657/25000000000000 : ℝ), (35156754551919/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(539389433/1250000000 : ℝ)|^2173 ≤ (33302707968543/100000000000000 : ℝ)^1661
        have hw : |(539389433/1250000000 : ℝ)|=(539389433/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4139472803/10000000000 : ℝ)|^2173 ≤ (7885134366657/25000000000000 : ℝ)^1661
        have hw : |(4139472803/10000000000 : ℝ)|=(4139472803/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4497567777/10000000000 : ℝ)|^2173 ≤ (35156754551919/100000000000000 : ℝ)^1661
        have hw : |(4497567777/10000000000 : ℝ)|=(4497567777/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1386_s4_4 (p : ℝ) (hpa : (4345/1024 : ℝ) ≤ p) (hpb : p ≤ (2173/512 : ℝ)) (x : Fin 3 → ℝ) :
    (-2006356997/10000000000 : ℝ)*x 0 + (209790011/400000000 : ℝ)*x 1 + (1082337519/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2006356997/10000000000 : ℝ)^2173 ≤ (2445720942859/20000000000000 : ℝ)^1661 := by
    have hnat : (2006356997 : ℕ)^2173*20000000000000^1661 ≤ 2445720942859^1661*10000000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2006356997 10000000000 2445720942859 20000000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (209790011/400000000 : ℝ)^2173 ≤ (42986346674249/100000000000000 : ℝ)^1661 := by
    have hnat : (209790011 : ℕ)^2173*100000000000000^1661 ≤ 42986346674249^1661*400000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      209790011 400000000 42986346674249 100000000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1082337519/2000000000 : ℝ)^2173 ≤ (44785048595613/100000000000000 : ℝ)^1661 := by
    have hnat : (1082337519 : ℕ)^2173*100000000000000^1661 ≤ 44785048595613^1661*2000000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1082337519 2000000000 44785048595613 100000000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2173/512 : ℝ)) 2173 1661 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-2006356997/10000000000 : ℝ), (209790011/400000000 : ℝ), (1082337519/2000000000 : ℝ)] ![(2445720942859/20000000000000 : ℝ), (42986346674249/100000000000000 : ℝ), (44785048595613/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-2006356997/10000000000 : ℝ)|^2173 ≤ (2445720942859/20000000000000 : ℝ)^1661
        have hw : |(-2006356997/10000000000 : ℝ)|=(2006356997/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(209790011/400000000 : ℝ)|^2173 ≤ (42986346674249/100000000000000 : ℝ)^1661
        have hw : |(209790011/400000000 : ℝ)|=(209790011/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1082337519/2000000000 : ℝ)|^2173 ≤ (44785048595613/100000000000000 : ℝ)^1661
        have hw : |(1082337519/2000000000 : ℝ)|=(1082337519/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1386_s4_5 (p : ℝ) (hpa : (4345/1024 : ℝ) ≤ p) (hpb : p ≤ (2173/512 : ℝ)) (x : Fin 3 → ℝ) :
    (5305146527/10000000000 : ℝ)*x 0 + (-962238133/5000000000 : ℝ)*x 1 + (2705843797/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5305146527/10000000000 : ℝ)^2173 ≤ (43635091467213/100000000000000 : ℝ)^1661 := by
    have hnat : (5305146527 : ℕ)^2173*100000000000000^1661 ≤ 43635091467213^1661*10000000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5305146527 10000000000 43635091467213 100000000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (962238133/5000000000 : ℝ)^2173 ≤ (2315971986209/20000000000000 : ℝ)^1661 := by
    have hnat : (962238133 : ℕ)^2173*20000000000000^1661 ≤ 2315971986209^1661*5000000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      962238133 5000000000 2315971986209 20000000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2705843797/5000000000 : ℝ)^2173 ≤ (44785048584787/100000000000000 : ℝ)^1661 := by
    have hnat : (2705843797 : ℕ)^2173*100000000000000^1661 ≤ 44785048584787^1661*5000000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2705843797 5000000000 44785048584787 100000000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2173/512 : ℝ)) 2173 1661 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5305146527/10000000000 : ℝ), (-962238133/5000000000 : ℝ), (2705843797/5000000000 : ℝ)] ![(43635091467213/100000000000000 : ℝ), (2315971986209/20000000000000 : ℝ), (44785048584787/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5305146527/10000000000 : ℝ)|^2173 ≤ (43635091467213/100000000000000 : ℝ)^1661
        have hw : |(5305146527/10000000000 : ℝ)|=(5305146527/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-962238133/5000000000 : ℝ)|^2173 ≤ (2315971986209/20000000000000 : ℝ)^1661
        have hw : |(-962238133/5000000000 : ℝ)|=(962238133/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2705843797/5000000000 : ℝ)|^2173 ≤ (44785048584787/100000000000000 : ℝ)^1661
        have hw : |(2705843797/5000000000 : ℝ)|=(2705843797/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1386_s4_6 (p : ℝ) (hpa : (4345/1024 : ℝ) ≤ p) (hpb : p ≤ (2173/512 : ℝ)) (x : Fin 3 → ℝ) :
    (1326286631/2500000000 : ℝ)*x 0 + (1352921899/2500000000 : ℝ)*x 1 + (-962238133/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1326286631/2500000000 : ℝ)^2173 ≤ (10908772858733/25000000000000 : ℝ)^1661 := by
    have hnat : (1326286631 : ℕ)^2173*25000000000000^1661 ≤ 10908772858733^1661*2500000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1326286631 2500000000 10908772858733 25000000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1352921899/2500000000 : ℝ)^2173 ≤ (1119626215161/2500000000000 : ℝ)^1661 := by
    have hnat : (1352921899 : ℕ)^2173*2500000000000^1661 ≤ 1119626215161^1661*2500000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1352921899 2500000000 1119626215161 2500000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (962238133/5000000000 : ℝ)^2173 ≤ (2315971986209/20000000000000 : ℝ)^1661 := by
    have hnat : (962238133 : ℕ)^2173*20000000000000^1661 ≤ 2315971986209^1661*5000000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      962238133 5000000000 2315971986209 20000000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2173/512 : ℝ)) 2173 1661 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1326286631/2500000000 : ℝ), (1352921899/2500000000 : ℝ), (-962238133/5000000000 : ℝ)] ![(10908772858733/25000000000000 : ℝ), (1119626215161/2500000000000 : ℝ), (2315971986209/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1326286631/2500000000 : ℝ)|^2173 ≤ (10908772858733/25000000000000 : ℝ)^1661
        have hw : |(1326286631/2500000000 : ℝ)|=(1326286631/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1352921899/2500000000 : ℝ)|^2173 ≤ (1119626215161/2500000000000 : ℝ)^1661
        have hw : |(1352921899/2500000000 : ℝ)|=(1352921899/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-962238133/5000000000 : ℝ)|^2173 ≤ (2315971986209/20000000000000 : ℝ)^1661
        have hw : |(-962238133/5000000000 : ℝ)|=(962238133/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1386_s4_7 (p : ℝ) (hpa : (4345/1024 : ℝ) ≤ p) (hpb : p ≤ (2173/512 : ℝ)) (x : Fin 3 → ℝ) :
    (4315142423/10000000000 : ℝ)*x 0 + (140507917/312500000 : ℝ)*x 1 + (2070396927/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4315142423/10000000000 : ℝ)^2173 ≤ (16651490082171/50000000000000 : ℝ)^1661 := by
    have hnat : (4315142423 : ℕ)^2173*50000000000000^1661 ≤ 16651490082171^1661*10000000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4315142423 10000000000 16651490082171 50000000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (140507917/312500000 : ℝ)^2173 ≤ (17571656644997/50000000000000 : ℝ)^1661 := by
    have hnat : (140507917 : ℕ)^2173*50000000000000^1661 ≤ 17571656644997^1661*312500000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      140507917 312500000 17571656644997 50000000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2070396927/5000000000 : ℝ)^2173 ≤ (31553706536241/100000000000000 : ℝ)^1661 := by
    have hnat : (2070396927 : ℕ)^2173*100000000000000^1661 ≤ 31553706536241^1661*5000000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2070396927 5000000000 31553706536241 100000000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2173/512 : ℝ)) 2173 1661 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4315142423/10000000000 : ℝ), (140507917/312500000 : ℝ), (2070396927/5000000000 : ℝ)] ![(16651490082171/50000000000000 : ℝ), (17571656644997/50000000000000 : ℝ), (31553706536241/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4315142423/10000000000 : ℝ)|^2173 ≤ (16651490082171/50000000000000 : ℝ)^1661
        have hw : |(4315142423/10000000000 : ℝ)|=(4315142423/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(140507917/312500000 : ℝ)|^2173 ≤ (17571656644997/50000000000000 : ℝ)^1661
        have hw : |(140507917/312500000 : ℝ)|=(140507917/312500000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2070396927/5000000000 : ℝ)|^2173 ≤ (31553706536241/100000000000000 : ℝ)^1661
        have hw : |(2070396927/5000000000 : ℝ)|=(2070396927/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1386_s4 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4345/1024 : ℝ) ≤ p) (hpb : p ≤ (2173/512 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (156464961/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (14973/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (689/6250 : ℝ)*pair X i i ≤ pair X i h) :
    (2803/25000 : ℝ)*pair X 0 0 ≤ pair X 0 1 ∧ pair X 0 1 ≤ (14773/100000 : ℝ)*pair X 0 0 := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (14973/100000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (689/6250 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (14973/100000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (689/6250 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (14973/100000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (689/6250 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (14973/100000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (689/6250 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (14973/100000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (689/6250 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (14973/100000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (689/6250 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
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
  have hpowlo : (689/6250 : ℝ) ^ (4345/1024 : ℝ) ≤ (2159872611674239/25000000000000000000 : ℝ) := by
    have hpowers : (689/6250 : ℝ)^4345 ≤ (2159872611674239/25000000000000000000 : ℝ)^1024 := by
      have hnat : (689 : ℕ)^4345*25000000000000000000^1024 ≤ 2159872611674239^1024*6250^4345 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        689 6250 2159872611674239 25000000000000000000 4345 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (689/6250 : ℝ)) (X := (2159872611674239/25000000000000000000 : ℝ)) (by norm_num) (by norm_num) 4345 1024 (by norm_num) hpowers
    exact h
  have hpowhi : (14973/100000 : ℝ) ^ (4345/1024 : ℝ) ≤ (31673790644554767/100000000000000000000 : ℝ) := by
    have hpowers : (14973/100000 : ℝ)^4345 ≤ (31673790644554767/100000000000000000000 : ℝ)^1024 := by
      have hnat : (14973 : ℕ)^4345*100000000000000000000^1024 ≤ 31673790644554767^1024*100000^4345 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        14973 100000 31673790644554767 100000000000000000000 4345 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (14973/100000 : ℝ)) (X := (31673790644554767/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 4345 1024 (by norm_num) hpowers
    exact h
  have hcorner00 : (12502159872611674239/12500000000000000000 : ℝ) ≤ (5000203596181477/5000000000000000 : ℝ) ^ (4345/1024 : ℝ) := by
    have hpowers : (12502159872611674239/12500000000000000000 : ℝ)^1024 ≤ (5000203596181477/5000000000000000 : ℝ)^4345 := by
      have hnat : (12502159872611674239 : ℕ)^1024*5000000000000000^4345 ≤ 5000203596181477^4345*12500000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        12502159872611674239 12500000000000000000 5000203596181477 5000000000000000 1024 4345 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5000203596181477/5000000000000000 : ℝ)) (X := (12502159872611674239/12500000000000000000 : ℝ)) (by norm_num) 4345 1024 (by norm_num) hpowers
    exact h
  have hcorner10 : (100040313281091251723/100000000000000000000 : ℝ) ≤ (10000949929609141/10000000000000000 : ℝ) ^ (4345/1024 : ℝ) := by
    have hpowers : (100040313281091251723/100000000000000000000 : ℝ)^1024 ≤ (10000949929609141/10000000000000000 : ℝ)^4345 := by
      have hnat : (100040313281091251723 : ℕ)^1024*10000000000000000^4345 ≤ 10000949929609141^4345*100000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        100040313281091251723 100000000000000000000 10000949929609141 10000000000000000 1024 4345 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10000949929609141/10000000000000000 : ℝ)) (X := (100040313281091251723/100000000000000000000 : ℝ)) (by norm_num) 4345 1024 (by norm_num) hpowers
    exact h
  have hcorner11 : (50031673790644554767/50000000000000000000 : ℝ) ≤ (312546645839229/312500000000000 : ℝ) ^ (4345/1024 : ℝ) := by
    have hpowers : (50031673790644554767/50000000000000000000 : ℝ)^1024 ≤ (312546645839229/312500000000000 : ℝ)^4345 := by
      have hnat : (50031673790644554767 : ℕ)^1024*312500000000000^4345 ≤ 312546645839229^4345*50000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50031673790644554767 50000000000000000000 312546645839229 312500000000000 1024 4345 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (312546645839229/312500000000000 : ℝ)) (X := (50031673790644554767/50000000000000000000 : ℝ)) (by norm_num) 4345 1024 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(2159872611674239/25000000000000000000 : ℝ) ≤ ((3947964173183737437/3949000000000000000 : ℝ)+2*(542737246187/394900000000000 : ℝ)*(689/6250 : ℝ))^(4345/1024 : ℝ) := by
    rw [show (3947964173183737437/3949000000000000000 : ℝ)+2*(542737246187/394900000000000 : ℝ)*(689/6250 : ℝ)=(5000203596181477/5000000000000000 : ℝ) by norm_num, show 1+2*(2159872611674239/25000000000000000000 : ℝ)=(12502159872611674239/12500000000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(31673790644554767/100000000000000000000 : ℝ)+(2159872611674239/25000000000000000000 : ℝ) ≤ ((3947964173183737437/3949000000000000000 : ℝ)+(542737246187/394900000000000 : ℝ)*((14973/100000 : ℝ)+(689/6250 : ℝ)))^(4345/1024 : ℝ) := by
    rw [show (3947964173183737437/3949000000000000000 : ℝ)+(542737246187/394900000000000 : ℝ)*((14973/100000 : ℝ)+(689/6250 : ℝ))=(10000949929609141/10000000000000000 : ℝ) by norm_num, show 1+(31673790644554767/100000000000000000000 : ℝ)+(2159872611674239/25000000000000000000 : ℝ)=(100040313281091251723/100000000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(31673790644554767/100000000000000000000 : ℝ) ≤ ((3947964173183737437/3949000000000000000 : ℝ)+2*(542737246187/394900000000000 : ℝ)*(14973/100000 : ℝ))^(4345/1024 : ℝ) := by
    rw [show (3947964173183737437/3949000000000000000 : ℝ)+2*(542737246187/394900000000000 : ℝ)*(14973/100000 : ℝ)=(312546645839229/312500000000000 : ℝ) by norm_num, show 1+2*(31673790644554767/100000000000000000000 : ℝ)=(50031673790644554767/50000000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (3947964173183737437/3949000000000000000 : ℝ)*(X 1 0+X 2 0)+(542737246187/394900000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4345/1024 : ℝ)) (lo := (689/6250 : ℝ)) (hi := (14973/100000 : ℝ)) (c := (3947964173183737437/3949000000000000000 : ℝ)) (alpha := (542737246187/394900000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (3947964173183737437/3949000000000000000 : ℝ)*(X 0 1+X 2 1)+(542737246187/394900000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4345/1024 : ℝ)) (lo := (689/6250 : ℝ)) (hi := (14973/100000 : ℝ)) (c := (3947964173183737437/3949000000000000000 : ℝ)) (alpha := (542737246187/394900000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (3947964173183737437/3949000000000000000 : ℝ)*(X 0 2+X 1 2)+(542737246187/394900000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4345/1024 : ℝ)) (lo := (689/6250 : ℝ)) (hi := (14973/100000 : ℝ)) (c := (3947964173183737437/3949000000000000000 : ℝ)) (alpha := (542737246187/394900000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-2006344431/10000000000 : ℝ)*X 0 0+(5412308603/10000000000 : ℝ)*X 0 1+(5244132563/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1386_s4_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((668584479/1250000000 : ℝ)*X 1 0+(-523007793/2500000000 : ℝ)*X 1 1+(1048826613/2000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1386_s4_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((334292287/625000000 : ℝ)*X 2 0+(2622066221/5000000000 : ℝ)*X 2 1+(-261503873/1250000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1386_s4_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((539389433/1250000000 : ℝ)*X 0 0+(4139472803/10000000000 : ℝ)*X 0 1+(4497567777/10000000000 : ℝ)*X 0 2+(539389433/1250000000 : ℝ)*X 1 0+(4139472803/10000000000 : ℝ)*X 1 1+(4497567777/10000000000 : ℝ)*X 1 2+(539389433/1250000000 : ℝ)*X 2 0+(4139472803/10000000000 : ℝ)*X 2 1+(4497567777/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1386_s4_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-2006356997/10000000000 : ℝ)*X 0 0+(209790011/400000000 : ℝ)*X 0 1+(1082337519/2000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1386_s4_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((5305146527/10000000000 : ℝ)*X 1 0+(-962238133/5000000000 : ℝ)*X 1 1+(2705843797/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1386_s4_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((1326286631/2500000000 : ℝ)*X 2 0+(1352921899/2500000000 : ℝ)*X 2 1+(-962238133/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1386_s4_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((4315142423/10000000000 : ℝ)*X 0 0+(140507917/312500000 : ℝ)*X 0 1+(2070396927/5000000000 : ℝ)*X 0 2+(4315142423/10000000000 : ℝ)*X 1 0+(140507917/312500000 : ℝ)*X 1 1+(2070396927/5000000000 : ℝ)*X 1 2+(4315142423/10000000000 : ℝ)*X 2 0+(140507917/312500000 : ℝ)*X 2 1+(2070396927/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1386_s4_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  simp only [pair0,Pi.add_apply]
  constructor
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (1178504173685940121433138931/197450000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (451998049/100000000000000 : ℝ)*(base19) + (1323671039/100000000000000 : ℝ)*(base23) + (3272521/20000000000000 : ℝ)*(upper4) + (76823/62500000000 : ℝ)*(upper5) + (4369391145266789/100000000000000 : ℝ)*(major0) + (4369391145266789/100000000000000 : ℝ)*(major1) + (436939114526679/10000000000000 : ℝ)*(major2) + (5946175943143367/100000000000000 : ℝ)*(sp0) + (743275766954241/12500000000000 : ℝ)*(sp1) + (1189242462421571/20000000000000 : ℝ)*(sp2) + (13962805421911/500000000000 : ℝ)*(sp3) + (37692635527/100000000000000 : ℝ)*(sp4) + (7048146917/100000000000000 : ℝ)*(sp5) + (7371418449/100000000000000 : ℝ)*(sp7) + (55851369116013/2000000000000 : ℝ)*(f.failure) + (2973106817889447/50000000000000 : ℝ)*(f.sum) + (13532628149917/39490000000000000000000000000 : ℝ)*base66 + (1942344968027579793/394900000000000000000000000000000 : ℝ)*base67 + (503573905977444723/39490000000000000000000000000000 : ℝ)*base69 + (3661634254792420207/394900000000000000000000000000000 : ℝ)*base72 + (270651494497453/39490000000000000000000000000 : ℝ)*base73 + (258951922911764723/39490000000000000000000000000000 : ℝ)*base75 + (670245594251209793/394900000000000000000000000000000 : ℝ)*base77 + (5086629852954109793/394900000000000000000000000000000 : ℝ)*base79 + (122189958107673/19745000000000000000000000000 : ℝ)*base81 + (520493/200000000000000000000 : ℝ)*base89 + (520493/200000000000000000000 : ℝ)*base91 + (1479507/200000000000000000000 : ℝ)*base94 + (1/100000000000000 : ℝ)*base96 + hcertificate_margin
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (77180847767856389384953173/9872500000000000000000000000000 : ℝ) := by norm_num
    linear_combination (1350170663/100000000000000 : ℝ)*(base19) + (1461322951/100000000000000 : ℝ)*(base23) + (9904019/6250000000000 : ℝ)*(upper3) + (13126639/25000000000000 : ℝ)*(lower4) + (163450239/100000000000000 : ℝ)*(upper5) + (220088281992781/5000000000000 : ℝ)*(major0) + (220088281992781/5000000000000 : ℝ)*(major1) + (220088281992781/5000000000000 : ℝ)*(major2) + (27479838989/100000000000000 : ℝ)*(sp1) + (235012309/800000000000 : ℝ)*(sp2) + (5990271352722941/100000000000000 : ℝ)*(sp4) + (748780315339161/12500000000000 : ℝ)*(sp5) + (1198048102972273/20000000000000 : ℝ)*(sp6) + (2813259666396249/100000000000000 : ℝ)*(sp7) + (2813259666396249/100000000000000 : ℝ)*(f.failure) + (5990271352722941/100000000000000 : ℝ)*(f.sum) + (2445411432419/1974500000000000000000000000 : ℝ)*base65 + (219482281341182703/19745000000000000000000000000000 : ℝ)*base68 + (190348634738132703/19745000000000000000000000000000 : ℝ)*base70 + (107505829758582703/19745000000000000000000000000000 : ℝ)*base72 + (335956425633/246812500000000000000000000 : ℝ)*base73 + (342345713095322703/19745000000000000000000000000000 : ℝ)*base76 + (348936763586402703/19745000000000000000000000000000 : ℝ)*base78 + (78308335427357703/19745000000000000000000000000000 : ℝ)*base80 + (175960598943/493625000000000000000000000 : ℝ)*base81 + (1/100000000000000 : ℝ)*base86 + (110331289/10000000000000000000000 : ℝ)*base89 + (110331289/10000000000000000000000 : ℝ)*base91 + (110331289/10000000000000000000000 : ℝ)*base93 + hcertificate_margin
theorem rectangle_w1386_s4 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4345/1024 : ℝ) ≤ p) (hpb : p ≤ (2173/512 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (156464961/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (14973/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (689/6250 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (2803/25000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (14773/100000 : ℝ)*pair X i i := by
  exact frame_interval_of_base (base_rectangle_w1386_s4 p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 40000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle HlawkaSchatten.DiagonalCutoff6
theorem support_rectangle_w1386_s5_0 (p : ℝ) (hpa : (4345/1024 : ℝ) ≤ p) (hpb : p ≤ (2173/512 : ℝ)) (x : Fin 3 → ℝ) :
    (-200652889/1000000000 : ℝ)*x 0 + (541070089/1000000000 : ℝ)*x 1 + (2622809339/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (200652889/1000000000 : ℝ)^2173 ≤ (12229975352129/100000000000000 : ℝ)^1661 := by
    have hnat : (200652889 : ℕ)^2173*100000000000000^1661 ≤ 12229975352129^1661*1000000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      200652889 1000000000 12229975352129 100000000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (541070089/1000000000 : ℝ)^2173 ≤ (1119359156911/2500000000000 : ℝ)^1661 := by
    have hnat : (541070089 : ℕ)^2173*2500000000000^1661 ≤ 1119359156911^1661*1000000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      541070089 1000000000 1119359156911 2500000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2622809339/5000000000 : ℝ)^2173 ≤ (5374457294739/12500000000000 : ℝ)^1661 := by
    have hnat : (2622809339 : ℕ)^2173*12500000000000^1661 ≤ 5374457294739^1661*5000000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2622809339 5000000000 5374457294739 12500000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2173/512 : ℝ)) 2173 1661 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-200652889/1000000000 : ℝ), (541070089/1000000000 : ℝ), (2622809339/5000000000 : ℝ)] ![(12229975352129/100000000000000 : ℝ), (1119359156911/2500000000000 : ℝ), (5374457294739/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-200652889/1000000000 : ℝ)|^2173 ≤ (12229975352129/100000000000000 : ℝ)^1661
        have hw : |(-200652889/1000000000 : ℝ)|=(200652889/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(541070089/1000000000 : ℝ)|^2173 ≤ (1119359156911/2500000000000 : ℝ)^1661
        have hw : |(541070089/1000000000 : ℝ)|=(541070089/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2622809339/5000000000 : ℝ)|^2173 ≤ (5374457294739/12500000000000 : ℝ)^1661
        have hw : |(2622809339/5000000000 : ℝ)|=(2622809339/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1386_s5_1 (p : ℝ) (hpa : (4345/1024 : ℝ) ≤ p) (hpb : p ≤ (2173/512 : ℝ)) (x : Fin 3 → ℝ) :
    (5348262719/10000000000 : ℝ)*x 0 + (-2090610383/10000000000 : ℝ)*x 1 + (5245618819/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5348262719/10000000000 : ℝ)^2173 ≤ (4409961919423/10000000000000 : ℝ)^1661 := by
    have hnat : (5348262719 : ℕ)^2173*10000000000000^1661 ≤ 4409961919423^1661*10000000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5348262719 10000000000 4409961919423 10000000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2090610383/10000000000 : ℝ)^2173 ≤ (12904720923723/100000000000000 : ℝ)^1661 := by
    have hnat : (2090610383 : ℕ)^2173*100000000000000^1661 ≤ 12904720923723^1661*10000000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2090610383 10000000000 12904720923723 100000000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5245618819/10000000000 : ℝ)^2173 ≤ (42995659869861/100000000000000 : ℝ)^1661 := by
    have hnat : (5245618819 : ℕ)^2173*100000000000000^1661 ≤ 42995659869861^1661*10000000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5245618819 10000000000 42995659869861 100000000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2173/512 : ℝ)) 2173 1661 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5348262719/10000000000 : ℝ), (-2090610383/10000000000 : ℝ), (5245618819/10000000000 : ℝ)] ![(4409961919423/10000000000000 : ℝ), (12904720923723/100000000000000 : ℝ), (42995659869861/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5348262719/10000000000 : ℝ)|^2173 ≤ (4409961919423/10000000000000 : ℝ)^1661
        have hw : |(5348262719/10000000000 : ℝ)|=(5348262719/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2090610383/10000000000 : ℝ)|^2173 ≤ (12904720923723/100000000000000 : ℝ)^1661
        have hw : |(-2090610383/10000000000 : ℝ)|=(2090610383/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5245618819/10000000000 : ℝ)|^2173 ≤ (42995659869861/100000000000000 : ℝ)^1661
        have hw : |(5245618819/10000000000 : ℝ)|=(5245618819/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1386_s5_2 (p : ℝ) (hpa : (4345/1024 : ℝ) ≤ p) (hpb : p ≤ (2173/512 : ℝ)) (x : Fin 3 → ℝ) :
    (2674131313/5000000000 : ℝ)*x 0 + (2622809411/5000000000 : ℝ)*x 1 + (-1045305251/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2674131313/5000000000 : ℝ)^2173 ≤ (11024904547753/25000000000000 : ℝ)^1661 := by
    have hnat : (2674131313 : ℕ)^2173*25000000000000^1661 ≤ 11024904547753^1661*5000000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2674131313 5000000000 11024904547753 25000000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2622809411/5000000000 : ℝ)^2173 ≤ (4299565990203/10000000000000 : ℝ)^1661 := by
    have hnat : (2622809411 : ℕ)^2173*10000000000000^1661 ≤ 4299565990203^1661*5000000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2622809411 5000000000 4299565990203 10000000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1045305251/5000000000 : ℝ)^2173 ≤ (12904721884699/100000000000000 : ℝ)^1661 := by
    have hnat : (1045305251 : ℕ)^2173*100000000000000^1661 ≤ 12904721884699^1661*5000000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1045305251 5000000000 12904721884699 100000000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2173/512 : ℝ)) 2173 1661 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2674131313/5000000000 : ℝ), (2622809411/5000000000 : ℝ), (-1045305251/5000000000 : ℝ)] ![(11024904547753/25000000000000 : ℝ), (4299565990203/10000000000000 : ℝ), (12904721884699/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2674131313/5000000000 : ℝ)|^2173 ≤ (11024904547753/25000000000000 : ℝ)^1661
        have hw : |(2674131313/5000000000 : ℝ)|=(2674131313/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2622809411/5000000000 : ℝ)|^2173 ≤ (4299565990203/10000000000000 : ℝ)^1661
        have hw : |(2622809411/5000000000 : ℝ)|=(2622809411/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1045305251/5000000000 : ℝ)|^2173 ≤ (12904721884699/100000000000000 : ℝ)^1661
        have hw : |(-1045305251/5000000000 : ℝ)|=(1045305251/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1386_s5_3 (p : ℝ) (hpa : (4345/1024 : ℝ) ≤ p) (hpb : p ≤ (2173/512 : ℝ)) (x : Fin 3 → ℝ) :
    (269701637/625000000 : ℝ)*x 0 + (4142752149/10000000000 : ℝ)*x 1 + (4494261147/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (269701637/625000000 : ℝ)^2173 ≤ (1665191297731/5000000000000 : ℝ)^1661 := by
    have hnat : (269701637 : ℕ)^2173*5000000000000^1661 ≤ 1665191297731^1661*625000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      269701637 625000000 1665191297731 5000000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4142752149/10000000000 : ℝ)^2173 ≤ (31573230438817/100000000000000 : ℝ)^1661 := by
    have hnat : (4142752149 : ℕ)^2173*100000000000000^1661 ≤ 31573230438817^1661*10000000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4142752149 10000000000 31573230438817 100000000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4494261147/10000000000 : ℝ)^2173 ≤ (35122943589459/100000000000000 : ℝ)^1661 := by
    have hnat : (4494261147 : ℕ)^2173*100000000000000^1661 ≤ 35122943589459^1661*10000000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4494261147 10000000000 35122943589459 100000000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2173/512 : ℝ)) 2173 1661 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(269701637/625000000 : ℝ), (4142752149/10000000000 : ℝ), (4494261147/10000000000 : ℝ)] ![(1665191297731/5000000000000 : ℝ), (31573230438817/100000000000000 : ℝ), (35122943589459/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(269701637/625000000 : ℝ)|^2173 ≤ (1665191297731/5000000000000 : ℝ)^1661
        have hw : |(269701637/625000000 : ℝ)|=(269701637/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4142752149/10000000000 : ℝ)|^2173 ≤ (31573230438817/100000000000000 : ℝ)^1661
        have hw : |(4142752149/10000000000 : ℝ)|=(4142752149/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4494261147/10000000000 : ℝ)|^2173 ≤ (35122943589459/100000000000000 : ℝ)^1661
        have hw : |(4494261147/10000000000 : ℝ)|=(4494261147/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1386_s5_4 (p : ℝ) (hpa : (4345/1024 : ℝ) ≤ p) (hpb : p ≤ (2173/512 : ℝ)) (x : Fin 3 → ℝ) :
    (-20065407/100000000 : ℝ)*x 0 + (5246213807/10000000000 : ℝ)*x 1 + (5410102699/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (20065407/100000000 : ℝ)^2173 ≤ (12230069523859/100000000000000 : ℝ)^1661 := by
    have hnat : (20065407 : ℕ)^2173*100000000000000^1661 ≤ 12230069523859^1661*100000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      20065407 100000000 12230069523859 100000000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5246213807/10000000000 : ℝ)^2173 ≤ (10750510015591/25000000000000 : ℝ)^1661 := by
    have hnat : (5246213807 : ℕ)^2173*25000000000000^1661 ≤ 10750510015591^1661*10000000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5246213807 10000000000 10750510015591 25000000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5410102699/10000000000 : ℝ)^2173 ≤ (44767890400959/100000000000000 : ℝ)^1661 := by
    have hnat : (5410102699 : ℕ)^2173*100000000000000^1661 ≤ 44767890400959^1661*10000000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5410102699 10000000000 44767890400959 100000000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2173/512 : ℝ)) 2173 1661 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-20065407/100000000 : ℝ), (5246213807/10000000000 : ℝ), (5410102699/10000000000 : ℝ)] ![(12230069523859/100000000000000 : ℝ), (10750510015591/25000000000000 : ℝ), (44767890400959/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-20065407/100000000 : ℝ)|^2173 ≤ (12230069523859/100000000000000 : ℝ)^1661
        have hw : |(-20065407/100000000 : ℝ)|=(20065407/100000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5246213807/10000000000 : ℝ)|^2173 ≤ (10750510015591/25000000000000 : ℝ)^1661
        have hw : |(5246213807/10000000000 : ℝ)|=(5246213807/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5410102699/10000000000 : ℝ)|^2173 ≤ (44767890400959/100000000000000 : ℝ)^1661
        have hw : |(5410102699/10000000000 : ℝ)|=(5410102699/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1386_s5_5 (p : ℝ) (hpa : (4345/1024 : ℝ) ≤ p) (hpb : p ≤ (2173/512 : ℝ)) (x : Fin 3 → ℝ) :
    (5305533539/10000000000 : ℝ)*x 0 + (-1926126547/10000000000 : ℝ)*x 1 + (1352525701/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5305533539/10000000000 : ℝ)^2173 ≤ (8727851183947/20000000000000 : ℝ)^1661 := by
    have hnat : (5305533539 : ℕ)^2173*20000000000000^1661 ≤ 8727851183947^1661*10000000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5305533539 10000000000 8727851183947 20000000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1926126547/10000000000 : ℝ)^2173 ≤ (11592852532703/100000000000000 : ℝ)^1661 := by
    have hnat : (1926126547 : ℕ)^2173*100000000000000^1661 ≤ 11592852532703^1661*10000000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1926126547 10000000000 11592852532703 100000000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1352525701/2500000000 : ℝ)^2173 ≤ (8953578307529/20000000000000 : ℝ)^1661 := by
    have hnat : (1352525701 : ℕ)^2173*20000000000000^1661 ≤ 8953578307529^1661*2500000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1352525701 2500000000 8953578307529 20000000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2173/512 : ℝ)) 2173 1661 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5305533539/10000000000 : ℝ), (-1926126547/10000000000 : ℝ), (1352525701/2500000000 : ℝ)] ![(8727851183947/20000000000000 : ℝ), (11592852532703/100000000000000 : ℝ), (8953578307529/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5305533539/10000000000 : ℝ)|^2173 ≤ (8727851183947/20000000000000 : ℝ)^1661
        have hw : |(5305533539/10000000000 : ℝ)|=(5305533539/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1926126547/10000000000 : ℝ)|^2173 ≤ (11592852532703/100000000000000 : ℝ)^1661
        have hw : |(-1926126547/10000000000 : ℝ)|=(1926126547/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1352525701/2500000000 : ℝ)|^2173 ≤ (8953578307529/20000000000000 : ℝ)^1661
        have hw : |(1352525701/2500000000 : ℝ)|=(1352525701/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1386_s5_6 (p : ℝ) (hpa : (4345/1024 : ℝ) ≤ p) (hpb : p ≤ (2173/512 : ℝ)) (x : Fin 3 → ℝ) :
    (53055337/100000000 : ℝ)*x 0 + (5410102759/10000000000 : ℝ)*x 1 + (-481531597/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (53055337/100000000 : ℝ)^2173 ≤ (43639257652199/100000000000000 : ℝ)^1661 := by
    have hnat : (53055337 : ℕ)^2173*100000000000000^1661 ≤ 43639257652199^1661*100000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      53055337 100000000 43639257652199 100000000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5410102759/10000000000 : ℝ)^2173 ≤ (22383945525247/50000000000000 : ℝ)^1661 := by
    have hnat : (5410102759 : ℕ)^2173*50000000000000^1661 ≤ 22383945525247^1661*10000000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5410102759 10000000000 22383945525247 50000000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (481531597/2500000000 : ℝ)^2173 ≤ (362276602523/3125000000000 : ℝ)^1661 := by
    have hnat : (481531597 : ℕ)^2173*3125000000000^1661 ≤ 362276602523^1661*2500000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      481531597 2500000000 362276602523 3125000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2173/512 : ℝ)) 2173 1661 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(53055337/100000000 : ℝ), (5410102759/10000000000 : ℝ), (-481531597/2500000000 : ℝ)] ![(43639257652199/100000000000000 : ℝ), (22383945525247/50000000000000 : ℝ), (362276602523/3125000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(53055337/100000000 : ℝ)|^2173 ≤ (43639257652199/100000000000000 : ℝ)^1661
        have hw : |(53055337/100000000 : ℝ)|=(53055337/100000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5410102759/10000000000 : ℝ)|^2173 ≤ (22383945525247/50000000000000 : ℝ)^1661
        have hw : |(5410102759/10000000000 : ℝ)|=(5410102759/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-481531597/2500000000 : ℝ)|^2173 ≤ (362276602523/3125000000000 : ℝ)^1661
        have hw : |(-481531597/2500000000 : ℝ)|=(481531597/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1386_s5_7 (p : ℝ) (hpa : (4345/1024 : ℝ) ≤ p) (hpb : p ≤ (2173/512 : ℝ)) (x : Fin 3 → ℝ) :
    (4315251703/10000000000 : ℝ)*x 0 + (449299421/1000000000 : ℝ)*x 1 + (4144025343/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4315251703/10000000000 : ℝ)^2173 ≤ (33304083532483/100000000000000 : ℝ)^1661 := by
    have hnat : (4315251703 : ℕ)^2173*100000000000000^1661 ≤ 33304083532483^1661*10000000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4315251703 10000000000 33304083532483 100000000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (449299421/1000000000 : ℝ)^2173 ≤ (3510999093307/10000000000000 : ℝ)^1661 := by
    have hnat : (449299421 : ℕ)^2173*10000000000000^1661 ≤ 3510999093307^1661*1000000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      449299421 1000000000 3510999093307 10000000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4144025343/10000000000 : ℝ)^2173 ≤ (31585925515091/100000000000000 : ℝ)^1661 := by
    have hnat : (4144025343 : ℕ)^2173*100000000000000^1661 ≤ 31585925515091^1661*10000000000^2173 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4144025343 10000000000 31585925515091 100000000000000 2173 1661 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2173/512 : ℝ)) 2173 1661 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4315251703/10000000000 : ℝ), (449299421/1000000000 : ℝ), (4144025343/10000000000 : ℝ)] ![(33304083532483/100000000000000 : ℝ), (3510999093307/10000000000000 : ℝ), (31585925515091/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4315251703/10000000000 : ℝ)|^2173 ≤ (33304083532483/100000000000000 : ℝ)^1661
        have hw : |(4315251703/10000000000 : ℝ)|=(4315251703/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(449299421/1000000000 : ℝ)|^2173 ≤ (3510999093307/10000000000000 : ℝ)^1661
        have hw : |(449299421/1000000000 : ℝ)|=(449299421/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4144025343/10000000000 : ℝ)|^2173 ≤ (31585925515091/100000000000000 : ℝ)^1661
        have hw : |(4144025343/10000000000 : ℝ)|=(4144025343/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1386_s5 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4345/1024 : ℝ) ≤ p) (hpb : p ≤ (2173/512 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (156464961/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (14773/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (2803/25000 : ℝ)*pair X i i ≤ pair X i h) :
    (2811/25000 : ℝ)*pair X 0 0 ≤ pair X 0 1 ∧ pair X 0 1 ≤ (14739/100000 : ℝ)*pair X 0 0 := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (14773/100000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (2803/25000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (14773/100000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (2803/25000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (14773/100000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (2803/25000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (14773/100000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (2803/25000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (14773/100000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (2803/25000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (14773/100000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (2803/25000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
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
  have hpowlo : (2803/25000 : ℝ) ^ (4345/1024 : ℝ) ≤ (9282168236978429/100000000000000000000 : ℝ) := by
    have hpowers : (2803/25000 : ℝ)^4345 ≤ (9282168236978429/100000000000000000000 : ℝ)^1024 := by
      have hnat : (2803 : ℕ)^4345*100000000000000000000^1024 ≤ 9282168236978429^1024*25000^4345 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2803 25000 9282168236978429 100000000000000000000 4345 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (2803/25000 : ℝ)) (X := (9282168236978429/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 4345 1024 (by norm_num) hpowers
    exact h
  have hpowhi : (14773/100000 : ℝ) ^ (4345/1024 : ℝ) ≤ (29917095366432179/100000000000000000000 : ℝ) := by
    have hpowers : (14773/100000 : ℝ)^4345 ≤ (29917095366432179/100000000000000000000 : ℝ)^1024 := by
      have hnat : (14773 : ℕ)^4345*100000000000000000000^1024 ≤ 29917095366432179^1024*100000^4345 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        14773 100000 29917095366432179 100000000000000000000 4345 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (14773/100000 : ℝ)) (X := (29917095366432179/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 4345 1024 (by norm_num) hpowers
    exact h
  have hcorner00 : (50009282168236978429/50000000000000000000 : ℝ) ≤ (5000218740299421/5000000000000000 : ℝ) ^ (4345/1024 : ℝ) := by
    have hpowers : (50009282168236978429/50000000000000000000 : ℝ)^1024 ≤ (5000218740299421/5000000000000000 : ℝ)^4345 := by
      have hnat : (50009282168236978429 : ℕ)^1024*5000000000000000^4345 ≤ 5000218740299421^4345*50000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50009282168236978429 50000000000000000000 5000218740299421 5000000000000000 1024 4345 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5000218740299421/5000000000000000 : ℝ)) (X := (50009282168236978429/50000000000000000000 : ℝ)) (by norm_num) 4345 1024 (by norm_num) hpowers
    exact h
  have hcorner10 : (6252449953975213163/6250000000000000000 : ℝ) ≤ (10000923683178977/10000000000000000 : ℝ) ^ (4345/1024 : ℝ) := by
    have hpowers : (6252449953975213163/6250000000000000000 : ℝ)^1024 ≤ (10000923683178977/10000000000000000 : ℝ)^4345 := by
      have hnat : (6252449953975213163 : ℕ)^1024*10000000000000000^4345 ≤ 10000923683178977^4345*6250000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        6252449953975213163 6250000000000000000 10000923683178977 10000000000000000 1024 4345 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10000923683178977/10000000000000000 : ℝ)) (X := (6252449953975213163/6250000000000000000 : ℝ)) (by norm_num) 4345 1024 (by norm_num) hpowers
    exact h
  have hcorner11 : (50029917095366432179/50000000000000000000 : ℝ) ≤ (1250176235719889/1250000000000000 : ℝ) ^ (4345/1024 : ℝ) := by
    have hpowers : (50029917095366432179/50000000000000000000 : ℝ)^1024 ≤ (1250176235719889/1250000000000000 : ℝ)^4345 := by
      have hnat : (50029917095366432179 : ℕ)^1024*1250000000000000^4345 ≤ 1250176235719889^4345*50000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50029917095366432179 50000000000000000000 1250176235719889 1250000000000000 1024 4345 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (1250176235719889/1250000000000000 : ℝ)) (X := (50029917095366432179/50000000000000000000 : ℝ)) (by norm_num) 4345 1024 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(9282168236978429/100000000000000000000 : ℝ) ≤ ((17800327630877764561/17805000000000000000 : ℝ)+2*(97240516027/71220000000000 : ℝ)*(2803/25000 : ℝ))^(4345/1024 : ℝ) := by
    rw [show (17800327630877764561/17805000000000000000 : ℝ)+2*(97240516027/71220000000000 : ℝ)*(2803/25000 : ℝ)=(5000218740299421/5000000000000000 : ℝ) by norm_num, show 1+2*(9282168236978429/100000000000000000000 : ℝ)=(50009282168236978429/50000000000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(29917095366432179/100000000000000000000 : ℝ)+(9282168236978429/100000000000000000000 : ℝ) ≤ ((17800327630877764561/17805000000000000000 : ℝ)+(97240516027/71220000000000 : ℝ)*((14773/100000 : ℝ)+(2803/25000 : ℝ)))^(4345/1024 : ℝ) := by
    rw [show (17800327630877764561/17805000000000000000 : ℝ)+(97240516027/71220000000000 : ℝ)*((14773/100000 : ℝ)+(2803/25000 : ℝ))=(10000923683178977/10000000000000000 : ℝ) by norm_num, show 1+(29917095366432179/100000000000000000000 : ℝ)+(9282168236978429/100000000000000000000 : ℝ)=(6252449953975213163/6250000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(29917095366432179/100000000000000000000 : ℝ) ≤ ((17800327630877764561/17805000000000000000 : ℝ)+2*(97240516027/71220000000000 : ℝ)*(14773/100000 : ℝ))^(4345/1024 : ℝ) := by
    rw [show (17800327630877764561/17805000000000000000 : ℝ)+2*(97240516027/71220000000000 : ℝ)*(14773/100000 : ℝ)=(1250176235719889/1250000000000000 : ℝ) by norm_num, show 1+2*(29917095366432179/100000000000000000000 : ℝ)=(50029917095366432179/50000000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (17800327630877764561/17805000000000000000 : ℝ)*(X 1 0+X 2 0)+(97240516027/71220000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4345/1024 : ℝ)) (lo := (2803/25000 : ℝ)) (hi := (14773/100000 : ℝ)) (c := (17800327630877764561/17805000000000000000 : ℝ)) (alpha := (97240516027/71220000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (17800327630877764561/17805000000000000000 : ℝ)*(X 0 1+X 2 1)+(97240516027/71220000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4345/1024 : ℝ)) (lo := (2803/25000 : ℝ)) (hi := (14773/100000 : ℝ)) (c := (17800327630877764561/17805000000000000000 : ℝ)) (alpha := (97240516027/71220000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (17800327630877764561/17805000000000000000 : ℝ)*(X 0 2+X 1 2)+(97240516027/71220000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4345/1024 : ℝ)) (lo := (2803/25000 : ℝ)) (hi := (14773/100000 : ℝ)) (c := (17800327630877764561/17805000000000000000 : ℝ)) (alpha := (97240516027/71220000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-200652889/1000000000 : ℝ)*X 0 0+(541070089/1000000000 : ℝ)*X 0 1+(2622809339/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1386_s5_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((5348262719/10000000000 : ℝ)*X 1 0+(-2090610383/10000000000 : ℝ)*X 1 1+(5245618819/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1386_s5_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((2674131313/5000000000 : ℝ)*X 2 0+(2622809411/5000000000 : ℝ)*X 2 1+(-1045305251/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1386_s5_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((269701637/625000000 : ℝ)*X 0 0+(4142752149/10000000000 : ℝ)*X 0 1+(4494261147/10000000000 : ℝ)*X 0 2+(269701637/625000000 : ℝ)*X 1 0+(4142752149/10000000000 : ℝ)*X 1 1+(4494261147/10000000000 : ℝ)*X 1 2+(269701637/625000000 : ℝ)*X 2 0+(4142752149/10000000000 : ℝ)*X 2 1+(4494261147/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1386_s5_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-20065407/100000000 : ℝ)*X 0 0+(5246213807/10000000000 : ℝ)*X 0 1+(5410102699/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1386_s5_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((5305533539/10000000000 : ℝ)*X 1 0+(-1926126547/10000000000 : ℝ)*X 1 1+(1352525701/2500000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1386_s5_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((53055337/100000000 : ℝ)*X 2 0+(5410102759/10000000000 : ℝ)*X 2 1+(-481531597/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1386_s5_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((4315251703/10000000000 : ℝ)*X 0 0+(449299421/1000000000 : ℝ)*X 0 1+(4144025343/10000000000 : ℝ)*X 0 2+(4315251703/10000000000 : ℝ)*X 1 0+(449299421/1000000000 : ℝ)*X 1 1+(4144025343/10000000000 : ℝ)*X 1 2+(4315251703/10000000000 : ℝ)*X 2 0+(449299421/1000000000 : ℝ)*X 2 1+(4144025343/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1386_s5_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  simp only [pair0,Pi.add_apply]
  constructor
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (406432410137071399300079049/148375000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (272785701/50000000000000 : ℝ)*(base19) + (456719201/100000000000000 : ℝ)*(base23) + (1678991/6250000000000 : ℝ)*(upper2) + (38834497/25000000000000 : ℝ)*(upper3) + (18048507/100000000000000 : ℝ)*(upper4) + (2225626466868009/50000000000000 : ℝ)*(major0) + (2225626466868009/50000000000000 : ℝ)*(major1) + (2225626466868009/50000000000000 : ℝ)*(major2) + (3028803117985811/50000000000000 : ℝ)*(sp0) + (3028808604417993/50000000000000 : ℝ)*(sp1) + (3028808648844093/50000000000000 : ℝ)*(sp2) + (1422440881073649/50000000000000 : ℝ)*(sp3) + (5759217883/50000000000000 : ℝ)*(sp4) + (3129804933/50000000000000 : ℝ)*(sp7) + (711222005439291/25000000000000 : ℝ)*(f.failure) + (1514404438601847/25000000000000 : ℝ)*(f.sum) + (81020269351/296750000000000000000000000 : ℝ)*base65 + (3177726871845140317/296750000000000000000000000000000 : ℝ)*base68 + (2860907369627640317/296750000000000000000000000000000 : ℝ)*base70 + (2605430532977140317/296750000000000000000000000000000 : ℝ)*base72 + (715972316263/593500000000000000000000000 : ℝ)*base74 + (2715539154579640317/296750000000000000000000000000000 : ℝ)*base76 + (339477740554359683/296750000000000000000000000000000 : ℝ)*base77 + (2826513167642359683/296750000000000000000000000000000 : ℝ)*base79 + (500074257449/593500000000000000000000000 : ℝ)*base81 + (1/100000000000000 : ℝ)*base88 + (4182651/2500000000000000000000 : ℝ)*base89 + (4182651/2500000000000000000000 : ℝ)*base91 + (4182651/2500000000000000000000 : ℝ)*base93 + hcertificate_margin
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (864371375148629915839/237400000000000000000000000 : ℝ) := by norm_num
    linear_combination (62274787/10000000000000 : ℝ)*(base19) + (514544677/50000000000000 : ℝ)*(base23) + (88693411/50000000000000 : ℝ)*(upper3) + (16239319/25000000000000 : ℝ)*(lower4) + (1372621/1562500000000 : ℝ)*(upper5) + (1120909876143601/25000000000000 : ℝ)*(major0) + (1120909876143601/25000000000000 : ℝ)*(major1) + (1120909876143601/25000000000000 : ℝ)*(major2) + (2097660927/20000000000000 : ℝ)*(sp1) + (22749695013/100000000000000 : ℝ)*(sp2) + (6101691937248233/100000000000000 : ℝ)*(sp4) + (381355051637233/6250000000000 : ℝ)*(sp5) + (3050834079231933/50000000000000 : ℝ)*(sp6) + (1432793475267093/50000000000000 : ℝ)*(sp7) + (1432793475267093/50000000000000 : ℝ)*(f.failure) + (6101691937248233/100000000000000 : ℝ)*(f.sum) + (2056665439477/356100000000000000000000000 : ℝ)*base65 + (711451706894900839/445125000000000000000000000000000 : ℝ)*base68 + (2617806604896650839/445125000000000000000000000000000 : ℝ)*base70 + (2427246354597099161/445125000000000000000000000000000 : ℝ)*base71 + (13410429691429/3561000000000000000000000000 : ℝ)*base73 + (284289764839599161/445125000000000000000000000000000 : ℝ)*base75 + (1245953874504474161/445125000000000000000000000000000 : ℝ)*base77 + (4294613567693525839/445125000000000000000000000000000 : ℝ)*base80 + (1509676900049/890250000000000000000000000 : ℝ)*base82 + (29171627/5000000000000000000000 : ℝ)*base90 + (29171627/5000000000000000000000 : ℝ)*base92 + (29171627/5000000000000000000000 : ℝ)*base94 + hcertificate_margin
theorem rectangle_w1386_s5 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4345/1024 : ℝ) ≤ p) (hpb : p ≤ (2173/512 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (156464961/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (14773/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (2803/25000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (2811/25000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (14739/100000 : ℝ)*pair X i i := by
  exact frame_interval_of_base (base_rectangle_w1386_s5 p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
theorem rectangle_block_w1386_b1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4345/1024 : ℝ) ≤ p) (hpb : p ≤ (2173/512 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (156464961/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (797/5000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (5063/50000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (2811/25000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (14739/100000 : ℝ)*pair X i i := by
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have h0 := rectangle_w1386_s3 p A d hA hpa hpb X hX hsign hratio hlower
  have h1 := rectangle_w1386_s4 p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h0 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h0 i h hih).1; nlinarith only [hh,hmain i])
  have h2 := rectangle_w1386_s5 p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h1 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h1 i h hih).1; nlinarith only [hh,hmain i])
  exact h2
end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem solution (p A d : ℝ) (hA : A ≤ 3) (hpa : (4345/1024 : ℝ) ≤ p) (hpb : p ≤ (2173/512 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (156464961/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (797/5000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (5063/50000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (2811/25000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (14739/100000 : ℝ)*pair X i i := by
  exact HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1386_b1 p A d hA hpa hpb X hX hsign hratio hlower

#print axioms solution
