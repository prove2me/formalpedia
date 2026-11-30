-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1283_b3
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T20:24:15.615574+00:00
-- url     : https://prove2.me/submissions/f651fbf9-5060-455f-8a5e-7b5bb97994f5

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
theorem support_rectangle_w1283_box_0 (p : ℝ) (hpa : (2121/512 : ℝ) ≤ p) (hpb : p ≤ (4243/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-1923966909/10000000000 : ℝ)*x 0 + (269618933/500000000 : ℝ)*x 1 + (1348094663/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1923966909/10000000000 : ℝ)^4243 ≤ (11389189699827/100000000000000 : ℝ)^3219 := by
    have hnat : (1923966909 : ℕ)^4243*100000000000000^3219 ≤ 11389189699827^3219*10000000000^4243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1923966909 10000000000 11389189699827 100000000000000 4243 3219 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (269618933/500000000 : ℝ)^4243 ≤ (11076351296031/25000000000000 : ℝ)^3219 := by
    have hnat : (269618933 : ℕ)^4243*25000000000000^3219 ≤ 11076351296031^3219*500000000^4243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      269618933 500000000 11076351296031 25000000000000 4243 3219 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1348094663/2500000000 : ℝ)^4243 ≤ (11076351274371/25000000000000 : ℝ)^3219 := by
    have hnat : (1348094663 : ℕ)^4243*25000000000000^3219 ≤ 11076351274371^3219*2500000000^4243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1348094663 2500000000 11076351274371 25000000000000 4243 3219 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4243/1024 : ℝ)) 4243 3219 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1923966909/10000000000 : ℝ), (269618933/500000000 : ℝ), (1348094663/2500000000 : ℝ)] ![(11389189699827/100000000000000 : ℝ), (11076351296031/25000000000000 : ℝ), (11076351274371/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1923966909/10000000000 : ℝ)|^4243 ≤ (11389189699827/100000000000000 : ℝ)^3219
        have hw : |(-1923966909/10000000000 : ℝ)|=(1923966909/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(269618933/500000000 : ℝ)|^4243 ≤ (11076351296031/25000000000000 : ℝ)^3219
        have hw : |(269618933/500000000 : ℝ)|=(269618933/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1348094663/2500000000 : ℝ)|^4243 ≤ (11076351274371/25000000000000 : ℝ)^3219
        have hw : |(1348094663/2500000000 : ℝ)|=(1348094663/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1283_box_1 (p : ℝ) (hpa : (2121/512 : ℝ) ≤ p) (hpb : p ≤ (4243/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5284203029/10000000000 : ℝ)*x 0 + (-2071853131/10000000000 : ℝ)*x 1 + (2696189309/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5284203029/10000000000 : ℝ)^4243 ≤ (43137618622799/100000000000000 : ℝ)^3219 := by
    have hnat : (5284203029 : ℕ)^4243*100000000000000^3219 ≤ 43137618622799^3219*10000000000^4243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5284203029 10000000000 43137618622799 100000000000000 4243 3219 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2071853131/10000000000 : ℝ)^4243 ≤ (12556976638959/100000000000000 : ℝ)^3219 := by
    have hnat : (2071853131 : ℕ)^4243*100000000000000^3219 ≤ 12556976638959^3219*10000000000^4243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2071853131 10000000000 12556976638959 100000000000000 4243 3219 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2696189309/5000000000 : ℝ)^4243 ≤ (2769087795579/6250000000000 : ℝ)^3219 := by
    have hnat : (2696189309 : ℕ)^4243*6250000000000^3219 ≤ 2769087795579^3219*5000000000^4243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2696189309 5000000000 2769087795579 6250000000000 4243 3219 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4243/1024 : ℝ)) 4243 3219 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5284203029/10000000000 : ℝ), (-2071853131/10000000000 : ℝ), (2696189309/5000000000 : ℝ)] ![(43137618622799/100000000000000 : ℝ), (12556976638959/100000000000000 : ℝ), (2769087795579/6250000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5284203029/10000000000 : ℝ)|^4243 ≤ (43137618622799/100000000000000 : ℝ)^3219
        have hw : |(5284203029/10000000000 : ℝ)|=(5284203029/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2071853131/10000000000 : ℝ)|^4243 ≤ (12556976638959/100000000000000 : ℝ)^3219
        have hw : |(-2071853131/10000000000 : ℝ)|=(2071853131/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2696189309/5000000000 : ℝ)|^4243 ≤ (2769087795579/6250000000000 : ℝ)^3219
        have hw : |(2696189309/5000000000 : ℝ)|=(2696189309/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1283_box_2 (p : ℝ) (hpa : (2121/512 : ℝ) ≤ p) (hpb : p ≤ (4243/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (211368119/400000000 : ℝ)*x 0 + (5392378681/10000000000 : ℝ)*x 1 + (-2071853117/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (211368119/400000000 : ℝ)^4243 ≤ (43137618041737/100000000000000 : ℝ)^3219 := by
    have hnat : (211368119 : ℕ)^4243*100000000000000^3219 ≤ 43137618041737^3219*400000000^4243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      211368119 400000000 43137618041737 100000000000000 4243 3219 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5392378681/10000000000 : ℝ)^4243 ≤ (22152702705777/50000000000000 : ℝ)^3219 := by
    have hnat : (5392378681 : ℕ)^4243*50000000000000^3219 ≤ 22152702705777^3219*10000000000^4243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5392378681 10000000000 22152702705777 50000000000000 4243 3219 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2071853117/10000000000 : ℝ)^4243 ≤ (12556976527117/100000000000000 : ℝ)^3219 := by
    have hnat : (2071853117 : ℕ)^4243*100000000000000^3219 ≤ 12556976527117^3219*10000000000^4243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2071853117 10000000000 12556976527117 100000000000000 4243 3219 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4243/1024 : ℝ)) 4243 3219 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(211368119/400000000 : ℝ), (5392378681/10000000000 : ℝ), (-2071853117/10000000000 : ℝ)] ![(43137618041737/100000000000000 : ℝ), (22152702705777/50000000000000 : ℝ), (12556976527117/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(211368119/400000000 : ℝ)|^4243 ≤ (43137618041737/100000000000000 : ℝ)^3219
        have hw : |(211368119/400000000 : ℝ)|=(211368119/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5392378681/10000000000 : ℝ)|^4243 ≤ (22152702705777/50000000000000 : ℝ)^3219
        have hw : |(5392378681/10000000000 : ℝ)|=(5392378681/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2071853117/10000000000 : ℝ)|^4243 ≤ (12556976527117/100000000000000 : ℝ)^3219
        have hw : |(-2071853117/10000000000 : ℝ)|=(2071853117/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1283_box_3 (p : ℝ) (hpa : (2121/512 : ℝ) ≤ p) (hpb : p ≤ (4243/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (898388877/2000000000 : ℝ)*x 0 + (854297787/2000000000 : ℝ)*x 1 + (4271488937/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (898388877/2000000000 : ℝ)^4243 ≤ (17411646864127/50000000000000 : ℝ)^3219 := by
    have hnat : (898388877 : ℕ)^4243*50000000000000^3219 ≤ 17411646864127^3219*2000000000^4243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      898388877 2000000000 17411646864127 50000000000000 4243 3219 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (854297787/2000000000 : ℝ)^4243 ≤ (8147088279231/25000000000000 : ℝ)^3219 := by
    have hnat : (854297787 : ℕ)^4243*25000000000000^3219 ≤ 8147088279231^3219*2000000000^4243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      854297787 2000000000 8147088279231 25000000000000 4243 3219 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4271488937/10000000000 : ℝ)^4243 ≤ (8147088284259/25000000000000 : ℝ)^3219 := by
    have hnat : (4271488937 : ℕ)^4243*25000000000000^3219 ≤ 8147088284259^3219*10000000000^4243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4271488937 10000000000 8147088284259 25000000000000 4243 3219 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4243/1024 : ℝ)) 4243 3219 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(898388877/2000000000 : ℝ), (854297787/2000000000 : ℝ), (4271488937/10000000000 : ℝ)] ![(17411646864127/50000000000000 : ℝ), (8147088279231/25000000000000 : ℝ), (8147088284259/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(898388877/2000000000 : ℝ)|^4243 ≤ (17411646864127/50000000000000 : ℝ)^3219
        have hw : |(898388877/2000000000 : ℝ)|=(898388877/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(854297787/2000000000 : ℝ)|^4243 ≤ (8147088279231/25000000000000 : ℝ)^3219
        have hw : |(854297787/2000000000 : ℝ)|=(854297787/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4271488937/10000000000 : ℝ)|^4243 ≤ (8147088284259/25000000000000 : ℝ)^3219
        have hw : |(4271488937/10000000000 : ℝ)|=(4271488937/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1283_box_4 (p : ℝ) (hpa : (2121/512 : ℝ) ≤ p) (hpb : p ≤ (4243/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-283866459/1250000000 : ℝ)*x 0 + (1315862041/2500000000 : ℝ)*x 1 + (5263446897/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (283866459/1250000000 : ℝ)^4243 ≤ (283423173703/2000000000000 : ℝ)^3219 := by
    have hnat : (283866459 : ℕ)^4243*2000000000000^3219 ≤ 283423173703^3219*1250000000^4243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      283866459 1250000000 283423173703 2000000000000 4243 3219 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1315862041/2500000000 : ℝ)^4243 ≤ (10728606864807/25000000000000 : ℝ)^3219 := by
    have hnat : (1315862041 : ℕ)^4243*25000000000000^3219 ≤ 10728606864807^3219*2500000000^4243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1315862041 2500000000 10728606864807 25000000000000 4243 3219 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5263446897/10000000000 : ℝ)^4243 ≤ (42914413842849/100000000000000 : ℝ)^3219 := by
    have hnat : (5263446897 : ℕ)^4243*100000000000000^3219 ≤ 42914413842849^3219*10000000000^4243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5263446897 10000000000 42914413842849 100000000000000 4243 3219 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4243/1024 : ℝ)) 4243 3219 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-283866459/1250000000 : ℝ), (1315862041/2500000000 : ℝ), (5263446897/10000000000 : ℝ)] ![(283423173703/2000000000000 : ℝ), (10728606864807/25000000000000 : ℝ), (42914413842849/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-283866459/1250000000 : ℝ)|^4243 ≤ (283423173703/2000000000000 : ℝ)^3219
        have hw : |(-283866459/1250000000 : ℝ)|=(283866459/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1315862041/2500000000 : ℝ)|^4243 ≤ (10728606864807/25000000000000 : ℝ)^3219
        have hw : |(1315862041/2500000000 : ℝ)|=(1315862041/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5263446897/10000000000 : ℝ)|^4243 ≤ (42914413842849/100000000000000 : ℝ)^3219
        have hw : |(5263446897/10000000000 : ℝ)|=(5263446897/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1283_box_5 (p : ℝ) (hpa : (2121/512 : ℝ) ≤ p) (hpb : p ≤ (4243/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5374991097/10000000000 : ℝ)*x 0 + (-212315067/1000000000 : ℝ)*x 1 + (2631723797/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5374991097/10000000000 : ℝ)^4243 ≤ (11029298638831/25000000000000 : ℝ)^3219 := by
    have hnat : (5374991097 : ℕ)^4243*25000000000000^3219 ≤ 11029298638831^3219*10000000000^4243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5374991097 10000000000 11029298638831 25000000000000 4243 3219 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (212315067/1000000000 : ℝ)^4243 ≤ (12968384089409/100000000000000 : ℝ)^3219 := by
    have hnat : (212315067 : ℕ)^4243*100000000000000^3219 ≤ 12968384089409^3219*1000000000^4243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      212315067 1000000000 12968384089409 100000000000000 4243 3219 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2631723797/5000000000 : ℝ)^4243 ≤ (4291442133347/10000000000000 : ℝ)^3219 := by
    have hnat : (2631723797 : ℕ)^4243*10000000000000^3219 ≤ 4291442133347^3219*5000000000^4243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2631723797 5000000000 4291442133347 10000000000000 4243 3219 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4243/1024 : ℝ)) 4243 3219 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5374991097/10000000000 : ℝ), (-212315067/1000000000 : ℝ), (2631723797/5000000000 : ℝ)] ![(11029298638831/25000000000000 : ℝ), (12968384089409/100000000000000 : ℝ), (4291442133347/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5374991097/10000000000 : ℝ)|^4243 ≤ (11029298638831/25000000000000 : ℝ)^3219
        have hw : |(5374991097/10000000000 : ℝ)|=(5374991097/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-212315067/1000000000 : ℝ)|^4243 ≤ (12968384089409/100000000000000 : ℝ)^3219
        have hw : |(-212315067/1000000000 : ℝ)|=(212315067/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2631723797/5000000000 : ℝ)|^4243 ≤ (4291442133347/10000000000000 : ℝ)^3219
        have hw : |(2631723797/5000000000 : ℝ)|=(2631723797/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1283_box_6 (p : ℝ) (hpa : (2121/512 : ℝ) ≤ p) (hpb : p ≤ (4243/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5374990291/10000000000 : ℝ)*x 0 + (1315862017/2500000000 : ℝ)*x 1 + (-1061575561/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5374990291/10000000000 : ℝ)^4243 ≤ (44117185835309/100000000000000 : ℝ)^3219 := by
    have hnat : (5374990291 : ℕ)^4243*100000000000000^3219 ≤ 44117185835309^3219*10000000000^4243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5374990291 10000000000 44117185835309 100000000000000 4243 3219 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1315862017/2500000000 : ℝ)^4243 ≤ (21457213213761/50000000000000 : ℝ)^3219 := by
    have hnat : (1315862017 : ℕ)^4243*50000000000000^3219 ≤ 21457213213761^3219*2500000000^4243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1315862017 2500000000 21457213213761 50000000000000 4243 3219 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1061575561/5000000000 : ℝ)^4243 ≤ (6484193864261/50000000000000 : ℝ)^3219 := by
    have hnat : (1061575561 : ℕ)^4243*50000000000000^3219 ≤ 6484193864261^3219*5000000000^4243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1061575561 5000000000 6484193864261 50000000000000 4243 3219 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4243/1024 : ℝ)) 4243 3219 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5374990291/10000000000 : ℝ), (1315862017/2500000000 : ℝ), (-1061575561/5000000000 : ℝ)] ![(44117185835309/100000000000000 : ℝ), (21457213213761/50000000000000 : ℝ), (6484193864261/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5374990291/10000000000 : ℝ)|^4243 ≤ (44117185835309/100000000000000 : ℝ)^3219
        have hw : |(5374990291/10000000000 : ℝ)|=(5374990291/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1315862017/2500000000 : ℝ)|^4243 ≤ (21457213213761/50000000000000 : ℝ)^3219
        have hw : |(1315862017/2500000000 : ℝ)|=(1315862017/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1061575561/5000000000 : ℝ)|^4243 ≤ (6484193864261/50000000000000 : ℝ)^3219
        have hw : |(-1061575561/5000000000 : ℝ)|=(1061575561/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1283_box_7 (p : ℝ) (hpa : (2121/512 : ℝ) ≤ p) (hpb : p ≤ (4243/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (4191799007/10000000000 : ℝ)*x 0 + (2210752743/5000000000 : ℝ)*x 1 + (2210753191/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4191799007/10000000000 : ℝ)^4243 ≤ (7947340265699/25000000000000 : ℝ)^3219 := by
    have hnat : (4191799007 : ℕ)^4243*25000000000000^3219 ≤ 7947340265699^3219*10000000000^4243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4191799007 10000000000 7947340265699 25000000000000 4243 3219 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2210752743/5000000000 : ℝ)^4243 ≤ (34105314907881/100000000000000 : ℝ)^3219 := by
    have hnat : (2210752743 : ℕ)^4243*100000000000000^3219 ≤ 34105314907881^3219*5000000000^4243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2210752743 5000000000 34105314907881 100000000000000 4243 3219 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2210753191/5000000000 : ℝ)^4243 ≤ (34105324017747/100000000000000 : ℝ)^3219 := by
    have hnat : (2210753191 : ℕ)^4243*100000000000000^3219 ≤ 34105324017747^3219*5000000000^4243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2210753191 5000000000 34105324017747 100000000000000 4243 3219 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4243/1024 : ℝ)) 4243 3219 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4191799007/10000000000 : ℝ), (2210752743/5000000000 : ℝ), (2210753191/5000000000 : ℝ)] ![(7947340265699/25000000000000 : ℝ), (34105314907881/100000000000000 : ℝ), (34105324017747/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4191799007/10000000000 : ℝ)|^4243 ≤ (7947340265699/25000000000000 : ℝ)^3219
        have hw : |(4191799007/10000000000 : ℝ)|=(4191799007/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2210752743/5000000000 : ℝ)|^4243 ≤ (34105314907881/100000000000000 : ℝ)^3219
        have hw : |(2210752743/5000000000 : ℝ)|=(2210752743/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2210753191/5000000000 : ℝ)|^4243 ≤ (34105324017747/100000000000000 : ℝ)^3219
        have hw : |(2210753191/5000000000 : ℝ)|=(2210753191/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1283_box_8 (p : ℝ) (hpa : (2121/512 : ℝ) ≤ p) (hpb : p ≤ (4243/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-2198238859/10000000000 : ℝ)*x 0 + (5174975891/10000000000 : ℝ)*x 1 + (1081283789/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2198238859/10000000000 : ℝ)^4243 ≤ (2715260598739/20000000000000 : ℝ)^3219 := by
    have hnat : (2198238859 : ℕ)^4243*20000000000000^3219 ≤ 2715260598739^3219*10000000000^4243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2198238859 10000000000 2715260598739 20000000000000 4243 3219 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5174975891/10000000000 : ℝ)^4243 ≤ (1311442893753/3125000000000 : ℝ)^3219 := by
    have hnat : (5174975891 : ℕ)^4243*3125000000000^3219 ≤ 1311442893753^3219*10000000000^4243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5174975891 10000000000 1311442893753 3125000000000 4243 3219 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1081283789/2000000000 : ℝ)^4243 ≤ (11114381095263/25000000000000 : ℝ)^3219 := by
    have hnat : (1081283789 : ℕ)^4243*25000000000000^3219 ≤ 11114381095263^3219*2000000000^4243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1081283789 2000000000 11114381095263 25000000000000 4243 3219 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4243/1024 : ℝ)) 4243 3219 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-2198238859/10000000000 : ℝ), (5174975891/10000000000 : ℝ), (1081283789/2000000000 : ℝ)] ![(2715260598739/20000000000000 : ℝ), (1311442893753/3125000000000 : ℝ), (11114381095263/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-2198238859/10000000000 : ℝ)|^4243 ≤ (2715260598739/20000000000000 : ℝ)^3219
        have hw : |(-2198238859/10000000000 : ℝ)|=(2198238859/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5174975891/10000000000 : ℝ)|^4243 ≤ (1311442893753/3125000000000 : ℝ)^3219
        have hw : |(5174975891/10000000000 : ℝ)|=(5174975891/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1081283789/2000000000 : ℝ)|^4243 ≤ (11114381095263/25000000000000 : ℝ)^3219
        have hw : |(1081283789/2000000000 : ℝ)|=(1081283789/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1283_box_9 (p : ℝ) (hpa : (2121/512 : ℝ) ≤ p) (hpb : p ≤ (4243/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5274310727/10000000000 : ℝ)*x 0 + (-2066130657/10000000000 : ℝ)*x 1 + (2703208969/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5274310727/10000000000 : ℝ)^4243 ≤ (43031205128997/100000000000000 : ℝ)^3219 := by
    have hnat : (5274310727 : ℕ)^4243*100000000000000^3219 ≤ 43031205128997^3219*10000000000^4243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5274310727 10000000000 43031205128997 100000000000000 4243 3219 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2066130657/10000000000 : ℝ)^4243 ≤ (6255640694859/50000000000000 : ℝ)^3219 := by
    have hnat : (2066130657 : ℕ)^4243*50000000000000^3219 ≤ 6255640694859^3219*10000000000^4243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2066130657 10000000000 6255640694859 50000000000000 4243 3219 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2703208969/5000000000 : ℝ)^4243 ≤ (44457513466219/100000000000000 : ℝ)^3219 := by
    have hnat : (2703208969 : ℕ)^4243*100000000000000^3219 ≤ 44457513466219^3219*5000000000^4243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2703208969 5000000000 44457513466219 100000000000000 4243 3219 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4243/1024 : ℝ)) 4243 3219 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5274310727/10000000000 : ℝ), (-2066130657/10000000000 : ℝ), (2703208969/5000000000 : ℝ)] ![(43031205128997/100000000000000 : ℝ), (6255640694859/50000000000000 : ℝ), (44457513466219/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5274310727/10000000000 : ℝ)|^4243 ≤ (43031205128997/100000000000000 : ℝ)^3219
        have hw : |(5274310727/10000000000 : ℝ)|=(5274310727/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2066130657/10000000000 : ℝ)|^4243 ≤ (6255640694859/50000000000000 : ℝ)^3219
        have hw : |(-2066130657/10000000000 : ℝ)|=(2066130657/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2703208969/5000000000 : ℝ)|^4243 ≤ (44457513466219/100000000000000 : ℝ)^3219
        have hw : |(2703208969/5000000000 : ℝ)|=(2703208969/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1283_box_10 (p : ℝ) (hpa : (2121/512 : ℝ) ≤ p) (hpb : p ≤ (4243/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (2637155889/5000000000 : ℝ)*x 0 + (5406417299/10000000000 : ℝ)*x 1 + (-206613011/1000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2637155889/5000000000 : ℝ)^4243 ≤ (21515608215723/50000000000000 : ℝ)^3219 := by
    have hnat : (2637155889 : ℕ)^4243*50000000000000^3219 ≤ 21515608215723^3219*5000000000^4243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2637155889 5000000000 21515608215723 50000000000000 4243 3219 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5406417299/10000000000 : ℝ)^4243 ≤ (11114376635031/25000000000000 : ℝ)^3219 := by
    have hnat : (5406417299 : ℕ)^4243*25000000000000^3219 ≤ 11114376635031^3219*10000000000^4243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5406417299 10000000000 11114376635031 25000000000000 4243 3219 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (206613011/1000000000 : ℝ)^4243 ≤ (6255638511861/50000000000000 : ℝ)^3219 := by
    have hnat : (206613011 : ℕ)^4243*50000000000000^3219 ≤ 6255638511861^3219*1000000000^4243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      206613011 1000000000 6255638511861 50000000000000 4243 3219 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4243/1024 : ℝ)) 4243 3219 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2637155889/5000000000 : ℝ), (5406417299/10000000000 : ℝ), (-206613011/1000000000 : ℝ)] ![(21515608215723/50000000000000 : ℝ), (11114376635031/25000000000000 : ℝ), (6255638511861/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2637155889/5000000000 : ℝ)|^4243 ≤ (21515608215723/50000000000000 : ℝ)^3219
        have hw : |(2637155889/5000000000 : ℝ)|=(2637155889/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5406417299/10000000000 : ℝ)|^4243 ≤ (11114376635031/25000000000000 : ℝ)^3219
        have hw : |(5406417299/10000000000 : ℝ)|=(5406417299/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-206613011/1000000000 : ℝ)|^4243 ≤ (6255638511861/50000000000000 : ℝ)^3219
        have hw : |(-206613011/1000000000 : ℝ)|=(206613011/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1283_box_11 (p : ℝ) (hpa : (2121/512 : ℝ) ≤ p) (hpb : p ≤ (4243/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (904813689/2000000000 : ℝ)*x 0 + (851027781/2000000000 : ℝ)*x 1 + (4255139519/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (904813689/2000000000 : ℝ)^4243 ≤ (35151926508689/100000000000000 : ℝ)^3219 := by
    have hnat : (904813689 : ℕ)^4243*100000000000000^3219 ≤ 35151926508689^3219*2000000000^4243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      904813689 2000000000 35151926508689 100000000000000 4243 3219 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (851027781/2000000000 : ℝ)^4243 ≤ (8106008412347/25000000000000 : ℝ)^3219 := by
    have hnat : (851027781 : ℕ)^4243*25000000000000^3219 ≤ 8106008412347^3219*2000000000^4243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      851027781 2000000000 8106008412347 25000000000000 4243 3219 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4255139519/10000000000 : ℝ)^4243 ≤ (6484807963277/20000000000000 : ℝ)^3219 := by
    have hnat : (4255139519 : ℕ)^4243*20000000000000^3219 ≤ 6484807963277^3219*10000000000^4243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4255139519 10000000000 6484807963277 20000000000000 4243 3219 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4243/1024 : ℝ)) 4243 3219 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(904813689/2000000000 : ℝ), (851027781/2000000000 : ℝ), (4255139519/10000000000 : ℝ)] ![(35151926508689/100000000000000 : ℝ), (8106008412347/25000000000000 : ℝ), (6484807963277/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(904813689/2000000000 : ℝ)|^4243 ≤ (35151926508689/100000000000000 : ℝ)^3219
        have hw : |(904813689/2000000000 : ℝ)|=(904813689/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(851027781/2000000000 : ℝ)|^4243 ≤ (8106008412347/25000000000000 : ℝ)^3219
        have hw : |(851027781/2000000000 : ℝ)|=(851027781/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4255139519/10000000000 : ℝ)|^4243 ≤ (6484807963277/20000000000000 : ℝ)^3219
        have hw : |(4255139519/10000000000 : ℝ)|=(4255139519/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1283_box_12 (p : ℝ) (hpa : (2121/512 : ℝ) ≤ p) (hpb : p ≤ (4243/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-998559157/5000000000 : ℝ)*x 0 + (5478503837/10000000000 : ℝ)*x 1 + (164138581/312500000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (998559157/5000000000 : ℝ)^4243 ≤ (747712106999/6250000000000 : ℝ)^3219 := by
    have hnat : (998559157 : ℕ)^4243*6250000000000^3219 ≤ 747712106999^3219*5000000000^4243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      998559157 5000000000 747712106999 6250000000000 4243 3219 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5478503837/10000000000 : ℝ)^4243 ≤ (4524050165837/10000000000000 : ℝ)^3219 := by
    have hnat : (5478503837 : ℕ)^4243*10000000000000^3219 ≤ 4524050165837^3219*10000000000^4243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5478503837 10000000000 4524050165837 10000000000000 4243 3219 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (164138581/312500000 : ℝ)^4243 ≤ (8559220923633/20000000000000 : ℝ)^3219 := by
    have hnat : (164138581 : ℕ)^4243*20000000000000^3219 ≤ 8559220923633^3219*312500000^4243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      164138581 312500000 8559220923633 20000000000000 4243 3219 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4243/1024 : ℝ)) 4243 3219 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-998559157/5000000000 : ℝ), (5478503837/10000000000 : ℝ), (164138581/312500000 : ℝ)] ![(747712106999/6250000000000 : ℝ), (4524050165837/10000000000000 : ℝ), (8559220923633/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-998559157/5000000000 : ℝ)|^4243 ≤ (747712106999/6250000000000 : ℝ)^3219
        have hw : |(-998559157/5000000000 : ℝ)|=(998559157/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5478503837/10000000000 : ℝ)|^4243 ≤ (4524050165837/10000000000000 : ℝ)^3219
        have hw : |(5478503837/10000000000 : ℝ)|=(5478503837/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(164138581/312500000 : ℝ)|^4243 ≤ (8559220923633/20000000000000 : ℝ)^3219
        have hw : |(164138581/312500000 : ℝ)|=(164138581/312500000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1283_box_13 (p : ℝ) (hpa : (2121/512 : ℝ) ≤ p) (hpb : p ≤ (4243/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (33642143/62500000 : ℝ)*x 0 + (-2127426261/10000000000 : ℝ)*x 1 + (5252434361/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (33642143/62500000 : ℝ)^4243 ≤ (44201079375629/100000000000000 : ℝ)^3219 := by
    have hnat : (33642143 : ℕ)^4243*100000000000000^3219 ≤ 44201079375629^3219*62500000^4243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      33642143 62500000 44201079375629 100000000000000 4243 3219 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2127426261/10000000000 : ℝ)^4243 ≤ (13002818470369/100000000000000 : ℝ)^3219 := by
    have hnat : (2127426261 : ℕ)^4243*100000000000000^3219 ≤ 13002818470369^3219*10000000000^4243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2127426261 10000000000 13002818470369 100000000000000 4243 3219 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5252434361/10000000000 : ℝ)^4243 ≤ (21398051068637/50000000000000 : ℝ)^3219 := by
    have hnat : (5252434361 : ℕ)^4243*50000000000000^3219 ≤ 21398051068637^3219*10000000000^4243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5252434361 10000000000 21398051068637 50000000000000 4243 3219 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4243/1024 : ℝ)) 4243 3219 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(33642143/62500000 : ℝ), (-2127426261/10000000000 : ℝ), (5252434361/10000000000 : ℝ)] ![(44201079375629/100000000000000 : ℝ), (13002818470369/100000000000000 : ℝ), (21398051068637/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(33642143/62500000 : ℝ)|^4243 ≤ (44201079375629/100000000000000 : ℝ)^3219
        have hw : |(33642143/62500000 : ℝ)|=(33642143/62500000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2127426261/10000000000 : ℝ)|^4243 ≤ (13002818470369/100000000000000 : ℝ)^3219
        have hw : |(-2127426261/10000000000 : ℝ)|=(2127426261/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5252434361/10000000000 : ℝ)|^4243 ≤ (21398051068637/50000000000000 : ℝ)^3219
        have hw : |(5252434361/10000000000 : ℝ)|=(5252434361/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1283_box_14 (p : ℝ) (hpa : (2121/512 : ℝ) ≤ p) (hpb : p ≤ (4243/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5382742803/10000000000 : ℝ)*x 0 + (2626217297/5000000000 : ℝ)*x 1 + (-425485211/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5382742803/10000000000 : ℝ)^4243 ≤ (44201078542193/100000000000000 : ℝ)^3219 := by
    have hnat : (5382742803 : ℕ)^4243*100000000000000^3219 ≤ 44201078542193^3219*10000000000^4243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5382742803 10000000000 44201078542193 100000000000000 4243 3219 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2626217297/5000000000 : ℝ)^4243 ≤ (8559220927929/20000000000000 : ℝ)^3219 := by
    have hnat : (2626217297 : ℕ)^4243*20000000000000^3219 ≤ 8559220927929^3219*5000000000^4243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2626217297 5000000000 8559220927929 20000000000000 4243 3219 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (425485211/2000000000 : ℝ)^4243 ≤ (6501408405387/50000000000000 : ℝ)^3219 := by
    have hnat : (425485211 : ℕ)^4243*50000000000000^3219 ≤ 6501408405387^3219*2000000000^4243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      425485211 2000000000 6501408405387 50000000000000 4243 3219 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4243/1024 : ℝ)) 4243 3219 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5382742803/10000000000 : ℝ), (2626217297/5000000000 : ℝ), (-425485211/2000000000 : ℝ)] ![(44201078542193/100000000000000 : ℝ), (8559220927929/20000000000000 : ℝ), (6501408405387/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5382742803/10000000000 : ℝ)|^4243 ≤ (44201078542193/100000000000000 : ℝ)^3219
        have hw : |(5382742803/10000000000 : ℝ)|=(5382742803/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2626217297/5000000000 : ℝ)|^4243 ≤ (8559220927929/20000000000000 : ℝ)^3219
        have hw : |(2626217297/5000000000 : ℝ)|=(2626217297/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-425485211/2000000000 : ℝ)|^4243 ≤ (6501408405387/50000000000000 : ℝ)^3219
        have hw : |(-425485211/2000000000 : ℝ)|=(425485211/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1283_box_15 (p : ℝ) (hpa : (2121/512 : ℝ) ≤ p) (hpb : p ≤ (4243/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (1041428569/2500000000 : ℝ)*x 0 + (4434310577/10000000000 : ℝ)*x 1 + (4434309857/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1041428569/2500000000 : ℝ)^4243 ≤ (15764436120683/50000000000000 : ℝ)^3219 := by
    have hnat : (1041428569 : ℕ)^4243*50000000000000^3219 ≤ 15764436120683^3219*2500000000^4243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1041428569 2500000000 15764436120683 50000000000000 4243 3219 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4434310577/10000000000 : ℝ)^4243 ≤ (17117783768131/50000000000000 : ℝ)^3219 := by
    have hnat : (4434310577 : ℕ)^4243*50000000000000^3219 ≤ 17117783768131^3219*10000000000^4243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4434310577 10000000000 17117783768131 50000000000000 4243 3219 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4434309857/10000000000 : ℝ)^4243 ≤ (34235560209097/100000000000000 : ℝ)^3219 := by
    have hnat : (4434309857 : ℕ)^4243*100000000000000^3219 ≤ 34235560209097^3219*10000000000^4243 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4434309857 10000000000 34235560209097 100000000000000 4243 3219 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4243/1024 : ℝ)) 4243 3219 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1041428569/2500000000 : ℝ), (4434310577/10000000000 : ℝ), (4434309857/10000000000 : ℝ)] ![(15764436120683/50000000000000 : ℝ), (17117783768131/50000000000000 : ℝ), (34235560209097/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1041428569/2500000000 : ℝ)|^4243 ≤ (15764436120683/50000000000000 : ℝ)^3219
        have hw : |(1041428569/2500000000 : ℝ)|=(1041428569/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4434310577/10000000000 : ℝ)|^4243 ≤ (17117783768131/50000000000000 : ℝ)^3219
        have hw : |(4434310577/10000000000 : ℝ)|=(4434310577/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4434309857/10000000000 : ℝ)|^4243 ≤ (34235560209097/100000000000000 : ℝ)^3219
        have hw : |(4434309857/10000000000 : ℝ)|=(4434309857/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1283_box (p A d : ℝ) (hA : A ≤ 3) (hpa : (2121/512 : ℝ) ≤ p) (hpb : p ≤ (4243/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (152408579/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2933/20000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (2201/20000 : ℝ)*pair X i i ≤ pair X i h) :
    -(62837/100000 : ℝ) ≤ X 0 0 ∧ X 0 0 ≤ -(14707/25000 : ℝ) ∧ (39801/50000 : ℝ) ≤ X 0 1 ∧ X 0 1 ≤ (84119/100000 : ℝ) := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (2933/20000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (2201/20000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (2933/20000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (2201/20000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (2933/20000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (2201/20000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (2933/20000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (2201/20000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (2933/20000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (2201/20000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (2933/20000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (2201/20000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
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
  have hpowlo : (2201/20000 : ℝ) ^ (2121/512 : ℝ) ≤ (2677021764915717/25000000000000000000 : ℝ) := by
    have hpowers : (2201/20000 : ℝ)^2121 ≤ (2677021764915717/25000000000000000000 : ℝ)^512 := by
      have hnat : (2201 : ℕ)^2121*25000000000000000000^512 ≤ 2677021764915717^512*20000^2121 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2201 20000 2677021764915717 25000000000000000000 2121 512 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (2201/20000 : ℝ)) (X := (2677021764915717/25000000000000000000 : ℝ)) (by norm_num) (by norm_num) 2121 512 (by norm_num) hpowers
    exact h
  have hpowhi : (2933/20000 : ℝ) ^ (2121/512 : ℝ) ≤ (35176962002211851/100000000000000000000 : ℝ) := by
    have hpowers : (2933/20000 : ℝ)^2121 ≤ (35176962002211851/100000000000000000000 : ℝ)^512 := by
      have hnat : (2933 : ℕ)^2121*100000000000000000000^512 ≤ 35176962002211851^512*20000^2121 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2933 20000 35176962002211851 100000000000000000000 2121 512 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (2933/20000 : ℝ)) (X := (35176962002211851/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 2121 512 (by norm_num) hpowers
    exact h
  have hcorner00 : (12502677021764915717/12500000000000000000 : ℝ) ≤ (2000103386992411/2000000000000000 : ℝ) ^ (2121/512 : ℝ) := by
    have hpowers : (12502677021764915717/12500000000000000000 : ℝ)^512 ≤ (2000103386992411/2000000000000000 : ℝ)^2121 := by
      have hnat : (12502677021764915717 : ℕ)^512*2000000000000000^2121 ≤ 2000103386992411^2121*12500000000000000000^512 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        12502677021764915717 12500000000000000000 2000103386992411 2000000000000000 512 2121 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2000103386992411/2000000000000000 : ℝ)) (X := (12502677021764915717/12500000000000000000 : ℝ)) (by norm_num) 2121 512 (by norm_num) hpowers
    exact h
  have hcorner10 : (100045885049061874719/100000000000000000000 : ℝ) ≤ (5000553726011351/5000000000000000 : ℝ) ^ (2121/512 : ℝ) := by
    have hpowers : (100045885049061874719/100000000000000000000 : ℝ)^512 ≤ (5000553726011351/5000000000000000 : ℝ)^2121 := by
      have hnat : (100045885049061874719 : ℕ)^512*5000000000000000^2121 ≤ 5000553726011351^2121*100000000000000000000^512 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        100045885049061874719 100000000000000000000 5000553726011351 5000000000000000 512 2121 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5000553726011351/5000000000000000 : ℝ)) (X := (100045885049061874719/100000000000000000000 : ℝ)) (by norm_num) 2121 512 (by norm_num) hpowers
    exact h
  have hcorner11 : (50035176962002211851/50000000000000000000 : ℝ) ≤ (10001697969083349/10000000000000000 : ℝ) ^ (2121/512 : ℝ) := by
    have hpowers : (50035176962002211851/50000000000000000000 : ℝ)^512 ≤ (10001697969083349/10000000000000000 : ℝ)^2121 := by
      have hnat : (50035176962002211851 : ℕ)^512*10000000000000000^2121 ≤ 10001697969083349^2121*50000000000000000000^512 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50035176962002211851 50000000000000000000 10001697969083349 10000000000000000 512 2121 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10001697969083349/10000000000000000 : ℝ)) (X := (50035176962002211851/50000000000000000000 : ℝ)) (by norm_num) 2121 512 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(2677021764915717/25000000000000000000 : ℝ) ≤ ((3658889470145628083/3660000000000000000 : ℝ)+2*(590517060647/366000000000000 : ℝ)*(2201/20000 : ℝ))^(2121/512 : ℝ) := by
    rw [show (3658889470145628083/3660000000000000000 : ℝ)+2*(590517060647/366000000000000 : ℝ)*(2201/20000 : ℝ)=(2000103386992411/2000000000000000 : ℝ) by norm_num, show 1+2*(2677021764915717/25000000000000000000 : ℝ)=(12502677021764915717/12500000000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(35176962002211851/100000000000000000000 : ℝ)+(2677021764915717/25000000000000000000 : ℝ) ≤ ((3658889470145628083/3660000000000000000 : ℝ)+(590517060647/366000000000000 : ℝ)*((2933/20000 : ℝ)+(2201/20000 : ℝ)))^(2121/512 : ℝ) := by
    rw [show (3658889470145628083/3660000000000000000 : ℝ)+(590517060647/366000000000000 : ℝ)*((2933/20000 : ℝ)+(2201/20000 : ℝ))=(5000553726011351/5000000000000000 : ℝ) by norm_num, show 1+(35176962002211851/100000000000000000000 : ℝ)+(2677021764915717/25000000000000000000 : ℝ)=(100045885049061874719/100000000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(35176962002211851/100000000000000000000 : ℝ) ≤ ((3658889470145628083/3660000000000000000 : ℝ)+2*(590517060647/366000000000000 : ℝ)*(2933/20000 : ℝ))^(2121/512 : ℝ) := by
    rw [show (3658889470145628083/3660000000000000000 : ℝ)+2*(590517060647/366000000000000 : ℝ)*(2933/20000 : ℝ)=(10001697969083349/10000000000000000 : ℝ) by norm_num, show 1+2*(35176962002211851/100000000000000000000 : ℝ)=(50035176962002211851/50000000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (3658889470145628083/3660000000000000000 : ℝ)*(X 1 0+X 2 0)+(590517060647/366000000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (2121/512 : ℝ)) (lo := (2201/20000 : ℝ)) (hi := (2933/20000 : ℝ)) (c := (3658889470145628083/3660000000000000000 : ℝ)) (alpha := (590517060647/366000000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (3658889470145628083/3660000000000000000 : ℝ)*(X 0 1+X 2 1)+(590517060647/366000000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (2121/512 : ℝ)) (lo := (2201/20000 : ℝ)) (hi := (2933/20000 : ℝ)) (c := (3658889470145628083/3660000000000000000 : ℝ)) (alpha := (590517060647/366000000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (3658889470145628083/3660000000000000000 : ℝ)*(X 0 2+X 1 2)+(590517060647/366000000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (2121/512 : ℝ)) (lo := (2201/20000 : ℝ)) (hi := (2933/20000 : ℝ)) (c := (3658889470145628083/3660000000000000000 : ℝ)) (alpha := (590517060647/366000000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-1923966909/10000000000 : ℝ)*X 0 0+(269618933/500000000 : ℝ)*X 0 1+(1348094663/2500000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1283_box_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((5284203029/10000000000 : ℝ)*X 1 0+(-2071853131/10000000000 : ℝ)*X 1 1+(2696189309/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1283_box_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((211368119/400000000 : ℝ)*X 2 0+(5392378681/10000000000 : ℝ)*X 2 1+(-2071853117/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1283_box_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((898388877/2000000000 : ℝ)*X 0 0+(854297787/2000000000 : ℝ)*X 0 1+(4271488937/10000000000 : ℝ)*X 0 2+(898388877/2000000000 : ℝ)*X 1 0+(854297787/2000000000 : ℝ)*X 1 1+(4271488937/10000000000 : ℝ)*X 1 2+(898388877/2000000000 : ℝ)*X 2 0+(854297787/2000000000 : ℝ)*X 2 1+(4271488937/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1283_box_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-283866459/1250000000 : ℝ)*X 0 0+(1315862041/2500000000 : ℝ)*X 0 1+(5263446897/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1283_box_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((5374991097/10000000000 : ℝ)*X 1 0+(-212315067/1000000000 : ℝ)*X 1 1+(2631723797/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1283_box_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((5374990291/10000000000 : ℝ)*X 2 0+(1315862017/2500000000 : ℝ)*X 2 1+(-1061575561/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1283_box_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((4191799007/10000000000 : ℝ)*X 0 0+(2210752743/5000000000 : ℝ)*X 0 1+(2210753191/5000000000 : ℝ)*X 0 2+(4191799007/10000000000 : ℝ)*X 1 0+(2210752743/5000000000 : ℝ)*X 1 1+(2210753191/5000000000 : ℝ)*X 1 2+(4191799007/10000000000 : ℝ)*X 2 0+(2210752743/5000000000 : ℝ)*X 2 1+(2210753191/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1283_box_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp8 : ((-2198238859/10000000000 : ℝ)*X 0 0+(5174975891/10000000000 : ℝ)*X 0 1+(1081283789/2000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1283_box_8 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp9 : ((5274310727/10000000000 : ℝ)*X 1 0+(-2066130657/10000000000 : ℝ)*X 1 1+(2703208969/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1283_box_9 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp10 : ((2637155889/5000000000 : ℝ)*X 2 0+(5406417299/10000000000 : ℝ)*X 2 1+(-206613011/1000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1283_box_10 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp11 : ((904813689/2000000000 : ℝ)*X 0 0+(851027781/2000000000 : ℝ)*X 0 1+(4255139519/10000000000 : ℝ)*X 0 2+(904813689/2000000000 : ℝ)*X 1 0+(851027781/2000000000 : ℝ)*X 1 1+(4255139519/10000000000 : ℝ)*X 1 2+(904813689/2000000000 : ℝ)*X 2 0+(851027781/2000000000 : ℝ)*X 2 1+(4255139519/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1283_box_11 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp12 : ((-998559157/5000000000 : ℝ)*X 0 0+(5478503837/10000000000 : ℝ)*X 0 1+(164138581/312500000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1283_box_12 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp13 : ((33642143/62500000 : ℝ)*X 1 0+(-2127426261/10000000000 : ℝ)*X 1 1+(5252434361/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1283_box_13 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp14 : ((5382742803/10000000000 : ℝ)*X 2 0+(2626217297/5000000000 : ℝ)*X 2 1+(-425485211/2000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1283_box_14 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp15 : ((1041428569/2500000000 : ℝ)*X 0 0+(4434310577/10000000000 : ℝ)*X 0 1+(4434309857/10000000000 : ℝ)*X 0 2+(1041428569/2500000000 : ℝ)*X 1 0+(4434310577/10000000000 : ℝ)*X 1 1+(4434309857/10000000000 : ℝ)*X 1 2+(1041428569/2500000000 : ℝ)*X 2 0+(4434310577/10000000000 : ℝ)*X 2 1+(4434309857/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1283_box_15 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  refine ⟨?_,?_,?_,?_⟩
  ·
    have hcertificate_margin : (-62837/100000 : ℝ) ≤ (-19164544837355844893266819746101/30500000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (11270963/20000000000000 : ℝ)*(upper0) + (73943223/100000000000000 : ℝ)*(upper3) + (290727301/100000000000000 : ℝ)*(lower4) + (1426936889268553/50000000000000 : ℝ)*(major0) + (1426936889268553/50000000000000 : ℝ)*(major1) + (1426936889268553/50000000000000 : ℝ)*(major2) + (2593535079/100000000000000 : ℝ)*(sp3) + (1928084209518277/50000000000000 : ℝ)*(sp4) + (964028690496967/25000000000000 : ℝ)*(sp5) + (1928044432913401/50000000000000 : ℝ)*(sp6) + (468128146803197/25000000000000 : ℝ)*(sp7) + (881503553/10000000000000 : ℝ)*(sp8) + (7809010527/12500000000000 : ℝ)*(sp13) + (88368245283/100000000000000 : ℝ)*(sp14) + (1872515180747867/100000000000000 : ℝ)*(f.failure) + (964044308518021/25000000000000 : ℝ)*(f.sum) + (38523008920841/9150000000000000000000000000 : ℝ)*base65 + (190132896806483899/183000000000000000000000000000000 : ℝ)*base67 + (152465595357516101/183000000000000000000000000000000 : ℝ)*base70 + (67215663897516101/183000000000000000000000000000000 : ℝ)*base72 + (59188709176241/9150000000000000000000000000 : ℝ)*base73 + (109450856097516101/183000000000000000000000000000000 : ℝ)*base76 + (1217944250862516101/183000000000000000000000000000000 : ℝ)*base78 + (399220543790483899/183000000000000000000000000000000 : ℝ)*base79 + (17841911219291/9150000000000000000000000000 : ℝ)*base81 + (1/100000000000000 : ℝ)*base87 + (33249007/10000000000000000000000 : ℝ)*base90 + (33249007/10000000000000000000000 : ℝ)*base92 + (33249007/10000000000000000000000 : ℝ)*base94 + hcertificate_margin
  ·
    have hcertificate_margin : (14707/25000 : ℝ) ≤ (17943323540463884007734456615097/30500000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (6196519/100000000000000 : ℝ)*(lower1) + (323057/50000000000000 : ℝ)*(lower4) + (12018397/100000000000000 : ℝ)*(lower5) + (1460304760614847/50000000000000 : ℝ)*(major0) + (1460304760614847/50000000000000 : ℝ)*(major1) + (1460304760614847/50000000000000 : ℝ)*(major2) + (195265290375769/5000000000000 : ℝ)*(sp0) + (976324278334019/25000000000000 : ℝ)*(sp1) + (1952652513307487/50000000000000 : ℝ)*(sp2) + (1916301763992377/100000000000000 : ℝ)*(sp3) + (1252933397/100000000000000 : ℝ)*(sp6) + (202314231/25000000000000 : ℝ)*(sp7) + (1833242459/20000000000000 : ℝ)*(sp9) + (14751031/3125000000000 : ℝ)*(sp12) + (1916302573249301/100000000000000 : ℝ)*(f.failure) + (3905306279548371/100000000000000 : ℝ)*(f.sum) + (48630184525259/9150000000000000000000000000 : ℝ)*base65 + (886168497001038301/183000000000000000000000000000000 : ℝ)*base67 + (80779169227038301/183000000000000000000000000000000 : ℝ)*base69 + (1657554558724038301/183000000000000000000000000000000 : ℝ)*base71 + (40133493765809/9150000000000000000000000000 : ℝ)*base73 + (1534742780545038301/183000000000000000000000000000000 : ℝ)*base75 + (1408119426760038301/183000000000000000000000000000000 : ℝ)*base77 + (782057017963038301/183000000000000000000000000000000 : ℝ)*base79 + (27915727177259/9150000000000000000000000000 : ℝ)*base81 + (1/100000000000000 : ℝ)*base83 + (21846721/10000000000000000000000 : ℝ)*base90 + (21846721/10000000000000000000000 : ℝ)*base92 + (21846721/10000000000000000000000 : ℝ)*base94 + hcertificate_margin
  ·
    have hcertificate_margin : (39801/50000 : ℝ) ≤ (12139652447558605463162483318237/15250000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (7970659/10000000000000 : ℝ)*(upper0) + (77176267/20000000000000 : ℝ)*(lower3) + (141545689/50000000000000 : ℝ)*(upper4) + (1617462430256039/50000000000000 : ℝ)*(major0) + (1617462430256039/50000000000000 : ℝ)*(major1) + (1617462430256039/50000000000000 : ℝ)*(major2) + (6660254009/50000000000000 : ℝ)*(sp0) + (86442284093/50000000000000 : ℝ)*(sp1) + (61807070417/25000000000000 : ℝ)*(sp3) + (4320749271753263/100000000000000 : ℝ)*(sp8) + (4320607452160887/100000000000000 : ℝ)*(sp9) + (4320780336729073/100000000000000 : ℝ)*(sp10) + (2122287396565191/100000000000000 : ℝ)*(sp11) + (1109029237/6250000000000 : ℝ)*(sp12) + (1061267312423429/50000000000000 : ℝ)*(f.failure) + (4320780336729073/100000000000000 : ℝ)*(f.sum) + (25181199805967/9150000000000000000000000000 : ℝ)*base66 + (1339027037884926763/183000000000000000000000000000000 : ℝ)*base68 + (1126372734808926763/183000000000000000000000000000000 : ℝ)*base70 + (670785494362926763/183000000000000000000000000000000 : ℝ)*base72 + (39443580239267/9150000000000000000000000000 : ℝ)*base74 + (1648065075685926763/183000000000000000000000000000000 : ℝ)*base76 + (378398971804073237/183000000000000000000000000000000 : ℝ)*base77 + (1595380338814926763/183000000000000000000000000000000 : ℝ)*base80 + (8187232440017/9150000000000000000000000000 : ℝ)*base82 + (39802609/5000000000000000000000 : ℝ)*base90 + (39802609/5000000000000000000000 : ℝ)*base92 + (39802609/5000000000000000000000 : ℝ)*base94 + (1/100000000000000 : ℝ)*base95 + hcertificate_margin
  ·
    have hcertificate_margin : (-84119/100000 : ℝ) ≤ (-12827742448230020687321069212437/15250000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (52511133/50000000000000 : ℝ)*(lower0) + (77252379/100000000000000 : ℝ)*(lower2) + (19765537/100000000000000 : ℝ)*(upper3) + (817674114657187/25000000000000 : ℝ)*(major0) + (817674114657187/25000000000000 : ℝ)*(major1) + (817674114657187/25000000000000 : ℝ)*(major2) + (8974175169/100000000000000 : ℝ)*(sp0) + (224761369863/100000000000000 : ℝ)*(sp5) + (10144675601/12500000000000 : ℝ)*(sp6) + (5051969977/12500000000000 : ℝ)*(sp7) + (221170862176893/5000000000000 : ℝ)*(sp12) + (2211600728171583/50000000000000 : ℝ)*(sp13) + (4423345060308221/100000000000000 : ℝ)*(sp14) + (2145965065092249/100000000000000 : ℝ)*(sp15) + (67062671276627/3125000000000 : ℝ)*(f.failure) + (4423426217713029/100000000000000 : ℝ)*(f.sum) + (3978057118909/1143750000000000000000000000 : ℝ)*base66 + (732650228178627479/91500000000000000000000000000000 : ℝ)*base68 + (333971808744627479/91500000000000000000000000000000 : ℝ)*base70 + (1079964703725627479/91500000000000000000000000000000 : ℝ)*base72 + (62191661683493/2287500000000000000000000000 : ℝ)*base74 + (435320982204627479/91500000000000000000000000000000 : ℝ)*base76 + (1311819737925627479/91500000000000000000000000000000 : ℝ)*base78 + (271695724185627479/91500000000000000000000000000000 : ℝ)*base80 + (7160036616061/4575000000000000000000000000 : ℝ)*base82 + (516967/312500000000000000000 : ℝ)*base90 + (516967/312500000000000000000 : ℝ)*base92 + (516967/312500000000000000000 : ℝ)*base94 + (1/100000000000000 : ℝ)*base95 + hcertificate_margin
theorem rectangle_w1283_box (p A d : ℝ) (hA : A ≤ 3) (hpa : (2121/512 : ℝ) ≤ p) (hpb : p ≤ (4243/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (152408579/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2933/20000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (2201/20000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(62837/100000 : ℝ) ≤ X j i ∧ X j i ≤ -(14707/25000 : ℝ) else (39801/50000 : ℝ) ≤ X j i ∧ X j i ≤ (84119/100000 : ℝ) := by
  exact frame_box_of_interval_base (base_rectangle_w1283_box p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
theorem rectangle_block_w1283_b3 (p A d : ℝ) (hA : A ≤ 3) (hpa : (2121/512 : ℝ) ≤ p) (hpb : p ≤ (4243/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (152408579/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2933/20000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (2201/20000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(62837/100000 : ℝ) ≤ X j i ∧ X j i ≤ -(14707/25000 : ℝ) else (39801/50000 : ℝ) ≤ X j i ∧ X j i ≤ (84119/100000 : ℝ) := by
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have h0 := rectangle_w1283_box p A d hA hpa hpb X hX hsign hratio hlower
  exact h0
end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem solution (p A d : ℝ) (hA : A ≤ 3) (hpa : (2121/512 : ℝ) ≤ p) (hpb : p ≤ (4243/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (152408579/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2933/20000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (2201/20000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(62837/100000 : ℝ) ≤ X j i ∧ X j i ≤ -(14707/25000 : ℝ) else (39801/50000 : ℝ) ≤ X j i ∧ X j i ≤ (84119/100000 : ℝ) := by
  exact HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1283_b3 p A d hA hpa hpb X hX hsign hratio hlower

#print axioms solution
