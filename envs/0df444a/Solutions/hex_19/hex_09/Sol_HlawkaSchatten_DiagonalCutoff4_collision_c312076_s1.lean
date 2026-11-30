-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c312076_s1
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-29T00:21:33.249542+00:00
-- url     : https://prove2.me/submissions/a820cac7-7a85-417e-88e6-dddbe2ae466d

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
import Theorems.hex_52.hex_67.Thm_HlawkaSchatten_DiagonalCutoff4_ordered_majorant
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
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 40000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle HlawkaSchatten.DiagonalCutoff6
theorem collision_support_c312076_s1_s1_0 (p : ℝ) (hpa : (9/2 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-816368279/5000000000 : ℝ)*x 0 + (-738505109/1250000000 : ℝ)*x 1 + (4814694723/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (816368279/5000000000 : ℝ)^73 ≤ (19173894313/195312500000 : ℝ)^57 := by
    have hnat : (816368279 : ℕ)^73*195312500000^57 ≤ 19173894313^57*5000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      816368279 5000000000 19173894313 195312500000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (738505109/1250000000 : ℝ)^73 ≤ (12741697396089/25000000000000 : ℝ)^57 := by
    have hnat : (738505109 : ℕ)^73*25000000000000^57 ≤ 12741697396089^57*1250000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      738505109 1250000000 12741697396089 25000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4814694723/10000000000 : ℝ)^73 ≤ (9804044126963/25000000000000 : ℝ)^57 := by
    have hnat : (4814694723 : ℕ)^73*25000000000000^57 ≤ 9804044126963^57*10000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4814694723 10000000000 9804044126963 25000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (73/16 : ℝ)) 73 57 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-816368279/5000000000 : ℝ), (-738505109/1250000000 : ℝ), (4814694723/10000000000 : ℝ)] ![(19173894313/195312500000 : ℝ), (12741697396089/25000000000000 : ℝ), (9804044126963/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-816368279/5000000000 : ℝ)|^73 ≤ (19173894313/195312500000 : ℝ)^57
        have hw : |(-816368279/5000000000 : ℝ)|=(816368279/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-738505109/1250000000 : ℝ)|^73 ≤ (12741697396089/25000000000000 : ℝ)^57
        have hw : |(-738505109/1250000000 : ℝ)|=(738505109/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4814694723/10000000000 : ℝ)|^73 ≤ (9804044126963/25000000000000 : ℝ)^57
        have hw : |(4814694723/10000000000 : ℝ)|=(4814694723/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c312076_s1_s1_1 (p : ℝ) (hpa : (9/2 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ)) (x : Fin 3 → ℝ) :
    (5972835593/10000000000 : ℝ)*x 0 + (222663053/625000000 : ℝ)*x 1 + (3027775457/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5972835593/10000000000 : ℝ)^73 ≤ (2584187703667/5000000000000 : ℝ)^57 := by
    have hnat : (5972835593 : ℕ)^73*5000000000000^57 ≤ 2584187703667^57*10000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5972835593 10000000000 2584187703667 5000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (222663053/625000000 : ℝ)^73 ≤ (26665435029129/100000000000000 : ℝ)^57 := by
    have hnat : (222663053 : ℕ)^73*100000000000000^57 ≤ 26665435029129^57*625000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      222663053 625000000 26665435029129 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3027775457/10000000000 : ℝ)^73 ≤ (2706351360477/12500000000000 : ℝ)^57 := by
    have hnat : (3027775457 : ℕ)^73*12500000000000^57 ≤ 2706351360477^57*10000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3027775457 10000000000 2706351360477 12500000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (73/16 : ℝ)) 73 57 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5972835593/10000000000 : ℝ), (222663053/625000000 : ℝ), (3027775457/10000000000 : ℝ)] ![(2584187703667/5000000000000 : ℝ), (26665435029129/100000000000000 : ℝ), (2706351360477/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5972835593/10000000000 : ℝ)|^73 ≤ (2584187703667/5000000000000 : ℝ)^57
        have hw : |(5972835593/10000000000 : ℝ)|=(5972835593/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(222663053/625000000 : ℝ)|^73 ≤ (26665435029129/100000000000000 : ℝ)^57
        have hw : |(222663053/625000000 : ℝ)|=(222663053/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(3027775457/10000000000 : ℝ)|^73 ≤ (2706351360477/12500000000000 : ℝ)^57
        have hw : |(3027775457/10000000000 : ℝ)|=(3027775457/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c312076_s1_s1_6 (p : ℝ) (hpa : (9/2 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ)) (x : Fin 3 → ℝ) :
    (17571619/39062500 : ℝ)*x 0 + (-677006653/10000000000 : ℝ)*x 1 + (6786997001/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (17571619/39062500 : ℝ)^73 ≤ (35947008884817/100000000000000 : ℝ)^57 := by
    have hnat : (17571619 : ℕ)^73*100000000000000^57 ≤ 35947008884817^57*39062500^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      17571619 39062500 35947008884817 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (677006653/10000000000 : ℝ)^73 ≤ (3179349869889/100000000000000 : ℝ)^57 := by
    have hnat : (677006653 : ℕ)^73*100000000000000^57 ≤ 3179349869889^57*10000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      677006653 10000000000 3179349869889 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (6786997001/10000000000 : ℝ)^73 ≤ (30436820615699/50000000000000 : ℝ)^57 := by
    have hnat : (6786997001 : ℕ)^73*50000000000000^57 ≤ 30436820615699^57*10000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6786997001 10000000000 30436820615699 50000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (73/16 : ℝ)) 73 57 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(17571619/39062500 : ℝ), (-677006653/10000000000 : ℝ), (6786997001/10000000000 : ℝ)] ![(35947008884817/100000000000000 : ℝ), (3179349869889/100000000000000 : ℝ), (30436820615699/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(17571619/39062500 : ℝ)|^73 ≤ (35947008884817/100000000000000 : ℝ)^57
        have hw : |(17571619/39062500 : ℝ)|=(17571619/39062500 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-677006653/10000000000 : ℝ)|^73 ≤ (3179349869889/100000000000000 : ℝ)^57
        have hw : |(-677006653/10000000000 : ℝ)|=(677006653/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(6786997001/10000000000 : ℝ)|^73 ≤ (30436820615699/50000000000000 : ℝ)^57
        have hw : |(6786997001/10000000000 : ℝ)|=(6786997001/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c312076_s1_s1_7 (p : ℝ) (hpa : (9/2 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-1301090323/10000000000 : ℝ)*x 0 + (-3235381651/5000000000 : ℝ)*x 1 + (2222149111/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1301090323/10000000000 : ℝ)^73 ≤ (1834982817339/25000000000000 : ℝ)^57 := by
    have hnat : (1301090323 : ℕ)^73*25000000000000^57 ≤ 1834982817339^57*10000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1301090323 10000000000 1834982817339 25000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3235381651/5000000000 : ℝ)^73 ≤ (2290605958907/4000000000000 : ℝ)^57 := by
    have hnat : (3235381651 : ℕ)^73*4000000000000^57 ≤ 2290605958907^57*5000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3235381651 5000000000 2290605958907 4000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2222149111/5000000000 : ℝ)^73 ≤ (35394919735707/100000000000000 : ℝ)^57 := by
    have hnat : (2222149111 : ℕ)^73*100000000000000^57 ≤ 35394919735707^57*5000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2222149111 5000000000 35394919735707 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (73/16 : ℝ)) 73 57 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1301090323/10000000000 : ℝ), (-3235381651/5000000000 : ℝ), (2222149111/5000000000 : ℝ)] ![(1834982817339/25000000000000 : ℝ), (2290605958907/4000000000000 : ℝ), (35394919735707/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1301090323/10000000000 : ℝ)|^73 ≤ (1834982817339/25000000000000 : ℝ)^57
        have hw : |(-1301090323/10000000000 : ℝ)|=(1301090323/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-3235381651/5000000000 : ℝ)|^73 ≤ (2290605958907/4000000000000 : ℝ)^57
        have hw : |(-3235381651/5000000000 : ℝ)|=(3235381651/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2222149111/5000000000 : ℝ)|^73 ≤ (35394919735707/100000000000000 : ℝ)^57
        have hw : |(2222149111/5000000000 : ℝ)|=(2222149111/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c312076_s1_s1_8 (p : ℝ) (hpa : (9/2 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ)) (x : Fin 3 → ℝ) :
    (1221437383/2000000000 : ℝ)*x 0 + (3390469367/10000000000 : ℝ)*x 1 + (3043619399/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1221437383/2000000000 : ℝ)^73 ≤ (53177322253279/100000000000000 : ℝ)^57 := by
    have hnat : (1221437383 : ℕ)^73*100000000000000^57 ≤ 53177322253279^57*2000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1221437383 2000000000 53177322253279 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3390469367/10000000000 : ℝ)^73 ≤ (12513331154229/50000000000000 : ℝ)^57 := by
    have hnat : (3390469367 : ℕ)^73*50000000000000^57 ≤ 12513331154229^57*10000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3390469367 10000000000 12513331154229 50000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3043619399/10000000000 : ℝ)^73 ≤ (272450192803/1250000000000 : ℝ)^57 := by
    have hnat : (3043619399 : ℕ)^73*1250000000000^57 ≤ 272450192803^57*10000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3043619399 10000000000 272450192803 1250000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (73/16 : ℝ)) 73 57 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1221437383/2000000000 : ℝ), (3390469367/10000000000 : ℝ), (3043619399/10000000000 : ℝ)] ![(53177322253279/100000000000000 : ℝ), (12513331154229/50000000000000 : ℝ), (272450192803/1250000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1221437383/2000000000 : ℝ)|^73 ≤ (53177322253279/100000000000000 : ℝ)^57
        have hw : |(1221437383/2000000000 : ℝ)|=(1221437383/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3390469367/10000000000 : ℝ)|^73 ≤ (12513331154229/50000000000000 : ℝ)^57
        have hw : |(3390469367/10000000000 : ℝ)|=(3390469367/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(3043619399/10000000000 : ℝ)|^73 ≤ (272450192803/1250000000000 : ℝ)^57
        have hw : |(3043619399/10000000000 : ℝ)|=(3043619399/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c312076_s1_s1_9 (p : ℝ) (hpa : (9/2 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ)) (x : Fin 3 → ℝ) :
    (4845250871/10000000000 : ℝ)*x 0 + (-4343551503/10000000000 : ℝ)*x 1 + (-3502872859/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4845250871/10000000000 : ℝ)^73 ≤ (39535204787257/100000000000000 : ℝ)^57 := by
    have hnat : (4845250871 : ℕ)^73*100000000000000^57 ≤ 39535204787257^57*10000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4845250871 10000000000 39535204787257 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4343551503/10000000000 : ℝ)^73 ≤ (34370624622869/100000000000000 : ℝ)^57 := by
    have hnat : (4343551503 : ℕ)^73*100000000000000^57 ≤ 34370624622869^57*10000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4343551503 10000000000 34370624622869 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3502872859/10000000000 : ℝ)^73 ≤ (13047085287221/50000000000000 : ℝ)^57 := by
    have hnat : (3502872859 : ℕ)^73*50000000000000^57 ≤ 13047085287221^57*10000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3502872859 10000000000 13047085287221 50000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (73/16 : ℝ)) 73 57 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4845250871/10000000000 : ℝ), (-4343551503/10000000000 : ℝ), (-3502872859/10000000000 : ℝ)] ![(39535204787257/100000000000000 : ℝ), (34370624622869/100000000000000 : ℝ), (13047085287221/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4845250871/10000000000 : ℝ)|^73 ≤ (39535204787257/100000000000000 : ℝ)^57
        have hw : |(4845250871/10000000000 : ℝ)|=(4845250871/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-4343551503/10000000000 : ℝ)|^73 ≤ (34370624622869/100000000000000 : ℝ)^57
        have hw : |(-4343551503/10000000000 : ℝ)|=(4343551503/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-3502872859/10000000000 : ℝ)|^73 ≤ (13047085287221/50000000000000 : ℝ)^57
        have hw : |(-3502872859/10000000000 : ℝ)|=(3502872859/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c312076_s1_s1_13 (p : ℝ) (hpa : (9/2 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ)) (x : Fin 3 → ℝ) :
    (928154477/2500000000 : ℝ)*x 0 + (-168121697/10000000000 : ℝ)*x 1 + (960410013/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (928154477/2500000000 : ℝ)^73 ≤ (14055903025113/50000000000000 : ℝ)^57 := by
    have hnat : (928154477 : ℕ)^73*50000000000000^57 ≤ 14055903025113^57*2500000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      928154477 2500000000 14055903025113 50000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (168121697/10000000000 : ℝ)^73 ≤ (534014737903/100000000000000 : ℝ)^57 := by
    have hnat : (168121697 : ℕ)^73*100000000000000^57 ≤ 534014737903^57*10000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      168121697 10000000000 534014737903 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (960410013/1250000000 : ℝ)^73 ≤ (71354179188957/100000000000000 : ℝ)^57 := by
    have hnat : (960410013 : ℕ)^73*100000000000000^57 ≤ 71354179188957^57*1250000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      960410013 1250000000 71354179188957 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (73/16 : ℝ)) 73 57 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(928154477/2500000000 : ℝ), (-168121697/10000000000 : ℝ), (960410013/1250000000 : ℝ)] ![(14055903025113/50000000000000 : ℝ), (534014737903/100000000000000 : ℝ), (71354179188957/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(928154477/2500000000 : ℝ)|^73 ≤ (14055903025113/50000000000000 : ℝ)^57
        have hw : |(928154477/2500000000 : ℝ)|=(928154477/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-168121697/10000000000 : ℝ)|^73 ≤ (534014737903/100000000000000 : ℝ)^57
        have hw : |(-168121697/10000000000 : ℝ)|=(168121697/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(960410013/1250000000 : ℝ)|^73 ≤ (71354179188957/100000000000000 : ℝ)^57
        have hw : |(960410013/1250000000 : ℝ)|=(960410013/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c312076_s1_s1_14 (p : ℝ) (hpa : (9/2 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-1204497869/10000000000 : ℝ)*x 0 + (-360854747/625000000 : ℝ)*x 1 + (5254678959/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1204497869/10000000000 : ℝ)^73 ≤ (1662366147579/25000000000000 : ℝ)^57 := by
    have hnat : (1204497869 : ℕ)^73*25000000000000^57 ≤ 1662366147579^57*10000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1204497869 10000000000 1662366147579 25000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (360854747/625000000 : ℝ)^73 ≤ (49487062705323/100000000000000 : ℝ)^57 := by
    have hnat : (360854747 : ℕ)^73*100000000000000^57 ≤ 49487062705323^57*625000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      360854747 625000000 49487062705323 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5254678959/10000000000 : ℝ)^73 ≤ (43863472688207/100000000000000 : ℝ)^57 := by
    have hnat : (5254678959 : ℕ)^73*100000000000000^57 ≤ 43863472688207^57*10000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5254678959 10000000000 43863472688207 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (73/16 : ℝ)) 73 57 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1204497869/10000000000 : ℝ), (-360854747/625000000 : ℝ), (5254678959/10000000000 : ℝ)] ![(1662366147579/25000000000000 : ℝ), (49487062705323/100000000000000 : ℝ), (43863472688207/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1204497869/10000000000 : ℝ)|^73 ≤ (1662366147579/25000000000000 : ℝ)^57
        have hw : |(-1204497869/10000000000 : ℝ)|=(1204497869/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-360854747/625000000 : ℝ)|^73 ≤ (49487062705323/100000000000000 : ℝ)^57
        have hw : |(-360854747/625000000 : ℝ)|=(360854747/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5254678959/10000000000 : ℝ)|^73 ≤ (43863472688207/100000000000000 : ℝ)^57
        have hw : |(5254678959/10000000000 : ℝ)|=(5254678959/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c312076_s1_s1_15 (p : ℝ) (hpa : (9/2 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ)) (x : Fin 3 → ℝ) :
    (3210736229/5000000000 : ℝ)*x 0 + (1677171823/5000000000 : ℝ)*x 1 + (134499887/500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (3210736229/5000000000 : ℝ)^73 ≤ (14176771333099/25000000000000 : ℝ)^57 := by
    have hnat : (3210736229 : ℕ)^73*25000000000000^57 ≤ 14176771333099^57*5000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3210736229 5000000000 14176771333099 25000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1677171823/5000000000 : ℝ)^73 ≤ (38571345349/156250000000 : ℝ)^57 := by
    have hnat : (1677171823 : ℕ)^73*156250000000^57 ≤ 38571345349^57*5000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1677171823 5000000000 38571345349 156250000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (134499887/500000000 : ℝ)^73 ≤ (2325906703009/12500000000000 : ℝ)^57 := by
    have hnat : (134499887 : ℕ)^73*12500000000000^57 ≤ 2325906703009^57*500000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      134499887 500000000 2325906703009 12500000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (73/16 : ℝ)) 73 57 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(3210736229/5000000000 : ℝ), (1677171823/5000000000 : ℝ), (134499887/500000000 : ℝ)] ![(14176771333099/25000000000000 : ℝ), (38571345349/156250000000 : ℝ), (2325906703009/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(3210736229/5000000000 : ℝ)|^73 ≤ (14176771333099/25000000000000 : ℝ)^57
        have hw : |(3210736229/5000000000 : ℝ)|=(3210736229/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1677171823/5000000000 : ℝ)|^73 ≤ (38571345349/156250000000 : ℝ)^57
        have hw : |(1677171823/5000000000 : ℝ)|=(1677171823/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(134499887/500000000 : ℝ)|^73 ≤ (2325906703009/12500000000000 : ℝ)^57
        have hw : |(134499887/500000000 : ℝ)|=(134499887/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c312076_s1_s1_16 (p : ℝ) (hpa : (9/2 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ)) (x : Fin 3 → ℝ) :
    (644941993/1250000000 : ℝ)*x 0 + (-1123263867/2500000000 : ℝ)*x 1 + (-596961149/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (644941993/1250000000 : ℝ)^73 ≤ (8569785289567/20000000000000 : ℝ)^57 := by
    have hnat : (644941993 : ℕ)^73*20000000000000^57 ≤ 8569785289567^57*1250000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      644941993 1250000000 8569785289567 20000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1123263867/2500000000 : ℝ)^73 ≤ (35892990848161/100000000000000 : ℝ)^57 := by
    have hnat : (1123263867 : ℕ)^73*100000000000000^57 ≤ 35892990848161^57*2500000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1123263867 2500000000 35892990848161 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (596961149/2000000000 : ℝ)^73 ≤ (21258082694409/100000000000000 : ℝ)^57 := by
    have hnat : (596961149 : ℕ)^73*100000000000000^57 ≤ 21258082694409^57*2000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      596961149 2000000000 21258082694409 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (73/16 : ℝ)) 73 57 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(644941993/1250000000 : ℝ), (-1123263867/2500000000 : ℝ), (-596961149/2000000000 : ℝ)] ![(8569785289567/20000000000000 : ℝ), (35892990848161/100000000000000 : ℝ), (21258082694409/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(644941993/1250000000 : ℝ)|^73 ≤ (8569785289567/20000000000000 : ℝ)^57
        have hw : |(644941993/1250000000 : ℝ)|=(644941993/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1123263867/2500000000 : ℝ)|^73 ≤ (35892990848161/100000000000000 : ℝ)^57
        have hw : |(-1123263867/2500000000 : ℝ)|=(1123263867/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-596961149/2000000000 : ℝ)|^73 ≤ (21258082694409/100000000000000 : ℝ)^57
        have hw : |(-596961149/2000000000 : ℝ)|=(596961149/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c312076_s1_s1_20 (p : ℝ) (hpa : (9/2 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ)) (x : Fin 3 → ℝ) :
    (3486759193/10000000000 : ℝ)*x 0 + (-136749043/5000000000 : ℝ)*x 1 + (195665723/250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (3486759193/10000000000 : ℝ)^73 ≤ (25940538926369/100000000000000 : ℝ)^57 := by
    have hnat : (3486759193 : ℕ)^73*100000000000000^57 ≤ 25940538926369^57*10000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3486759193 10000000000 25940538926369 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (136749043/5000000000 : ℝ)^73 ≤ (995874515301/100000000000000 : ℝ)^57 := by
    have hnat : (136749043 : ℕ)^73*100000000000000^57 ≤ 995874515301^57*5000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      136749043 5000000000 995874515301 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (195665723/250000000 : ℝ)^73 ≤ (73063586548111/100000000000000 : ℝ)^57 := by
    have hnat : (195665723 : ℕ)^73*100000000000000^57 ≤ 73063586548111^57*250000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      195665723 250000000 73063586548111 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (73/16 : ℝ)) 73 57 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(3486759193/10000000000 : ℝ), (-136749043/5000000000 : ℝ), (195665723/250000000 : ℝ)] ![(25940538926369/100000000000000 : ℝ), (995874515301/100000000000000 : ℝ), (73063586548111/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(3486759193/10000000000 : ℝ)|^73 ≤ (25940538926369/100000000000000 : ℝ)^57
        have hw : |(3486759193/10000000000 : ℝ)|=(3486759193/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-136749043/5000000000 : ℝ)|^73 ≤ (995874515301/100000000000000 : ℝ)^57
        have hw : |(-136749043/5000000000 : ℝ)|=(136749043/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(195665723/250000000 : ℝ)|^73 ≤ (73063586548111/100000000000000 : ℝ)^57
        have hw : |(195665723/250000000 : ℝ)|=(195665723/250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c312076_s1_s1_21 (p : ℝ) (hpa : (9/2 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-134515477/1250000000 : ℝ)*x 0 + (-3221435999/5000000000 : ℝ)*x 1 + (4629513901/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (134515477/1250000000 : ℝ)^73 ≤ (5755781197209/100000000000000 : ℝ)^57 := by
    have hnat : (134515477 : ℕ)^73*100000000000000^57 ≤ 5755781197209^57*1250000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      134515477 1250000000 5755781197209 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3221435999/5000000000 : ℝ)^73 ≤ (56949220606727/100000000000000 : ℝ)^57 := by
    have hnat : (3221435999 : ℕ)^73*100000000000000^57 ≤ 56949220606727^57*5000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3221435999 5000000000 56949220606727 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4629513901/10000000000 : ℝ)^73 ≤ (18647499093621/50000000000000 : ℝ)^57 := by
    have hnat : (4629513901 : ℕ)^73*50000000000000^57 ≤ 18647499093621^57*10000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4629513901 10000000000 18647499093621 50000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (73/16 : ℝ)) 73 57 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-134515477/1250000000 : ℝ), (-3221435999/5000000000 : ℝ), (4629513901/10000000000 : ℝ)] ![(5755781197209/100000000000000 : ℝ), (56949220606727/100000000000000 : ℝ), (18647499093621/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-134515477/1250000000 : ℝ)|^73 ≤ (5755781197209/100000000000000 : ℝ)^57
        have hw : |(-134515477/1250000000 : ℝ)|=(134515477/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-3221435999/5000000000 : ℝ)|^73 ≤ (56949220606727/100000000000000 : ℝ)^57
        have hw : |(-3221435999/5000000000 : ℝ)|=(3221435999/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4629513901/10000000000 : ℝ)|^73 ≤ (18647499093621/50000000000000 : ℝ)^57
        have hw : |(4629513901/10000000000 : ℝ)|=(4629513901/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c312076_s1_s1_22 (p : ℝ) (hpa : (9/2 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ)) (x : Fin 3 → ℝ) :
    (6549847009/10000000000 : ℝ)*x 0 + (3151092983/10000000000 : ℝ)*x 1 + (684974039/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (6549847009/10000000000 : ℝ)^73 ≤ (58163016064701/100000000000000 : ℝ)^57 := by
    have hnat : (6549847009 : ℕ)^73*100000000000000^57 ≤ 58163016064701^57*10000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6549847009 10000000000 58163016064701 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3151092983/10000000000 : ℝ)^73 ≤ (22786540923713/100000000000000 : ℝ)^57 := by
    have hnat : (3151092983 : ℕ)^73*100000000000000^57 ≤ 22786540923713^57*10000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3151092983 10000000000 22786540923713 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (684974039/2500000000 : ℝ)^73 ≤ (4762610751401/25000000000000 : ℝ)^57 := by
    have hnat : (684974039 : ℕ)^73*25000000000000^57 ≤ 4762610751401^57*2500000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      684974039 2500000000 4762610751401 25000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (73/16 : ℝ)) 73 57 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(6549847009/10000000000 : ℝ), (3151092983/10000000000 : ℝ), (684974039/2500000000 : ℝ)] ![(58163016064701/100000000000000 : ℝ), (22786540923713/100000000000000 : ℝ), (4762610751401/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(6549847009/10000000000 : ℝ)|^73 ≤ (58163016064701/100000000000000 : ℝ)^57
        have hw : |(6549847009/10000000000 : ℝ)|=(6549847009/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3151092983/10000000000 : ℝ)|^73 ≤ (22786540923713/100000000000000 : ℝ)^57
        have hw : |(3151092983/10000000000 : ℝ)|=(3151092983/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(684974039/2500000000 : ℝ)|^73 ≤ (4762610751401/25000000000000 : ℝ)^57
        have hw : |(684974039/2500000000 : ℝ)|=(684974039/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c312076_s1_s1_23 (p : ℝ) (hpa : (9/2 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ)) (x : Fin 3 → ℝ) :
    (57065563/125000000 : ℝ)*x 0 + (-2291462683/5000000000 : ℝ)*x 1 + (-1775372739/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (57065563/125000000 : ℝ)^73 ≤ (18316608850243/50000000000000 : ℝ)^57 := by
    have hnat : (57065563 : ℕ)^73*50000000000000^57 ≤ 18316608850243^57*125000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      57065563 125000000 18316608850243 50000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2291462683/5000000000 : ℝ)^73 ≤ (36815013994377/100000000000000 : ℝ)^57 := by
    have hnat : (2291462683 : ℕ)^73*100000000000000^57 ≤ 36815013994377^57*5000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2291462683 5000000000 36815013994377 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1775372739/5000000000 : ℝ)^73 ≤ (26551768283011/100000000000000 : ℝ)^57 := by
    have hnat : (1775372739 : ℕ)^73*100000000000000^57 ≤ 26551768283011^57*5000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1775372739 5000000000 26551768283011 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (73/16 : ℝ)) 73 57 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(57065563/125000000 : ℝ), (-2291462683/5000000000 : ℝ), (-1775372739/5000000000 : ℝ)] ![(18316608850243/50000000000000 : ℝ), (36815013994377/100000000000000 : ℝ), (26551768283011/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(57065563/125000000 : ℝ)|^73 ≤ (18316608850243/50000000000000 : ℝ)^57
        have hw : |(57065563/125000000 : ℝ)|=(57065563/125000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2291462683/5000000000 : ℝ)|^73 ≤ (36815013994377/100000000000000 : ℝ)^57
        have hw : |(-2291462683/5000000000 : ℝ)|=(2291462683/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1775372739/5000000000 : ℝ)|^73 ≤ (26551768283011/100000000000000 : ℝ)^57
        have hw : |(-1775372739/5000000000 : ℝ)|=(1775372739/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c312076_s1_s1_27 (p : ℝ) (hpa : (9/2 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ)) (x : Fin 3 → ℝ) :
    (4876368957/10000000000 : ℝ)*x 0 + (-9333599/400000000 : ℝ)*x 1 + (1330389599/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4876368957/10000000000 : ℝ)^73 ≤ (39860681031911/100000000000000 : ℝ)^57 := by
    have hnat : (4876368957 : ℕ)^73*100000000000000^57 ≤ 39860681031911^57*10000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4876368957 10000000000 39860681031911 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (9333599/400000000 : ℝ)^73 ≤ (812607520651/100000000000000 : ℝ)^57 := by
    have hnat : (9333599 : ℕ)^73*100000000000000^57 ≤ 812607520651^57*400000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      9333599 400000000 812607520651 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1330389599/2000000000 : ℝ)^73 ≤ (29663355720831/50000000000000 : ℝ)^57 := by
    have hnat : (1330389599 : ℕ)^73*50000000000000^57 ≤ 29663355720831^57*2000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1330389599 2000000000 29663355720831 50000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (73/16 : ℝ)) 73 57 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4876368957/10000000000 : ℝ), (-9333599/400000000 : ℝ), (1330389599/2000000000 : ℝ)] ![(39860681031911/100000000000000 : ℝ), (812607520651/100000000000000 : ℝ), (29663355720831/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4876368957/10000000000 : ℝ)|^73 ≤ (39860681031911/100000000000000 : ℝ)^57
        have hw : |(4876368957/10000000000 : ℝ)|=(4876368957/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-9333599/400000000 : ℝ)|^73 ≤ (812607520651/100000000000000 : ℝ)^57
        have hw : |(-9333599/400000000 : ℝ)|=(9333599/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1330389599/2000000000 : ℝ)|^73 ≤ (29663355720831/50000000000000 : ℝ)^57
        have hw : |(1330389599/2000000000 : ℝ)|=(1330389599/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_c312076_s1 (p : ℝ) (hpa : (9/2 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (166913/100000 : ℝ) (178281/100000 : ℝ) (78337/100000 : ℝ) X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, false, true], ![true, true, true]])
    (hprev0 : (0 : ℝ) ≤ ((39981/50000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(39981/50000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-487/625 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(-487/625 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(85311/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(85311/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((7197/25000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(7197/25000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-30897/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(-30897/100000 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(8851/25000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(8851/25000 : ℝ)*X 1 2) := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : RawLinearData _ _ X N P T := raw_linear_data (by linarith : (1 : ℝ) ≤ p) X hX.raw
  have bounds := raw_linear_data_bounds f (by norm_num)
  have main0 : (78337/100000 : ℝ)*P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.main 0
    change (78337/100000 : ℝ)*P 0 ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order0 : 0 ≤ ((1 : ℝ)*(X 1 2+X 2 2)) ∧ ((1 : ℝ)*(X 1 2+X 2 2)) ≤ ((1 : ℝ)*(X 1 1+X 2 1)) ∧ ((1 : ℝ)*(X 1 1+X 2 1)) ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.ordered 0
    change 0 ≤ ((1 : ℝ)*pair X 0 2) ∧ ((1 : ℝ)*pair X 0 2) ≤ ((1 : ℝ)*pair X 0 1) ∧ ((1 : ℝ)*pair X 0 1) ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main1 : (78337/100000 : ℝ)*P 1 ≤ ((-1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.main 1
    change (78337/100000 : ℝ)*P 1 ≤ ((-1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order1 : 0 ≤ ((-1 : ℝ)*(X 0 0+X 2 0)) ∧ ((-1 : ℝ)*(X 0 0+X 2 0)) ≤ ((1 : ℝ)*(X 0 2+X 2 2)) ∧ ((1 : ℝ)*(X 0 2+X 2 2)) ≤ ((-1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.ordered 1
    change 0 ≤ ((-1 : ℝ)*pair X 1 0) ∧ ((-1 : ℝ)*pair X 1 0) ≤ ((1 : ℝ)*pair X 1 2) ∧ ((1 : ℝ)*pair X 1 2) ≤ ((-1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main2 : (78337/100000 : ℝ)*P 2 ≤ ((1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.main 2
    change (78337/100000 : ℝ)*P 2 ≤ ((1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order2 : 0 ≤ ((1 : ℝ)*(X 0 1+X 1 1)) ∧ ((1 : ℝ)*(X 0 1+X 1 1)) ≤ ((1 : ℝ)*(X 0 0+X 1 0)) ∧ ((1 : ℝ)*(X 0 0+X 1 0)) ≤ ((1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.ordered 2
    change 0 ≤ ((1 : ℝ)*pair X 2 1) ∧ ((1 : ℝ)*pair X 2 1) ≤ ((1 : ℝ)*pair X 2 0) ∧ ((1 : ℝ)*pair X 2 0) ≤ ((1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have base3 : ((1 : ℝ)*N 1+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 1]
  have base24 : ((-1 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    linarith only [(f.coord 2 2).1]
  have base40 : ((-1 : ℝ)*X 1 1+(1 : ℝ)*X 1 2+(-1 : ℝ)*X 2 1+(1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order0.2.1]
  have base49 : ((1 : ℝ)*X 0 0+(1 : ℝ)*X 2 0) ≤ (0 : ℝ) := by
    linarith only [order1.1]
  have base59 : ((-1 : ℝ)*X 0 1+(-1 : ℝ)*X 1 1) ≤ (0 : ℝ) := by
    linarith only [order2.1]
  have base62 : ((-1 : ℝ)*X 0 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 0).1]
  have base63 : ((1 : ℝ)*X 0 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 0).2]
  have base64 : ((-1 : ℝ)*X 0 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 1).1]
  have base65 : ((1 : ℝ)*X 0 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 1).2]
  have base66 : ((-1 : ℝ)*X 0 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 2).1]
  have base67 : ((1 : ℝ)*X 0 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 2).2]
  have base68 : ((-1 : ℝ)*X 1 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 0).1]
  have base69 : ((1 : ℝ)*X 1 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 0).2]
  have base70 : ((-1 : ℝ)*X 1 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 1).1]
  have base71 : ((1 : ℝ)*X 1 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 1).2]
  have base72 : ((-1 : ℝ)*X 1 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 2).1]
  have base73 : ((1 : ℝ)*X 1 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 2).2]
  have base74 : ((-1 : ℝ)*X 2 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 0).1]
  have base75 : ((1 : ℝ)*X 2 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 0).2]
  have base76 : ((-1 : ℝ)*X 2 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 1).1]
  have base77 : ((1 : ℝ)*X 2 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 1).2]
  have base78 : ((-1 : ℝ)*X 2 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 2).1]
  have base79 : ((1 : ℝ)*X 2 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 2).2]
  have base80 : ((-1 : ℝ)*N 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 0).1]
  have base81 : ((1 : ℝ)*N 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 0).2]
  have base82 : ((-1 : ℝ)*N 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 1).1]
  have base83 : ((1 : ℝ)*N 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 1).2]
  have base84 : ((-1 : ℝ)*N 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 2).1]
  have base85 : ((1 : ℝ)*N 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 2).2]
  have base86 : ((-1 : ℝ)*P 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 0).1]
  have base87 : ((1 : ℝ)*P 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 0).2]
  have base88 : ((-1 : ℝ)*P 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 1).1]
  have base89 : ((1 : ℝ)*P 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 1).2]
  have base90 : ((-1 : ℝ)*P 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 2).1]
  have base91 : ((1 : ℝ)*P 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 2).2]
  have base92 : ((-1 : ℝ)*T) ≤ (3 : ℝ) := by
    linarith only [bounds.2.2.2.1]
  have base93 : ((1 : ℝ)*T) ≤ (3 : ℝ) := by
    linarith only [bounds.2.2.2.2]
  rcases hprev0 with ⟨ratio_s0_0,ratio_s0_1,ratio_s0_2⟩
  have s1_pow0 : (39981/50000 : ℝ) ^ (9/2 : ℝ) ≤ (3655749392243257527/10000000000000000000 : ℝ) := by
    have hpowers : (39981/50000 : ℝ)^9 ≤ (3655749392243257527/10000000000000000000 : ℝ)^2 := by
      have hnat : (39981 : ℕ)^9*10000000000000000000^2 ≤ 3655749392243257527^2*50000^9 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        39981 50000 3655749392243257527 10000000000000000000 9 2 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (39981/50000 : ℝ)) (X := (3655749392243257527/10000000000000000000 : ℝ)) (by norm_num) (by norm_num) 9 2 (by norm_num) hpowers
    exact h
  have s1_corner0a : (13655749392243257527/10000000000000000000 : ℝ) ≤ (2679230806837457/2500000000000000 : ℝ) ^ (9/2 : ℝ) := by
    have hpowers : (13655749392243257527/10000000000000000000 : ℝ)^2 ≤ (2679230806837457/2500000000000000 : ℝ)^9 := by
      have hnat : (13655749392243257527 : ℕ)^2*2500000000000000^9 ≤ 2679230806837457^9*10000000000000000000^2 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        13655749392243257527 10000000000000000000 2679230806837457 2500000000000000 2 9 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2679230806837457/2500000000000000 : ℝ)) (X := (13655749392243257527/10000000000000000000 : ℝ)) (by norm_num) 9 2 (by norm_num) hpowers
    exact h
  have s1_corner0b : (8655749392243257527/5000000000000000000 : ℝ) ≤ (11297003411593611/10000000000000000 : ℝ) ^ (9/2 : ℝ) := by
    have hpowers : (8655749392243257527/5000000000000000000 : ℝ)^2 ≤ (11297003411593611/10000000000000000 : ℝ)^9 := by
      have hnat : (8655749392243257527 : ℕ)^2*10000000000000000^9 ≤ 11297003411593611^9*5000000000000000000^2 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        8655749392243257527 5000000000000000000 11297003411593611 10000000000000000 2 9 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (11297003411593611/10000000000000000 : ℝ)) (X := (8655749392243257527/5000000000000000000 : ℝ)) (by norm_num) 9 2 (by norm_num) hpowers
    exact h
  have major_s1_0 : P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0))+(179230806837457/1999050000000000 : ℝ)*((1 : ℝ)*(X 1 1+X 2 1))+(580080184243783/7996200000000000 : ℝ)*((1 : ℝ)*(X 1 2+X 2 2)) := by
    have hh := chart_majorant (a := (9/2 : ℝ)) (rho := (39981/50000 : ℝ)) (alpha := (179230806837457/1999050000000000 : ℝ)) (beta := (580080184243783/7996200000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s1_pow0,s1_corner0a]) (by linarith only [s1_pow0,s1_corner0b])
      X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, false, true], ![true, true, true]] hX 0 (by
        change ((1 : ℝ)*pair X 0 1) ≤ (39981/50000 : ℝ)*((1 : ℝ)*pair X 0 0)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s0_0])
    change lpNorm p (pair X 0) ≤ ((1 : ℝ)*pair X 0 0)+(179230806837457/1999050000000000 : ℝ)*((1 : ℝ)*pair X 0 1)+(580080184243783/7996200000000000 : ℝ)*((1 : ℝ)*pair X 0 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s1_pow1 : (487/625 : ℝ) ^ (9/2 : ℝ) ≤ (203376263828047043/625000000000000000 : ℝ) := by
    have hpowers : (487/625 : ℝ)^9 ≤ (203376263828047043/625000000000000000 : ℝ)^2 := by
      have hnat : (487 : ℕ)^9*625000000000000000^2 ≤ 203376263828047043^2*625^9 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        487 625 203376263828047043 625000000000000000 9 2 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (487/625 : ℝ)) (X := (203376263828047043/625000000000000000 : ℝ)) (by norm_num) (by norm_num) 9 2 (by norm_num) hpowers
    exact h
  have s1_corner1a : (828376263828047043/625000000000000000 : ℝ) ≤ (1330755822321341/1250000000000000 : ℝ) ^ (9/2 : ℝ) := by
    have hpowers : (828376263828047043/625000000000000000 : ℝ)^2 ≤ (1330755822321341/1250000000000000 : ℝ)^9 := by
      have hnat : (828376263828047043 : ℕ)^2*1250000000000000^9 ≤ 1330755822321341^9*625000000000000000^2 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        828376263828047043 625000000000000000 1330755822321341 1250000000000000 2 9 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (1330755822321341/1250000000000000 : ℝ)) (X := (828376263828047043/625000000000000000 : ℝ)) (by norm_num) 9 2 (by norm_num) hpowers
    exact h
  have s1_corner1b : (515876263828047043/312500000000000000 : ℝ) ≤ (11178326311511377/10000000000000000 : ℝ) ^ (9/2 : ℝ) := by
    have hpowers : (515876263828047043/312500000000000000 : ℝ)^2 ≤ (11178326311511377/10000000000000000 : ℝ)^9 := by
      have hnat : (515876263828047043 : ℕ)^2*10000000000000000^9 ≤ 11178326311511377^9*312500000000000000^2 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        515876263828047043 312500000000000000 11178326311511377 10000000000000000 2 9 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (11178326311511377/10000000000000000 : ℝ)) (X := (515876263828047043/312500000000000000 : ℝ)) (by norm_num) 9 2 (by norm_num) hpowers
    exact h
  have major_s1_1 : P 1 ≤ ((-1 : ℝ)*(X 0 1+X 2 1))+(80755822321341/974000000000000 : ℝ)*((1 : ℝ)*(X 0 2+X 2 2))+(532279732940649/7792000000000000 : ℝ)*((-1 : ℝ)*(X 0 0+X 2 0)) := by
    have hh := chart_majorant (a := (9/2 : ℝ)) (rho := (487/625 : ℝ)) (alpha := (80755822321341/974000000000000 : ℝ)) (beta := (532279732940649/7792000000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s1_pow1,s1_corner1a]) (by linarith only [s1_pow1,s1_corner1b])
      X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, false, true], ![true, true, true]] hX 1 (by
        change ((1 : ℝ)*pair X 1 2) ≤ (487/625 : ℝ)*((-1 : ℝ)*pair X 1 1)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s0_1])
    change lpNorm p (pair X 1) ≤ ((-1 : ℝ)*pair X 1 1)+(80755822321341/974000000000000 : ℝ)*((1 : ℝ)*pair X 1 2)+(532279732940649/7792000000000000 : ℝ)*((-1 : ℝ)*pair X 1 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s1_pow2 : (85311/100000 : ℝ) ^ (9/2 : ℝ) ≤ (24462038846876218689/50000000000000000000 : ℝ) := by
    have hpowers : (85311/100000 : ℝ)^9 ≤ (24462038846876218689/50000000000000000000 : ℝ)^2 := by
      have hnat : (85311 : ℕ)^9*50000000000000000000^2 ≤ 24462038846876218689^2*100000^9 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        85311 100000 24462038846876218689 50000000000000000000 9 2 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (85311/100000 : ℝ)) (X := (24462038846876218689/50000000000000000000 : ℝ)) (by norm_num) (by norm_num) 9 2 (by norm_num) hpowers
    exact h
  have s1_corner2a : (74462038846876218689/50000000000000000000 : ℝ) ≤ (682836403175973/625000000000000 : ℝ) ^ (9/2 : ℝ) := by
    have hpowers : (74462038846876218689/50000000000000000000 : ℝ)^2 ≤ (682836403175973/625000000000000 : ℝ)^9 := by
      have hnat : (74462038846876218689 : ℕ)^2*625000000000000^9 ≤ 682836403175973^9*50000000000000000000^2 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        74462038846876218689 50000000000000000000 682836403175973 625000000000000 2 9 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (682836403175973/625000000000000 : ℝ)) (X := (74462038846876218689/50000000000000000000 : ℝ)) (by norm_num) 9 2 (by norm_num) hpowers
    exact h
  have s1_corner2b : (49462038846876218689/25000000000000000000 : ℝ) ≤ (2327456390957009/2000000000000000 : ℝ) ^ (9/2 : ℝ) := by
    have hpowers : (49462038846876218689/25000000000000000000 : ℝ)^2 ≤ (2327456390957009/2000000000000000 : ℝ)^9 := by
      have hnat : (49462038846876218689 : ℕ)^2*2000000000000000^9 ≤ 2327456390957009^9*25000000000000000000^2 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        49462038846876218689 25000000000000000000 2327456390957009 2000000000000000 2 9 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2327456390957009/2000000000000000 : ℝ)) (X := (49462038846876218689/25000000000000000000 : ℝ)) (by norm_num) 9 2 (by norm_num) hpowers
    exact h
  have major_s1_2 : P 2 ≤ ((1 : ℝ)*(X 0 2+X 1 2))+(57836403175973/533193750000000 : ℝ)*((1 : ℝ)*(X 0 0+X 1 0))+(711899503969477/8531100000000000 : ℝ)*((1 : ℝ)*(X 0 1+X 1 1)) := by
    have hh := chart_majorant (a := (9/2 : ℝ)) (rho := (85311/100000 : ℝ)) (alpha := (57836403175973/533193750000000 : ℝ)) (beta := (711899503969477/8531100000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s1_pow2,s1_corner2a]) (by linarith only [s1_pow2,s1_corner2b])
      X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, false, true], ![true, true, true]] hX 2 (by
        change ((1 : ℝ)*pair X 2 0) ≤ (85311/100000 : ℝ)*((1 : ℝ)*pair X 2 2)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s0_2])
    change lpNorm p (pair X 2) ≤ ((1 : ℝ)*pair X 2 2)+(57836403175973/533193750000000 : ℝ)*((1 : ℝ)*pair X 2 0)+(711899503969477/8531100000000000 : ℝ)*((1 : ℝ)*pair X 2 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have sp_s1_0 : ((-816368279/5000000000 : ℝ)*X 0 0+(-738505109/1250000000 : ℝ)*X 0 1+(4814694723/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c312076_s1_s1_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_1 : ((5972835593/10000000000 : ℝ)*X 1 0+(222663053/625000000 : ℝ)*X 1 1+(3027775457/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c312076_s1_s1_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_6 : ((17571619/39062500 : ℝ)*X 0 0+(-677006653/10000000000 : ℝ)*X 0 1+(6786997001/10000000000 : ℝ)*X 0 2+(17571619/39062500 : ℝ)*X 1 0+(-677006653/10000000000 : ℝ)*X 1 1+(6786997001/10000000000 : ℝ)*X 1 2+(17571619/39062500 : ℝ)*X 2 0+(-677006653/10000000000 : ℝ)*X 2 1+(6786997001/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c312076_s1_s1_6 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_7 : ((-1301090323/10000000000 : ℝ)*X 0 0+(-3235381651/5000000000 : ℝ)*X 0 1+(2222149111/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c312076_s1_s1_7 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_8 : ((1221437383/2000000000 : ℝ)*X 1 0+(3390469367/10000000000 : ℝ)*X 1 1+(3043619399/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c312076_s1_s1_8 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_9 : ((4845250871/10000000000 : ℝ)*X 2 0+(-4343551503/10000000000 : ℝ)*X 2 1+(-3502872859/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c312076_s1_s1_9 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_13 : ((928154477/2500000000 : ℝ)*X 0 0+(-168121697/10000000000 : ℝ)*X 0 1+(960410013/1250000000 : ℝ)*X 0 2+(928154477/2500000000 : ℝ)*X 1 0+(-168121697/10000000000 : ℝ)*X 1 1+(960410013/1250000000 : ℝ)*X 1 2+(928154477/2500000000 : ℝ)*X 2 0+(-168121697/10000000000 : ℝ)*X 2 1+(960410013/1250000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c312076_s1_s1_13 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_14 : ((-1204497869/10000000000 : ℝ)*X 0 0+(-360854747/625000000 : ℝ)*X 0 1+(5254678959/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c312076_s1_s1_14 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_15 : ((3210736229/5000000000 : ℝ)*X 1 0+(1677171823/5000000000 : ℝ)*X 1 1+(134499887/500000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c312076_s1_s1_15 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_16 : ((644941993/1250000000 : ℝ)*X 2 0+(-1123263867/2500000000 : ℝ)*X 2 1+(-596961149/2000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c312076_s1_s1_16 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_20 : ((3486759193/10000000000 : ℝ)*X 0 0+(-136749043/5000000000 : ℝ)*X 0 1+(195665723/250000000 : ℝ)*X 0 2+(3486759193/10000000000 : ℝ)*X 1 0+(-136749043/5000000000 : ℝ)*X 1 1+(195665723/250000000 : ℝ)*X 1 2+(3486759193/10000000000 : ℝ)*X 2 0+(-136749043/5000000000 : ℝ)*X 2 1+(195665723/250000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c312076_s1_s1_20 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_21 : ((-134515477/1250000000 : ℝ)*X 0 0+(-3221435999/5000000000 : ℝ)*X 0 1+(4629513901/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c312076_s1_s1_21 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_22 : ((6549847009/10000000000 : ℝ)*X 1 0+(3151092983/10000000000 : ℝ)*X 1 1+(684974039/2500000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c312076_s1_s1_22 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_23 : ((57065563/125000000 : ℝ)*X 2 0+(-2291462683/5000000000 : ℝ)*X 2 1+(-1775372739/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c312076_s1_s1_23 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_27 : ((4876368957/10000000000 : ℝ)*X 0 0+(-9333599/400000000 : ℝ)*X 0 1+(1330389599/2000000000 : ℝ)*X 0 2+(4876368957/10000000000 : ℝ)*X 1 0+(-9333599/400000000 : ℝ)*X 1 1+(1330389599/2000000000 : ℝ)*X 1 2+(4876368957/10000000000 : ℝ)*X 2 0+(-9333599/400000000 : ℝ)*X 2 1+(1330389599/2000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c312076_s1_s1_27 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have ratio_s1_0 : (0 : ℝ) ≤ ((7197/25000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(7197/25000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (1456527449328892994839917132689/147650568650400000000000000000000000 : ℝ) := by norm_num
    linear_combination (37453/1000000000000 : ℝ)*(base3) + (789467/500000000000 : ℝ)*(base24) + (175438298263/100000000000 : ℝ)*(base40) + (472841/125000000000 : ℝ)*(base59) + (943967721103/100000000000 : ℝ)*(major_s1_0) + (943967721103/100000000000 : ℝ)*(major_s1_1) + (943967721103/100000000000 : ℝ)*(major_s1_2) + (209709/976562500 : ℝ)*(sp_s1_1) + (6611951779361/500000000000 : ℝ)*(sp_s1_7) + (6611844427079/500000000000 : ℝ)*(sp_s1_8) + (661192137793/50000000000 : ℝ)*(sp_s1_9) + (565544126261/100000000000 : ℝ)*(sp_s1_13) + (7402991/125000000000 : ℝ)*(sp_s1_23) + (39219/6250000000 : ℝ)*(sp_s1_27) + (2827723787551/500000000000 : ℝ)*(f.failure) + (6611951779361/500000000000 : ℝ)*(f.sum) + (16813251370471728217/66474331200000000000000000000000 : ℝ)*base62 + (30026675210537/170622000000000000000000000 : ℝ)*base65 + (42456831664637/97400000000000000000000000 : ℝ)*base66 + (60679476926353/426555000000000000000000000 : ℝ)*base69 + (5946899482365067243/11369396970000000000000000000000 : ℝ)*base71 + (295849152660779/799620000000000000000000000 : ℝ)*base72 + (272721708388647/779200000000000000000000000 : ℝ)*base74 + (4041934932529/19990500000000000000000000 : ℝ)*base77 + (2845971825383747747/3894149400000000000000000000000 : ℝ)*base78 + (1/1000000000000 : ℝ)*base82 + (63/50000000000000000 : ℝ)*base87 + (63/50000000000000000 : ℝ)*base89 + (63/50000000000000000 : ℝ)*base91 + (1/1000000000000 : ℝ)*base93 + hcertificate_margin
  have ratio_s1_1 : (0 : ℝ) ≤ ((-30897/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(-30897/100000 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) := by
    have hcertificate_margin : (0 : ℝ) ≤ (196925513257811253315385041/36930184000000000000000000000000 : ℝ) := by norm_num
    linear_combination (371461231949/200000000000 : ℝ)*(base40) + (2703249/1000000000000 : ℝ)*(base49) + (219516236797/500000000000 : ℝ)*(base59) + (8189125550691/1000000000000 : ℝ)*(major_s1_0) + (8189125550691/1000000000000 : ℝ)*(major_s1_1) + (8189125550691/1000000000000 : ℝ)*(major_s1_2) + (43919791/1000000000000 : ℝ)*(sp_s1_0) + (12947831/200000000000 : ℝ)*(sp_s1_8) + (7689373/1000000000000 : ℝ)*(sp_s1_13) + (2867995368171/250000000000 : ℝ)*(sp_s1_14) + (11471673812277/1000000000000 : ℝ)*(sp_s1_15) + (2868006348119/250000000000 : ℝ)*(sp_s1_16) + (4906216242071/1000000000000 : ℝ)*(sp_s1_20) + (71710261/250000000000 : ℝ)*(sp_s1_22) + (1226555982861/250000000000 : ℝ)*(f.failure) + (2868006348119/250000000000 : ℝ)*(f.sum) + (88215149171625145463/221581104000000000000000000000000 : ℝ)*base62 + (1494646979106541/2843700000000000000000000000 : ℝ)*base64 + (154790852595231/974000000000000000000000000 : ℝ)*base67 + (280226940177221/710925000000000000000000000 : ℝ)*base68 + (17556399609160556971/37897989900000000000000000000000 : ℝ)*base70 + (662978821837189/2665400000000000000000000000 : ℝ)*base72 + (4917681687933659/7792000000000000000000000000 : ℝ)*base74 + (100385881541927/333175000000000000000000000 : ℝ)*base77 + (1474125922408979107/12980498000000000000000000000000 : ℝ)*base79 + (1/1000000000000 : ℝ)*base80 + (3093/25000000000000000 : ℝ)*base87 + (3093/25000000000000000 : ℝ)*base89 + (3093/25000000000000000 : ℝ)*base91 + hcertificate_margin
  have ratio_s1_2 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(8851/25000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(8851/25000 : ℝ)*X 1 2) := by
    have hcertificate_margin : (0 : ℝ) ≤ (172562085704428747526851039/51921992000000000000000000000000 : ℝ) := by norm_num
    linear_combination (251239421053/100000000000 : ℝ)*(base40) + (2271869/1000000000000 : ℝ)*(base49) + (9877833439333/1000000000000 : ℝ)*(major_s1_0) + (9877833439333/1000000000000 : ℝ)*(major_s1_1) + (9877833439333/1000000000000 : ℝ)*(major_s1_2) + (32278603/500000000000 : ℝ)*(sp_s1_6) + (138822351/1000000000000 : ℝ)*(sp_s1_7) + (2164769/100000000000 : ℝ)*(sp_s1_14) + (125646067/1000000000000 : ℝ)*(sp_s1_15) + (1005411/50000000000 : ℝ)*(sp_s1_16) + (13837551972211/1000000000000 : ℝ)*(sp_s1_21) + (1729698349523/125000000000 : ℝ)*(sp_s1_22) + (864855770877/62500000000 : ℝ)*(sp_s1_23) + (2958944385687/500000000000 : ℝ)*(sp_s1_27) + (295897666429/50000000000 : ℝ)*(f.failure) + (3459428110563/250000000000 : ℝ)*(f.sum) + (234768103861622959507/664743312000000000000000000000000 : ℝ)*base62 + (904500918928079/8531100000000000000000000000 : ℝ)*base64 + (158361427410953/974000000000000000000000000 : ℝ)*base67 + (808205675088913/1066387500000000000000000000 : ℝ)*base69 + (39056088552467889781/113693969700000000000000000000000 : ℝ)*base71 + (3443163661732339/7996200000000000000000000000 : ℝ)*base73 + (2056825695137517/7792000000000000000000000000 : ℝ)*base74 + (149832329638619/1999050000000000000000000000 : ℝ)*base76 + (2106850992598117423/38941494000000000000000000000000 : ℝ)*base79 + (1/1000000000000 : ℝ)*base82 + (1323/5000000000000000 : ℝ)*base86 + (1323/5000000000000000 : ℝ)*base88 + (1323/5000000000000000 : ℝ)*base90 + hcertificate_margin
  exact ⟨ratio_s1_0,ratio_s1_1,ratio_s1_2⟩

end HlawkaSchatten.DiagonalCutoff4

theorem solution (p : ℝ) (hpa : (9/2 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (166913/100000 : ℝ) (178281/100000 : ℝ) (78337/100000 : ℝ) X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, false, true], ![true, true, true]])
    (hprev0 : (0 : ℝ) ≤ ((39981/50000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(39981/50000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-487/625 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(-487/625 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(85311/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(85311/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((7197/25000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(7197/25000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-30897/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(-30897/100000 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(8851/25000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(8851/25000 : ℝ)*X 1 2) := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c312076_s1 p hpa hpb X hX hprev0

#print axioms solution
