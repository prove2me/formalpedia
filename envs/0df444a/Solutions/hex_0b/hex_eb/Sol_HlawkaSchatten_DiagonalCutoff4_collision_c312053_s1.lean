-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c312053_s1
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-29T00:18:43.505066+00:00
-- url     : https://prove2.me/submissions/5342a5fc-0fb7-431f-bb99-5348a37fe77e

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
theorem collision_support_c312053_s1_s1_0 (p : ℝ) (hpa : (9/2 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-207401419/1250000000 : ℝ)*x 0 + (2624572351/5000000000 : ℝ)*x 1 + (341850791/625000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (207401419/1250000000 : ℝ)^73 ≤ (5010681018119/50000000000000 : ℝ)^57 := by
    have hnat : (207401419 : ℕ)^73*50000000000000^57 ≤ 5010681018119^57*1250000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      207401419 1250000000 5010681018119 50000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2624572351/5000000000 : ℝ)^73 ≤ (1752172661349/4000000000000 : ℝ)^57 := by
    have hnat : (2624572351 : ℕ)^73*4000000000000^57 ≤ 1752172661349^57*5000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2624572351 5000000000 1752172661349 4000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (341850791/625000000 : ℝ)^73 ≤ (5771790177861/12500000000000 : ℝ)^57 := by
    have hnat : (341850791 : ℕ)^73*12500000000000^57 ≤ 5771790177861^57*625000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      341850791 625000000 5771790177861 12500000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (73/16 : ℝ)) 73 57 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-207401419/1250000000 : ℝ), (2624572351/5000000000 : ℝ), (341850791/625000000 : ℝ)] ![(5010681018119/50000000000000 : ℝ), (1752172661349/4000000000000 : ℝ), (5771790177861/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-207401419/1250000000 : ℝ)|^73 ≤ (5010681018119/50000000000000 : ℝ)^57
        have hw : |(-207401419/1250000000 : ℝ)|=(207401419/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2624572351/5000000000 : ℝ)|^73 ≤ (1752172661349/4000000000000 : ℝ)^57
        have hw : |(2624572351/5000000000 : ℝ)|=(2624572351/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(341850791/625000000 : ℝ)|^73 ≤ (5771790177861/12500000000000 : ℝ)^57
        have hw : |(341850791/625000000 : ℝ)|=(341850791/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c312053_s1_s1_1 (p : ℝ) (hpa : (9/2 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ)) (x : Fin 3 → ℝ) :
    (453019733/1000000000 : ℝ)*x 0 + (-477296007/5000000000 : ℝ)*x 1 + (528391/800000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (453019733/1000000000 : ℝ)^73 ≤ (36273427308107/100000000000000 : ℝ)^57 := by
    have hnat : (453019733 : ℕ)^73*100000000000000^57 ≤ 36273427308107^57*1000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      453019733 1000000000 36273427308107 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (477296007/5000000000 : ℝ)^73 ≤ (617107572371/12500000000000 : ℝ)^57 := by
    have hnat : (477296007 : ℕ)^73*12500000000000^57 ≤ 617107572371^57*5000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      477296007 5000000000 617107572371 12500000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (528391/800000 : ℝ)^73 ≤ (58789712105511/100000000000000 : ℝ)^57 := by
    have hnat : (528391 : ℕ)^73*100000000000000^57 ≤ 58789712105511^57*800000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      528391 800000 58789712105511 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (73/16 : ℝ)) 73 57 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(453019733/1000000000 : ℝ), (-477296007/5000000000 : ℝ), (528391/800000 : ℝ)] ![(36273427308107/100000000000000 : ℝ), (617107572371/12500000000000 : ℝ), (58789712105511/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(453019733/1000000000 : ℝ)|^73 ≤ (36273427308107/100000000000000 : ℝ)^57
        have hw : |(453019733/1000000000 : ℝ)|=(453019733/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-477296007/5000000000 : ℝ)|^73 ≤ (617107572371/12500000000000 : ℝ)^57
        have hw : |(-477296007/5000000000 : ℝ)|=(477296007/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(528391/800000 : ℝ)|^73 ≤ (58789712105511/100000000000000 : ℝ)^57
        have hw : |(528391/800000 : ℝ)|=(528391/800000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c312053_s1_s1_2 (p : ℝ) (hpa : (9/2 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ)) (x : Fin 3 → ℝ) :
    (4554691293/10000000000 : ℝ)*x 0 + (103386449/156250000 : ℝ)*x 1 + (-895731801/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4554691293/10000000000 : ℝ)^73 ≤ (9131198473781/25000000000000 : ℝ)^57 := by
    have hnat : (4554691293 : ℕ)^73*25000000000000^57 ≤ 9131198473781^57*10000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4554691293 10000000000 9131198473781 25000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (103386449/156250000 : ℝ)^73 ≤ (58924775258773/100000000000000 : ℝ)^57 := by
    have hnat : (103386449 : ℕ)^73*100000000000000^57 ≤ 58924775258773^57*156250000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      103386449 156250000 58924775258773 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (895731801/10000000000 : ℝ)^73 ≤ (910086166867/20000000000000 : ℝ)^57 := by
    have hnat : (895731801 : ℕ)^73*20000000000000^57 ≤ 910086166867^57*10000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      895731801 10000000000 910086166867 20000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (73/16 : ℝ)) 73 57 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4554691293/10000000000 : ℝ), (103386449/156250000 : ℝ), (-895731801/10000000000 : ℝ)] ![(9131198473781/25000000000000 : ℝ), (58924775258773/100000000000000 : ℝ), (910086166867/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4554691293/10000000000 : ℝ)|^73 ≤ (9131198473781/25000000000000 : ℝ)^57
        have hw : |(4554691293/10000000000 : ℝ)|=(4554691293/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(103386449/156250000 : ℝ)|^73 ≤ (58924775258773/100000000000000 : ℝ)^57
        have hw : |(103386449/156250000 : ℝ)|=(103386449/156250000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-895731801/10000000000 : ℝ)|^73 ≤ (910086166867/20000000000000 : ℝ)^57
        have hw : |(-895731801/10000000000 : ℝ)|=(895731801/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c312053_s1_s1_7 (p : ℝ) (hpa : (9/2 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-14623513/78125000 : ℝ)*x 0 + (3546727593/10000000000 : ℝ)*x 1 + (1373365241/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (14623513/78125000 : ℝ)^73 ≤ (11694570153207/100000000000000 : ℝ)^57 := by
    have hnat : (14623513 : ℕ)^73*100000000000000^57 ≤ 11694570153207^57*78125000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      14623513 78125000 11694570153207 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3546727593/10000000000 : ℝ)^73 ≤ (13256647891147/50000000000000 : ℝ)^57 := by
    have hnat : (3546727593 : ℕ)^73*50000000000000^57 ≤ 13256647891147^57*10000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3546727593 10000000000 13256647891147 50000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1373365241/2000000000 : ℝ)^73 ≤ (61792134056471/100000000000000 : ℝ)^57 := by
    have hnat : (1373365241 : ℕ)^73*100000000000000^57 ≤ 61792134056471^57*2000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1373365241 2000000000 61792134056471 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (73/16 : ℝ)) 73 57 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-14623513/78125000 : ℝ), (3546727593/10000000000 : ℝ), (1373365241/2000000000 : ℝ)] ![(11694570153207/100000000000000 : ℝ), (13256647891147/50000000000000 : ℝ), (61792134056471/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-14623513/78125000 : ℝ)|^73 ≤ (11694570153207/100000000000000 : ℝ)^57
        have hw : |(-14623513/78125000 : ℝ)|=(14623513/78125000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3546727593/10000000000 : ℝ)|^73 ≤ (13256647891147/50000000000000 : ℝ)^57
        have hw : |(3546727593/10000000000 : ℝ)|=(3546727593/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1373365241/2000000000 : ℝ)|^73 ≤ (61792134056471/100000000000000 : ℝ)^57
        have hw : |(1373365241/2000000000 : ℝ)|=(1373365241/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c312053_s1_s1_8 (p : ℝ) (hpa : (9/2 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ)) (x : Fin 3 → ℝ) :
    (3066034327/10000000000 : ℝ)*x 0 + (-160812713/5000000000 : ℝ)*x 1 + (8135164801/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (3066034327/10000000000 : ℝ)^73 ≤ (11000901699063/50000000000000 : ℝ)^57 := by
    have hnat : (3066034327 : ℕ)^73*50000000000000^57 ≤ 11000901699063^57*10000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3066034327 10000000000 11000901699063 50000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (160812713/5000000000 : ℝ)^73 ≤ (245126916141/20000000000000 : ℝ)^57 := by
    have hnat : (160812713 : ℕ)^73*20000000000000^57 ≤ 245126916141^57*5000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      160812713 5000000000 245126916141 20000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (8135164801/10000000000 : ℝ)^73 ≤ (76772562014373/100000000000000 : ℝ)^57 := by
    have hnat : (8135164801 : ℕ)^73*100000000000000^57 ≤ 76772562014373^57*10000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      8135164801 10000000000 76772562014373 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (73/16 : ℝ)) 73 57 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(3066034327/10000000000 : ℝ), (-160812713/5000000000 : ℝ), (8135164801/10000000000 : ℝ)] ![(11000901699063/50000000000000 : ℝ), (245126916141/20000000000000 : ℝ), (76772562014373/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(3066034327/10000000000 : ℝ)|^73 ≤ (11000901699063/50000000000000 : ℝ)^57
        have hw : |(3066034327/10000000000 : ℝ)|=(3066034327/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-160812713/5000000000 : ℝ)|^73 ≤ (245126916141/20000000000000 : ℝ)^57
        have hw : |(-160812713/5000000000 : ℝ)|=(160812713/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(8135164801/10000000000 : ℝ)|^73 ≤ (76772562014373/100000000000000 : ℝ)^57
        have hw : |(8135164801/10000000000 : ℝ)|=(8135164801/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c312053_s1_s1_9 (p : ℝ) (hpa : (9/2 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ)) (x : Fin 3 → ℝ) :
    (1546699637/5000000000 : ℝ)*x 0 + (4072161489/5000000000 : ℝ)*x 1 + (-48918221/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1546699637/5000000000 : ℝ)^73 ≤ (4450721918163/20000000000000 : ℝ)^57 := by
    have hnat : (1546699637 : ℕ)^73*20000000000000^57 ≤ 4450721918163^57*5000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1546699637 5000000000 4450721918163 20000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4072161489/5000000000 : ℝ)^73 ≤ (76883266523533/100000000000000 : ℝ)^57 := by
    have hnat : (4072161489 : ℕ)^73*100000000000000^57 ≤ 76883266523533^57*5000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4072161489 5000000000 76883266523533 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (48918221/2000000000 : ℝ)^73 ≤ (863123864913/100000000000000 : ℝ)^57 := by
    have hnat : (48918221 : ℕ)^73*100000000000000^57 ≤ 863123864913^57*2000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      48918221 2000000000 863123864913 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (73/16 : ℝ)) 73 57 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1546699637/5000000000 : ℝ), (4072161489/5000000000 : ℝ), (-48918221/2000000000 : ℝ)] ![(4450721918163/20000000000000 : ℝ), (76883266523533/100000000000000 : ℝ), (863123864913/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1546699637/5000000000 : ℝ)|^73 ≤ (4450721918163/20000000000000 : ℝ)^57
        have hw : |(1546699637/5000000000 : ℝ)|=(1546699637/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4072161489/5000000000 : ℝ)|^73 ≤ (76883266523533/100000000000000 : ℝ)^57
        have hw : |(4072161489/5000000000 : ℝ)|=(4072161489/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-48918221/2000000000 : ℝ)|^73 ≤ (863123864913/100000000000000 : ℝ)^57
        have hw : |(-48918221/2000000000 : ℝ)|=(48918221/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c312053_s1_s1_13 (p : ℝ) (hpa : (9/2 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ)) (x : Fin 3 → ℝ) :
    (144294017/250000000 : ℝ)*x 0 + (5726536211/10000000000 : ℝ)*x 1 + (38901703/1000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (144294017/250000000 : ℝ)^73 ≤ (24733019784321/50000000000000 : ℝ)^57 := by
    have hnat : (144294017 : ℕ)^73*50000000000000^57 ≤ 24733019784321^57*250000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      144294017 250000000 24733019784321 50000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5726536211/10000000000 : ℝ)^73 ≤ (48970199588281/100000000000000 : ℝ)^57 := by
    have hnat : (5726536211 : ℕ)^73*100000000000000^57 ≤ 48970199588281^57*10000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5726536211 10000000000 48970199588281 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (38901703/1000000000 : ℝ)^73 ≤ (3909402071/250000000000 : ℝ)^57 := by
    have hnat : (38901703 : ℕ)^73*250000000000^57 ≤ 3909402071^57*1000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      38901703 1000000000 3909402071 250000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (73/16 : ℝ)) 73 57 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(144294017/250000000 : ℝ), (5726536211/10000000000 : ℝ), (38901703/1000000000 : ℝ)] ![(24733019784321/50000000000000 : ℝ), (48970199588281/100000000000000 : ℝ), (3909402071/250000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(144294017/250000000 : ℝ)|^73 ≤ (24733019784321/50000000000000 : ℝ)^57
        have hw : |(144294017/250000000 : ℝ)|=(144294017/250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5726536211/10000000000 : ℝ)|^73 ≤ (48970199588281/100000000000000 : ℝ)^57
        have hw : |(5726536211/10000000000 : ℝ)|=(5726536211/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(38901703/1000000000 : ℝ)|^73 ≤ (3909402071/250000000000 : ℝ)^57
        have hw : |(38901703/1000000000 : ℝ)|=(38901703/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c312053_s1_s1_14 (p : ℝ) (hpa : (9/2 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-608326459/5000000000 : ℝ)*x 0 + (3512121819/10000000000 : ℝ)*x 1 + (915209143/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (608326459/5000000000 : ℝ)^73 ≤ (1683881009341/25000000000000 : ℝ)^57 := by
    have hnat : (608326459 : ℕ)^73*25000000000000^57 ≤ 1683881009341^57*5000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      608326459 5000000000 1683881009341 25000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3512121819/10000000000 : ℝ)^73 ≤ (6545610535459/25000000000000 : ℝ)^57 := by
    have hnat : (3512121819 : ℕ)^73*25000000000000^57 ≤ 6545610535459^57*10000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3512121819 10000000000 6545610535459 25000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (915209143/1250000000 : ℝ)^73 ≤ (6708203381099/10000000000000 : ℝ)^57 := by
    have hnat : (915209143 : ℕ)^73*10000000000000^57 ≤ 6708203381099^57*1250000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      915209143 1250000000 6708203381099 10000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (73/16 : ℝ)) 73 57 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-608326459/5000000000 : ℝ), (3512121819/10000000000 : ℝ), (915209143/1250000000 : ℝ)] ![(1683881009341/25000000000000 : ℝ), (6545610535459/25000000000000 : ℝ), (6708203381099/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-608326459/5000000000 : ℝ)|^73 ≤ (1683881009341/25000000000000 : ℝ)^57
        have hw : |(-608326459/5000000000 : ℝ)|=(608326459/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3512121819/10000000000 : ℝ)|^73 ≤ (6545610535459/25000000000000 : ℝ)^57
        have hw : |(3512121819/10000000000 : ℝ)|=(3512121819/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(915209143/1250000000 : ℝ)|^73 ≤ (6708203381099/10000000000000 : ℝ)^57
        have hw : |(915209143/1250000000 : ℝ)|=(915209143/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c312053_s1_s1_15 (p : ℝ) (hpa : (9/2 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ)) (x : Fin 3 → ℝ) :
    (457019237/2500000000 : ℝ)*x 0 + (-237038807/2500000000 : ℝ)*x 1 + (8707732533/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (457019237/2500000000 : ℝ)^73 ≤ (453831897759/4000000000000 : ℝ)^57 := by
    have hnat : (457019237 : ℕ)^73*4000000000000^57 ≤ 453831897759^57*2500000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      457019237 2500000000 453831897759 4000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (237038807/2500000000 : ℝ)^73 ≤ (4894267574999/100000000000000 : ℝ)^57 := by
    have hnat : (237038807 : ℕ)^73*100000000000000^57 ≤ 4894267574999^57*2500000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      237038807 2500000000 4894267574999 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (8707732533/10000000000 : ℝ)^73 ≤ (83759934974213/100000000000000 : ℝ)^57 := by
    have hnat : (8707732533 : ℕ)^73*100000000000000^57 ≤ 83759934974213^57*10000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      8707732533 10000000000 83759934974213 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (73/16 : ℝ)) 73 57 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(457019237/2500000000 : ℝ), (-237038807/2500000000 : ℝ), (8707732533/10000000000 : ℝ)] ![(453831897759/4000000000000 : ℝ), (4894267574999/100000000000000 : ℝ), (83759934974213/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(457019237/2500000000 : ℝ)|^73 ≤ (453831897759/4000000000000 : ℝ)^57
        have hw : |(457019237/2500000000 : ℝ)|=(457019237/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-237038807/2500000000 : ℝ)|^73 ≤ (4894267574999/100000000000000 : ℝ)^57
        have hw : |(-237038807/2500000000 : ℝ)|=(237038807/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(8707732533/10000000000 : ℝ)|^73 ≤ (83759934974213/100000000000000 : ℝ)^57
        have hw : |(8707732533/10000000000 : ℝ)|=(8707732533/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c312053_s1_s1_16 (p : ℝ) (hpa : (9/2 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ)) (x : Fin 3 → ℝ) :
    (1592479057/2500000000 : ℝ)*x 0 + (5078797661/10000000000 : ℝ)*x 1 + (-112447739/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1592479057/2500000000 : ℝ)^73 ≤ (56124658658667/100000000000000 : ℝ)^57 := by
    have hnat : (1592479057 : ℕ)^73*100000000000000^57 ≤ 56124658658667^57*2500000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1592479057 2500000000 56124658658667 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5078797661/10000000000 : ℝ)^73 ≤ (41992089209247/100000000000000 : ℝ)^57 := by
    have hnat : (5078797661 : ℕ)^73*100000000000000^57 ≤ 41992089209247^57*10000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5078797661 10000000000 41992089209247 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (112447739/2500000000 : ℝ)^73 ≤ (1883252117411/100000000000000 : ℝ)^57 := by
    have hnat : (112447739 : ℕ)^73*100000000000000^57 ≤ 1883252117411^57*2500000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      112447739 2500000000 1883252117411 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (73/16 : ℝ)) 73 57 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1592479057/2500000000 : ℝ), (5078797661/10000000000 : ℝ), (-112447739/2500000000 : ℝ)] ![(56124658658667/100000000000000 : ℝ), (41992089209247/100000000000000 : ℝ), (1883252117411/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1592479057/2500000000 : ℝ)|^73 ≤ (56124658658667/100000000000000 : ℝ)^57
        have hw : |(1592479057/2500000000 : ℝ)|=(1592479057/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5078797661/10000000000 : ℝ)|^73 ≤ (41992089209247/100000000000000 : ℝ)^57
        have hw : |(5078797661/10000000000 : ℝ)|=(5078797661/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-112447739/2500000000 : ℝ)|^73 ≤ (1883252117411/100000000000000 : ℝ)^57
        have hw : |(-112447739/2500000000 : ℝ)|=(112447739/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c312053_s1_s1_20 (p : ℝ) (hpa : (9/2 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ)) (x : Fin 3 → ℝ) :
    (4585496483/5000000000 : ℝ)*x 0 + (281665759/2000000000 : ℝ)*x 1 + (537789651/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4585496483/5000000000 : ℝ)^73 ≤ (22377242867423/25000000000000 : ℝ)^57 := by
    have hnat : (4585496483 : ℕ)^73*25000000000000^57 ≤ 22377242867423^57*5000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4585496483 5000000000 22377242867423 25000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (281665759/2000000000 : ℝ)^73 ≤ (2030877853109/25000000000000 : ℝ)^57 := by
    have hnat : (281665759 : ℕ)^73*25000000000000^57 ≤ 2030877853109^57*2000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      281665759 2000000000 2030877853109 25000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (537789651/10000000000 : ℝ)^73 ≤ (2367517106391/100000000000000 : ℝ)^57 := by
    have hnat : (537789651 : ℕ)^73*100000000000000^57 ≤ 2367517106391^57*10000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      537789651 10000000000 2367517106391 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (73/16 : ℝ)) 73 57 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4585496483/5000000000 : ℝ), (281665759/2000000000 : ℝ), (537789651/10000000000 : ℝ)] ![(22377242867423/25000000000000 : ℝ), (2030877853109/25000000000000 : ℝ), (2367517106391/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4585496483/5000000000 : ℝ)|^73 ≤ (22377242867423/25000000000000 : ℝ)^57
        have hw : |(4585496483/5000000000 : ℝ)|=(4585496483/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(281665759/2000000000 : ℝ)|^73 ≤ (2030877853109/25000000000000 : ℝ)^57
        have hw : |(281665759/2000000000 : ℝ)|=(281665759/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(537789651/10000000000 : ℝ)|^73 ≤ (2367517106391/100000000000000 : ℝ)^57
        have hw : |(537789651/10000000000 : ℝ)|=(537789651/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c312053_s1_s1_21 (p : ℝ) (hpa : (9/2 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-599686461/5000000000 : ℝ)*x 0 + (6917528563/10000000000 : ℝ)*x 1 + (2004102841/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (599686461/5000000000 : ℝ)^73 ≤ (1322650420969/20000000000000 : ℝ)^57 := by
    have hnat : (599686461 : ℕ)^73*20000000000000^57 ≤ 1322650420969^57*5000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      599686461 5000000000 1322650420969 20000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (6917528563/10000000000 : ℝ)^73 ≤ (62377061953941/100000000000000 : ℝ)^57 := by
    have hnat : (6917528563 : ℕ)^73*100000000000000^57 ≤ 62377061953941^57*10000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6917528563 10000000000 62377061953941 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2004102841/5000000000 : ℝ)^73 ≤ (6201937184879/20000000000000 : ℝ)^57 := by
    have hnat : (2004102841 : ℕ)^73*20000000000000^57 ≤ 6201937184879^57*5000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2004102841 5000000000 6201937184879 20000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (73/16 : ℝ)) 73 57 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-599686461/5000000000 : ℝ), (6917528563/10000000000 : ℝ), (2004102841/5000000000 : ℝ)] ![(1322650420969/20000000000000 : ℝ), (62377061953941/100000000000000 : ℝ), (6201937184879/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-599686461/5000000000 : ℝ)|^73 ≤ (1322650420969/20000000000000 : ℝ)^57
        have hw : |(-599686461/5000000000 : ℝ)|=(599686461/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(6917528563/10000000000 : ℝ)|^73 ≤ (62377061953941/100000000000000 : ℝ)^57
        have hw : |(6917528563/10000000000 : ℝ)|=(6917528563/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2004102841/5000000000 : ℝ)|^73 ≤ (6201937184879/20000000000000 : ℝ)^57
        have hw : |(2004102841/5000000000 : ℝ)|=(2004102841/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c312053_s1_s1_22 (p : ℝ) (hpa : (9/2 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ)) (x : Fin 3 → ℝ) :
    (3161581949/5000000000 : ℝ)*x 0 + (-391687677/10000000000 : ℝ)*x 1 + (5157270553/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (3161581949/5000000000 : ℝ)^73 ≤ (55597643796661/100000000000000 : ℝ)^57 := by
    have hnat : (3161581949 : ℕ)^73*100000000000000^57 ≤ 55597643796661^57*5000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3161581949 5000000000 55597643796661 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (391687677/10000000000 : ℝ)^73 ≤ (1577522898777/100000000000000 : ℝ)^57 := by
    have hnat : (391687677 : ℕ)^73*100000000000000^57 ≤ 1577522898777^57*10000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      391687677 10000000000 1577522898777 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5157270553/10000000000 : ℝ)^73 ≤ (42824833290767/100000000000000 : ℝ)^57 := by
    have hnat : (5157270553 : ℕ)^73*100000000000000^57 ≤ 42824833290767^57*10000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5157270553 10000000000 42824833290767 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (73/16 : ℝ)) 73 57 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(3161581949/5000000000 : ℝ), (-391687677/10000000000 : ℝ), (5157270553/10000000000 : ℝ)] ![(55597643796661/100000000000000 : ℝ), (1577522898777/100000000000000 : ℝ), (42824833290767/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(3161581949/5000000000 : ℝ)|^73 ≤ (55597643796661/100000000000000 : ℝ)^57
        have hw : |(3161581949/5000000000 : ℝ)|=(3161581949/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-391687677/10000000000 : ℝ)|^73 ≤ (1577522898777/100000000000000 : ℝ)^57
        have hw : |(-391687677/10000000000 : ℝ)|=(391687677/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5157270553/10000000000 : ℝ)|^73 ≤ (42824833290767/100000000000000 : ℝ)^57
        have hw : |(5157270553/10000000000 : ℝ)|=(5157270553/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c312053_s1_s1_23 (p : ℝ) (hpa : (9/2 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ)) (x : Fin 3 → ℝ) :
    (1857762979/10000000000 : ℝ)*x 0 + (8707864621/10000000000 : ℝ)*x 1 + (-28498093/312500000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1857762979/10000000000 : ℝ)^73 ≤ (11582294409043/100000000000000 : ℝ)^57 := by
    have hnat : (1857762979 : ℕ)^73*100000000000000^57 ≤ 11582294409043^57*10000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1857762979 10000000000 11582294409043 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (8707864621/10000000000 : ℝ)^73 ≤ (83761562183987/100000000000000 : ℝ)^57 := by
    have hnat : (8707864621 : ℕ)^73*100000000000000^57 ≤ 83761562183987^57*10000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      8707864621 10000000000 83761562183987 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (28498093/312500000 : ℝ)^73 ≤ (931228679247/20000000000000 : ℝ)^57 := by
    have hnat : (28498093 : ℕ)^73*20000000000000^57 ≤ 931228679247^57*312500000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      28498093 312500000 931228679247 20000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (73/16 : ℝ)) 73 57 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1857762979/10000000000 : ℝ), (8707864621/10000000000 : ℝ), (-28498093/312500000 : ℝ)] ![(11582294409043/100000000000000 : ℝ), (83761562183987/100000000000000 : ℝ), (931228679247/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1857762979/10000000000 : ℝ)|^73 ≤ (11582294409043/100000000000000 : ℝ)^57
        have hw : |(1857762979/10000000000 : ℝ)|=(1857762979/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(8707864621/10000000000 : ℝ)|^73 ≤ (83761562183987/100000000000000 : ℝ)^57
        have hw : |(8707864621/10000000000 : ℝ)|=(8707864621/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-28498093/312500000 : ℝ)|^73 ≤ (931228679247/20000000000000 : ℝ)^57
        have hw : |(-28498093/312500000 : ℝ)|=(28498093/312500000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c312053_s1_s1_27 (p : ℝ) (hpa : (9/2 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ)) (x : Fin 3 → ℝ) :
    (4623613609/5000000000 : ℝ)*x 0 + (255815923/2500000000 : ℝ)*x 1 + (832126063/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4623613609/5000000000 : ℝ)^73 ≤ (90462983240673/100000000000000 : ℝ)^57 := by
    have hnat : (4623613609 : ℕ)^73*100000000000000^57 ≤ 90462983240673^57*5000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4623613609 5000000000 90462983240673 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (255815923/2500000000 : ℝ)^73 ≤ (5396216145587/100000000000000 : ℝ)^57 := by
    have hnat : (255815923 : ℕ)^73*100000000000000^57 ≤ 5396216145587^57*2500000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      255815923 2500000000 5396216145587 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (832126063/10000000000 : ℝ)^73 ≤ (64700009387/1562500000000 : ℝ)^57 := by
    have hnat : (832126063 : ℕ)^73*1562500000000^57 ≤ 64700009387^57*10000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      832126063 10000000000 64700009387 1562500000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (73/16 : ℝ)) 73 57 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4623613609/5000000000 : ℝ), (255815923/2500000000 : ℝ), (832126063/10000000000 : ℝ)] ![(90462983240673/100000000000000 : ℝ), (5396216145587/100000000000000 : ℝ), (64700009387/1562500000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4623613609/5000000000 : ℝ)|^73 ≤ (90462983240673/100000000000000 : ℝ)^57
        have hw : |(4623613609/5000000000 : ℝ)|=(4623613609/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(255815923/2500000000 : ℝ)|^73 ≤ (5396216145587/100000000000000 : ℝ)^57
        have hw : |(255815923/2500000000 : ℝ)|=(255815923/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(832126063/10000000000 : ℝ)|^73 ≤ (64700009387/1562500000000 : ℝ)^57
        have hw : |(832126063/10000000000 : ℝ)|=(832126063/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_c312053_s1 (p : ℝ) (hpa : (9/2 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (166913/100000 : ℝ) (178281/100000 : ℝ) (78337/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, false, true]])
    (hprev0 : (0 : ℝ) ≤ ((16853/20000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(16853/20000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(21209/25000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(21209/25000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(83857/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(83857/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((16139/25000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(16139/25000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(13803/20000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(13803/20000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(8473/12500 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(8473/12500 : ℝ)*X 1 2) := by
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
  have main1 : (78337/100000 : ℝ)*P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.main 1
    change (78337/100000 : ℝ)*P 1 ≤ ((1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order1 : 0 ≤ ((-1 : ℝ)*(X 0 2+X 2 2)) ∧ ((-1 : ℝ)*(X 0 2+X 2 2)) ≤ ((1 : ℝ)*(X 0 0+X 2 0)) ∧ ((1 : ℝ)*(X 0 0+X 2 0)) ≤ ((1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.ordered 1
    change 0 ≤ ((-1 : ℝ)*pair X 1 2) ∧ ((-1 : ℝ)*pair X 1 2) ≤ ((1 : ℝ)*pair X 1 0) ∧ ((1 : ℝ)*pair X 1 0) ≤ ((1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main2 : (78337/100000 : ℝ)*P 2 ≤ ((1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.main 2
    change (78337/100000 : ℝ)*P 2 ≤ ((1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order2 : 0 ≤ ((-1 : ℝ)*(X 0 1+X 1 1)) ∧ ((-1 : ℝ)*(X 0 1+X 1 1)) ≤ ((1 : ℝ)*(X 0 0+X 1 0)) ∧ ((1 : ℝ)*(X 0 0+X 1 0)) ≤ ((1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.ordered 2
    change 0 ≤ ((-1 : ℝ)*pair X 2 1) ∧ ((-1 : ℝ)*pair X 2 1) ≤ ((1 : ℝ)*pair X 2 0) ∧ ((1 : ℝ)*pair X 2 0) ≤ ((1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have base7 : ((1 : ℝ)*T) ≤ (178281/100000 : ℝ) := by
    linarith only [f.Tcap]
  have base27 : ((1 : ℝ)*X 0 0+(1 : ℝ)*X 1 0+(1 : ℝ)*X 2 0+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    linarith only [(f.column 0).2]
  have base40 : ((-1 : ℝ)*X 1 1+(1 : ℝ)*X 1 2+(-1 : ℝ)*X 2 1+(1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order0.2.1]
  have base43 : ((-1 : ℝ)*N 0+(-1 : ℝ)*N 2+(1 : ℝ)*P 1) ≤ (0 : ℝ) := by
    linarith only [f.Ptriangle 1,f.sum]
  have base49 : ((1 : ℝ)*X 0 2+(1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order1.1]
  have base59 : ((1 : ℝ)*X 0 1+(1 : ℝ)*X 1 1) ≤ (0 : ℝ) := by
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
  have s1_pow0 : (16853/20000 : ℝ) ^ (9/2 : ℝ) ≤ (5785255262347509659/12500000000000000000 : ℝ) := by
    have hpowers : (16853/20000 : ℝ)^9 ≤ (5785255262347509659/12500000000000000000 : ℝ)^2 := by
      have hnat : (16853 : ℕ)^9*12500000000000000000^2 ≤ 5785255262347509659^2*20000^9 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        16853 20000 5785255262347509659 12500000000000000000 9 2 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (16853/20000 : ℝ)) (X := (5785255262347509659/12500000000000000000 : ℝ)) (by norm_num) (by norm_num) 9 2 (by norm_num) hpowers
    exact h
  have s1_corner0a : (18285255262347509659/12500000000000000000 : ℝ) ≤ (10882009841170171/10000000000000000 : ℝ) ^ (9/2 : ℝ) := by
    have hpowers : (18285255262347509659/12500000000000000000 : ℝ)^2 ≤ (10882009841170171/10000000000000000 : ℝ)^9 := by
      have hnat : (18285255262347509659 : ℕ)^2*10000000000000000^9 ≤ 10882009841170171^9*12500000000000000000^2 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        18285255262347509659 12500000000000000000 10882009841170171 10000000000000000 2 9 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10882009841170171/10000000000000000 : ℝ)) (X := (18285255262347509659/12500000000000000000 : ℝ)) (by norm_num) 9 2 (by norm_num) hpowers
    exact h
  have s1_corner0b : (12035255262347509659/6250000000000000000 : ℝ) ≤ (144593565165581/125000000000000 : ℝ) ^ (9/2 : ℝ) := by
    have hpowers : (12035255262347509659/6250000000000000000 : ℝ)^2 ≤ (144593565165581/125000000000000 : ℝ)^9 := by
      have hnat : (12035255262347509659 : ℕ)^2*125000000000000^9 ≤ 144593565165581^9*6250000000000000000^2 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        12035255262347509659 6250000000000000000 144593565165581 125000000000000 2 9 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (144593565165581/125000000000000 : ℝ)) (X := (12035255262347509659/6250000000000000000 : ℝ)) (by norm_num) 9 2 (by norm_num) hpowers
    exact h
  have major_s1_0 : P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0))+(882009841170171/8426500000000000 : ℝ)*((1 : ℝ)*(X 1 1+X 2 1))+(36077651161911/443500000000000 : ℝ)*((1 : ℝ)*(X 1 2+X 2 2)) := by
    have hh := chart_majorant (a := (9/2 : ℝ)) (rho := (16853/20000 : ℝ)) (alpha := (882009841170171/8426500000000000 : ℝ)) (beta := (36077651161911/443500000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s1_pow0,s1_corner0a]) (by linarith only [s1_pow0,s1_corner0b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, false, true]] hX 0 (by
        change ((1 : ℝ)*pair X 0 1) ≤ (16853/20000 : ℝ)*((1 : ℝ)*pair X 0 0)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s0_0])
    change lpNorm p (pair X 0) ≤ ((1 : ℝ)*pair X 0 0)+(882009841170171/8426500000000000 : ℝ)*((1 : ℝ)*pair X 0 1)+(36077651161911/443500000000000 : ℝ)*((1 : ℝ)*pair X 0 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s1_pow1 : (21209/25000 : ℝ) ^ (9/2 : ℝ) ≤ (47710154774955480343/100000000000000000000 : ℝ) := by
    have hpowers : (21209/25000 : ℝ)^9 ≤ (47710154774955480343/100000000000000000000 : ℝ)^2 := by
      have hnat : (21209 : ℕ)^9*100000000000000000000^2 ≤ 47710154774955480343^2*25000^9 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        21209 25000 47710154774955480343 100000000000000000000 9 2 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (21209/25000 : ℝ)) (X := (47710154774955480343/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 9 2 (by norm_num) hpowers
    exact h
  have s1_corner1a : (147710154774955480343/100000000000000000000 : ℝ) ≤ (5452764602826989/5000000000000000 : ℝ) ^ (9/2 : ℝ) := by
    have hpowers : (147710154774955480343/100000000000000000000 : ℝ)^2 ≤ (5452764602826989/5000000000000000 : ℝ)^9 := by
      have hnat : (147710154774955480343 : ℕ)^2*5000000000000000^9 ≤ 5452764602826989^9*100000000000000000000^2 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        147710154774955480343 100000000000000000000 5452764602826989 5000000000000000 2 9 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5452764602826989/5000000000000000 : ℝ)) (X := (147710154774955480343/100000000000000000000 : ℝ)) (by norm_num) 9 2 (by norm_num) hpowers
    exact h
  have s1_corner1b : (97710154774955480343/50000000000000000000 : ℝ) ≤ (11605395160214003/10000000000000000 : ℝ) ^ (9/2 : ℝ) := by
    have hpowers : (97710154774955480343/50000000000000000000 : ℝ)^2 ≤ (11605395160214003/10000000000000000 : ℝ)^9 := by
      have hnat : (97710154774955480343 : ℕ)^2*10000000000000000^9 ≤ 11605395160214003^9*50000000000000000000^2 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        97710154774955480343 50000000000000000000 11605395160214003 10000000000000000 2 9 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (11605395160214003/10000000000000000 : ℝ)) (X := (97710154774955480343/50000000000000000000 : ℝ)) (by norm_num) 9 2 (by norm_num) hpowers
    exact h
  have major_s1_1 : P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1))+(452764602826989/4241800000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 2 0))+(27994638182401/339344000000000 : ℝ)*((-1 : ℝ)*(X 0 2+X 2 2)) := by
    have hh := chart_majorant (a := (9/2 : ℝ)) (rho := (21209/25000 : ℝ)) (alpha := (452764602826989/4241800000000000 : ℝ)) (beta := (27994638182401/339344000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s1_pow1,s1_corner1a]) (by linarith only [s1_pow1,s1_corner1b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, false, true]] hX 1 (by
        change ((1 : ℝ)*pair X 1 0) ≤ (21209/25000 : ℝ)*((1 : ℝ)*pair X 1 1)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s0_1])
    change lpNorm p (pair X 1) ≤ ((1 : ℝ)*pair X 1 1)+(452764602826989/4241800000000000 : ℝ)*((1 : ℝ)*pair X 1 0)+(27994638182401/339344000000000 : ℝ)*((-1 : ℝ)*pair X 1 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s1_pow2 : (83857/100000 : ℝ) ^ (9/2 : ℝ) ≤ (45282140323841079193/100000000000000000000 : ℝ) := by
    have hpowers : (83857/100000 : ℝ)^9 ≤ (45282140323841079193/100000000000000000000 : ℝ)^2 := by
      have hnat : (83857 : ℕ)^9*100000000000000000000^2 ≤ 45282140323841079193^2*100000^9 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        83857 100000 45282140323841079193 100000000000000000000 9 2 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (83857/100000 : ℝ)) (X := (45282140323841079193/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 9 2 (by norm_num) hpowers
    exact h
  have s1_corner2a : (145282140323841079193/100000000000000000000 : ℝ) ≤ (10865436100750847/10000000000000000 : ℝ) ^ (9/2 : ℝ) := by
    have hpowers : (145282140323841079193/100000000000000000000 : ℝ)^2 ≤ (10865436100750847/10000000000000000 : ℝ)^9 := by
      have hnat : (145282140323841079193 : ℕ)^2*10000000000000000^9 ≤ 10865436100750847^9*100000000000000000000^2 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        145282140323841079193 100000000000000000000 10865436100750847 10000000000000000 2 9 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10865436100750847/10000000000000000 : ℝ)) (X := (145282140323841079193/100000000000000000000 : ℝ)) (by norm_num) 9 2 (by norm_num) hpowers
    exact h
  have s1_corner2b : (95282140323841079193/50000000000000000000 : ℝ) ≤ (11540681204497891/10000000000000000 : ℝ) ^ (9/2 : ℝ) := by
    have hpowers : (95282140323841079193/50000000000000000000 : ℝ)^2 ≤ (11540681204497891/10000000000000000 : ℝ)^9 := by
      have hnat : (95282140323841079193 : ℕ)^2*10000000000000000^9 ≤ 11540681204497891^9*50000000000000000000^2 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        95282140323841079193 50000000000000000000 11540681204497891 10000000000000000 2 9 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (11540681204497891/10000000000000000 : ℝ)) (X := (95282140323841079193/50000000000000000000 : ℝ)) (by norm_num) 9 2 (by norm_num) hpowers
    exact h
  have major_s1_2 : P 2 ≤ ((1 : ℝ)*(X 0 2+X 1 2))+(865436100750847/8385700000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 1 0))+(168811275936761/2096425000000000 : ℝ)*((-1 : ℝ)*(X 0 1+X 1 1)) := by
    have hh := chart_majorant (a := (9/2 : ℝ)) (rho := (83857/100000 : ℝ)) (alpha := (865436100750847/8385700000000000 : ℝ)) (beta := (168811275936761/2096425000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s1_pow2,s1_corner2a]) (by linarith only [s1_pow2,s1_corner2b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, false, true]] hX 2 (by
        change ((1 : ℝ)*pair X 2 0) ≤ (83857/100000 : ℝ)*((1 : ℝ)*pair X 2 2)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s0_2])
    change lpNorm p (pair X 2) ≤ ((1 : ℝ)*pair X 2 2)+(865436100750847/8385700000000000 : ℝ)*((1 : ℝ)*pair X 2 0)+(168811275936761/2096425000000000 : ℝ)*((-1 : ℝ)*pair X 2 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have sp_s1_0 : ((-207401419/1250000000 : ℝ)*X 0 0+(2624572351/5000000000 : ℝ)*X 0 1+(341850791/625000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c312053_s1_s1_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_1 : ((453019733/1000000000 : ℝ)*X 1 0+(-477296007/5000000000 : ℝ)*X 1 1+(528391/800000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c312053_s1_s1_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_2 : ((4554691293/10000000000 : ℝ)*X 2 0+(103386449/156250000 : ℝ)*X 2 1+(-895731801/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c312053_s1_s1_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_7 : ((-14623513/78125000 : ℝ)*X 0 0+(3546727593/10000000000 : ℝ)*X 0 1+(1373365241/2000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c312053_s1_s1_7 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_8 : ((3066034327/10000000000 : ℝ)*X 1 0+(-160812713/5000000000 : ℝ)*X 1 1+(8135164801/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c312053_s1_s1_8 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_9 : ((1546699637/5000000000 : ℝ)*X 2 0+(4072161489/5000000000 : ℝ)*X 2 1+(-48918221/2000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c312053_s1_s1_9 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_13 : ((144294017/250000000 : ℝ)*X 0 0+(5726536211/10000000000 : ℝ)*X 0 1+(38901703/1000000000 : ℝ)*X 0 2+(144294017/250000000 : ℝ)*X 1 0+(5726536211/10000000000 : ℝ)*X 1 1+(38901703/1000000000 : ℝ)*X 1 2+(144294017/250000000 : ℝ)*X 2 0+(5726536211/10000000000 : ℝ)*X 2 1+(38901703/1000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c312053_s1_s1_13 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_14 : ((-608326459/5000000000 : ℝ)*X 0 0+(3512121819/10000000000 : ℝ)*X 0 1+(915209143/1250000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c312053_s1_s1_14 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_15 : ((457019237/2500000000 : ℝ)*X 1 0+(-237038807/2500000000 : ℝ)*X 1 1+(8707732533/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c312053_s1_s1_15 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_16 : ((1592479057/2500000000 : ℝ)*X 2 0+(5078797661/10000000000 : ℝ)*X 2 1+(-112447739/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c312053_s1_s1_16 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_20 : ((4585496483/5000000000 : ℝ)*X 0 0+(281665759/2000000000 : ℝ)*X 0 1+(537789651/10000000000 : ℝ)*X 0 2+(4585496483/5000000000 : ℝ)*X 1 0+(281665759/2000000000 : ℝ)*X 1 1+(537789651/10000000000 : ℝ)*X 1 2+(4585496483/5000000000 : ℝ)*X 2 0+(281665759/2000000000 : ℝ)*X 2 1+(537789651/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c312053_s1_s1_20 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_21 : ((-599686461/5000000000 : ℝ)*X 0 0+(6917528563/10000000000 : ℝ)*X 0 1+(2004102841/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c312053_s1_s1_21 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_22 : ((3161581949/5000000000 : ℝ)*X 1 0+(-391687677/10000000000 : ℝ)*X 1 1+(5157270553/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c312053_s1_s1_22 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_23 : ((1857762979/10000000000 : ℝ)*X 2 0+(8707864621/10000000000 : ℝ)*X 2 1+(-28498093/312500000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c312053_s1_s1_23 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_27 : ((4623613609/5000000000 : ℝ)*X 0 0+(255815923/2500000000 : ℝ)*X 0 1+(832126063/10000000000 : ℝ)*X 0 2+(4623613609/5000000000 : ℝ)*X 1 0+(255815923/2500000000 : ℝ)*X 1 1+(832126063/10000000000 : ℝ)*X 1 2+(4623613609/5000000000 : ℝ)*X 2 0+(255815923/2500000000 : ℝ)*X 2 1+(832126063/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c312053_s1_s1_27 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have ratio_s1_0 : (0 : ℝ) ≤ ((16139/25000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(16139/25000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (3786091932620681891569303316433/315510000246200000000000000000000000 : ℝ) := by norm_num
    linear_combination (231994175861/500000000000 : ℝ)*(base7) + (40093/125000000000 : ℝ)*(base49) + (3313208519/100000000000 : ℝ)*(base59) + (505543466477/200000000000 : ℝ)*(major_s1_0) + (505543466477/200000000000 : ℝ)*(major_s1_1) + (505543466477/200000000000 : ℝ)*(major_s1_2) + (11353319/500000000000 : ℝ)*(sp_s1_0) + (149223/125000000000 : ℝ)*(sp_s1_1) + (326522092233/100000000000 : ℝ)*(sp_s1_7) + (3265301804303/1000000000000 : ℝ)*(sp_s1_8) + (3265304179153/1000000000000 : ℝ)*(sp_s1_9) + (494595119897/250000000000 : ℝ)*(sp_s1_13) + (12110037/200000000000 : ℝ)*(sp_s1_14) + (590533/500000000000 : ℝ)*(sp_s1_15) + (757196063933/500000000000 : ℝ)*(f.failure) + (3265304179153/1000000000000 : ℝ)*(f.sum) + (2400480058901421733/14228184904000000000000000000000 : ℝ)*base62 + (201910978683687/838570000000000000000000000 : ℝ)*base64 + (734425285332299/1696720000000000000000000000 : ℝ)*base67 + (332909367195793/1677140000000000000000000000 : ℝ)*base69 + (84277653162538155761/141324202100000000000000000000000 : ℝ)*base70 + (43947582596277/88700000000000000000000000 : ℝ)*base73 + (167121707678721/848360000000000000000000000 : ℝ)*base75 + (632224024409507/1685300000000000000000000000 : ℝ)*base77 + (9186639518930917/7524953200000000000000000000000 : ℝ)*base79 + (1171/50000000000000000 : ℝ)*base86 + (1171/50000000000000000 : ℝ)*base88 + (1171/50000000000000000 : ℝ)*base90 + hcertificate_margin
  have ratio_s1_1 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(13803/20000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(13803/20000 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (145665206818825617038646951757557/14986725011694500000000000000000000000 : ℝ) := by norm_num
    linear_combination (690323444909/1000000000000 : ℝ)*(base7) + (3459039/1000000000000 : ℝ)*(base27) + (937483550039/500000000000 : ℝ)*(major_s1_0) + (937483550039/500000000000 : ℝ)*(major_s1_1) + (937483550039/500000000000 : ℝ)*(major_s1_2) + (18488457/1000000000000 : ℝ)*(sp_s1_0) + (20560563/1000000000000 : ℝ)*(sp_s1_2) + (1821977/25000000000 : ℝ)*(sp_s1_8) + (1108176496791/500000000000 : ℝ)*(sp_s1_14) + (69259361703/31250000000 : ℝ)*(sp_s1_15) + (554087973253/250000000000 : ℝ)*(sp_s1_16) + (1813579721011/1000000000000 : ℝ)*(sp_s1_20) + (971537/1000000000000 : ℝ)*(sp_s1_21) + (60257957/1000000000000 : ℝ)*(sp_s1_27) + (1123319993097/1000000000000 : ℝ)*(f.failure) + (277046556697/125000000000 : ℝ)*(f.sum) + (65928392349254797599/177852311300000000000000000000000 : ℝ)*base62 + (434351046389609/1048212500000000000000000000 : ℝ)*base64 + (437080720913291/848360000000000000000000000 : ℝ)*base66 + (3214658357838667/4192850000000000000000000000 : ℝ)*base68 + (401451057069350321/44163813156250000000000000000000 : ℝ)*base71 + (136738343017971/221750000000000000000000000 : ℝ)*base72 + (635555443866659/2120900000000000000000000000 : ℝ)*base74 + (2743247503867/131664062500000000000000000 : ℝ)*base77 + (251433710576942981/18812383000000000000000000000000 : ℝ)*base78 + (1/1000000000000 : ℝ)*base84 + (439/100000000000000000 : ℝ)*base86 + (439/100000000000000000 : ℝ)*base88 + (439/100000000000000000 : ℝ)*base90 + (1/1000000000000 : ℝ)*base93 + hcertificate_margin
  have ratio_s1_2 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(8473/12500 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(8473/12500 : ℝ)*X 1 2) := by
    have hcertificate_margin : (0 : ℝ) ≤ (21617422686325794729944792370981/1577550001231000000000000000000000000 : ℝ) := by norm_num
    linear_combination (336429884217/500000000000 : ℝ)*(base7) + (3852153/250000000000 : ℝ)*(base27) + (25663038593/500000000000 : ℝ)*(base40) + (865013/100000000000 : ℝ)*(base43) + (1873462304743/1000000000000 : ℝ)*(major_s1_0) + (1873453654613/1000000000000 : ℝ)*(major_s1_1) + (1873462304743/1000000000000 : ℝ)*(major_s1_2) + (15372889/1000000000000 : ℝ)*(sp_s1_0) + (5829369/500000000000 : ℝ)*(sp_s1_1) + (51636189/500000000000 : ℝ)*(sp_s1_9) + (1112308597887/500000000000 : ℝ)*(sp_s1_21) + (278078695007/125000000000 : ℝ)*(sp_s1_22) + (444905859257/200000000000 : ℝ)*(sp_s1_23) + (8976314041/5000000000 : ℝ)*(sp_s1_27) + (1122418448379/1000000000000 : ℝ)*(f.failure) + (2224641218793/1000000000000 : ℝ)*(f.sum) + (240818443755813783987/355704622600000000000000000000000 : ℝ)*base63 + (386482728310877/2096425000000000000000000000 : ℝ)*base65 + (213026794219209/1696720000000000000000000000 : ℝ)*base66 + (927961683909361/8385700000000000000000000000 : ℝ)*base69 + (11801922057184009539/37190579500000000000000000000000 : ℝ)*base71 + (344375749646927/443500000000000000000000000 : ℝ)*base72 + (2059059056108597/4241800000000000000000000000 : ℝ)*base75 + (198785429022537/443500000000000000000000000 : ℝ)*base77 + (9455783323696656547/37624766000000000000000000000000 : ℝ)*base78 + (1/1000000000000 : ℝ)*base83 + (15973/100000000000000000 : ℝ)*base86 + (15973/100000000000000000 : ℝ)*base88 + (15973/100000000000000000 : ℝ)*base90 + (1/1000000000000 : ℝ)*base92 + hcertificate_margin
  exact ⟨ratio_s1_0,ratio_s1_1,ratio_s1_2⟩

end HlawkaSchatten.DiagonalCutoff4

theorem solution (p : ℝ) (hpa : (9/2 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (166913/100000 : ℝ) (178281/100000 : ℝ) (78337/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, false, true]])
    (hprev0 : (0 : ℝ) ≤ ((16853/20000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(16853/20000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(21209/25000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(21209/25000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(83857/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(83857/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((16139/25000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(16139/25000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(13803/20000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(13803/20000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(8473/12500 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(8473/12500 : ℝ)*X 1 2) := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c312053_s1 p hpa hpb X hX hprev0

#print axioms solution
