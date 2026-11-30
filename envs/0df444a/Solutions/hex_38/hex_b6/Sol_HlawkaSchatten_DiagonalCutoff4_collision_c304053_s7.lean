-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c304053_s7
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T16:45:13.986299+00:00
-- url     : https://prove2.me/submissions/c98425dd-eb67-490b-b5d0-0b5b80b1d3b3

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
theorem collision_support_c304053_s7_s7_0 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-1393760603/5000000000 : ℝ)*x 0 + (5036411853/10000000000 : ℝ)*x 1 + (5046055203/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1393760603/5000000000 : ℝ)^67 ≤ (18671060298327/100000000000000 : ℝ)^51 := by
    have hnat : (1393760603 : ℕ)^67*100000000000000^51 ≤ 18671060298327^51*5000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1393760603 5000000000 18671060298327 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5036411853/10000000000 : ℝ)^67 ≤ (10153343641513/25000000000000 : ℝ)^51 := by
    have hnat : (5036411853 : ℕ)^67*25000000000000^51 ≤ 10153343641513^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5036411853 10000000000 10153343641513 25000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5046055203/10000000000 : ℝ)^67 ≤ (8143113024249/20000000000000 : ℝ)^51 := by
    have hnat : (5046055203 : ℕ)^67*20000000000000^51 ≤ 8143113024249^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5046055203 10000000000 8143113024249 20000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1393760603/5000000000 : ℝ), (5036411853/10000000000 : ℝ), (5046055203/10000000000 : ℝ)] ![(18671060298327/100000000000000 : ℝ), (10153343641513/25000000000000 : ℝ), (8143113024249/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1393760603/5000000000 : ℝ)|^67 ≤ (18671060298327/100000000000000 : ℝ)^51
        have hw : |(-1393760603/5000000000 : ℝ)|=(1393760603/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5036411853/10000000000 : ℝ)|^67 ≤ (10153343641513/25000000000000 : ℝ)^51
        have hw : |(5036411853/10000000000 : ℝ)|=(5036411853/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5046055203/10000000000 : ℝ)|^67 ≤ (8143113024249/20000000000000 : ℝ)^51
        have hw : |(5046055203/10000000000 : ℝ)|=(5046055203/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304053_s7_s7_1 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (564514431/1250000000 : ℝ)*x 0 + (-1157650833/5000000000 : ℝ)*x 1 + (5915897907/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (564514431/1250000000 : ℝ)^67 ≤ (35192978730917/100000000000000 : ℝ)^51 := by
    have hnat : (564514431 : ℕ)^67*100000000000000^51 ≤ 35192978730917^51*1250000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      564514431 1250000000 35192978730917 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1157650833/5000000000 : ℝ)^67 ≤ (7315412019177/50000000000000 : ℝ)^51 := by
    have hnat : (1157650833 : ℕ)^67*50000000000000^51 ≤ 7315412019177^51*5000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1157650833 5000000000 7315412019177 50000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5915897907/10000000000 : ℝ)^67 ≤ (50176197224421/100000000000000 : ℝ)^51 := by
    have hnat : (5915897907 : ℕ)^67*100000000000000^51 ≤ 50176197224421^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5915897907 10000000000 50176197224421 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(564514431/1250000000 : ℝ), (-1157650833/5000000000 : ℝ), (5915897907/10000000000 : ℝ)] ![(35192978730917/100000000000000 : ℝ), (7315412019177/50000000000000 : ℝ), (50176197224421/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(564514431/1250000000 : ℝ)|^67 ≤ (35192978730917/100000000000000 : ℝ)^51
        have hw : |(564514431/1250000000 : ℝ)|=(564514431/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1157650833/5000000000 : ℝ)|^67 ≤ (7315412019177/50000000000000 : ℝ)^51
        have hw : |(-1157650833/5000000000 : ℝ)|=(1157650833/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5915897907/10000000000 : ℝ)|^67 ≤ (50176197224421/100000000000000 : ℝ)^51
        have hw : |(5915897907/10000000000 : ℝ)|=(5915897907/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304053_s7_s7_2 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (452952123/1000000000 : ℝ)*x 0 + (5909831159/10000000000 : ℝ)*x 1 + (-230689877/1000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (452952123/1000000000 : ℝ)^67 ≤ (69004462547/195312500000 : ℝ)^51 := by
    have hnat : (452952123 : ℕ)^67*195312500000^51 ≤ 69004462547^51*1000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      452952123 1000000000 69004462547 195312500000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5909831159/10000000000 : ℝ)^67 ≤ (12527152377063/25000000000000 : ℝ)^51 := by
    have hnat : (5909831159 : ℕ)^67*25000000000000^51 ≤ 12527152377063^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5909831159 10000000000 12527152377063 25000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (230689877/1000000000 : ℝ)^67 ≤ (14561105656613/100000000000000 : ℝ)^51 := by
    have hnat : (230689877 : ℕ)^67*100000000000000^51 ≤ 14561105656613^51*1000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      230689877 1000000000 14561105656613 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(452952123/1000000000 : ℝ), (5909831159/10000000000 : ℝ), (-230689877/1000000000 : ℝ)] ![(69004462547/195312500000 : ℝ), (12527152377063/25000000000000 : ℝ), (14561105656613/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(452952123/1000000000 : ℝ)|^67 ≤ (69004462547/195312500000 : ℝ)^51
        have hw : |(452952123/1000000000 : ℝ)|=(452952123/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5909831159/10000000000 : ℝ)|^67 ≤ (12527152377063/25000000000000 : ℝ)^51
        have hw : |(5909831159/10000000000 : ℝ)|=(5909831159/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-230689877/1000000000 : ℝ)|^67 ≤ (14561105656613/100000000000000 : ℝ)^51
        have hw : |(-230689877/1000000000 : ℝ)|=(230689877/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304053_s7_s7_6 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (6212706577/10000000000 : ℝ)*x 0 + (103155121/312500000 : ℝ)*x 1 + (1643034057/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (6212706577/10000000000 : ℝ)^67 ≤ (53509115673001/100000000000000 : ℝ)^51 := by
    have hnat : (6212706577 : ℕ)^67*100000000000000^51 ≤ 53509115673001^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6212706577 10000000000 53509115673001 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (103155121/312500000 : ℝ)^67 ≤ (23314500270821/100000000000000 : ℝ)^51 := by
    have hnat : (103155121 : ℕ)^67*100000000000000^51 ≤ 23314500270821^51*312500000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      103155121 312500000 23314500270821 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1643034057/5000000000 : ℝ)^67 ≤ (11588192017779/50000000000000 : ℝ)^51 := by
    have hnat : (1643034057 : ℕ)^67*50000000000000^51 ≤ 11588192017779^51*5000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1643034057 5000000000 11588192017779 50000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(6212706577/10000000000 : ℝ), (103155121/312500000 : ℝ), (1643034057/5000000000 : ℝ)] ![(53509115673001/100000000000000 : ℝ), (23314500270821/100000000000000 : ℝ), (11588192017779/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(6212706577/10000000000 : ℝ)|^67 ≤ (53509115673001/100000000000000 : ℝ)^51
        have hw : |(6212706577/10000000000 : ℝ)|=(6212706577/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(103155121/312500000 : ℝ)|^67 ≤ (23314500270821/100000000000000 : ℝ)^51
        have hw : |(103155121/312500000 : ℝ)|=(103155121/312500000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1643034057/5000000000 : ℝ)|^67 ≤ (11588192017779/50000000000000 : ℝ)^51
        have hw : |(1643034057/5000000000 : ℝ)|=(1643034057/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304053_s7_s7_7 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-2743316857/10000000000 : ℝ)*x 0 + (110906741/250000000 : ℝ)*x 1 + (5659518519/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2743316857/10000000000 : ℝ)^67 ≤ (18283057542933/100000000000000 : ℝ)^51 := by
    have hnat : (2743316857 : ℕ)^67*100000000000000^51 ≤ 18283057542933^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2743316857 10000000000 18283057542933 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (110906741/250000000 : ℝ)^67 ≤ (8594457579909/25000000000000 : ℝ)^51 := by
    have hnat : (110906741 : ℕ)^67*25000000000000^51 ≤ 8594457579909^51*250000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      110906741 250000000 8594457579909 25000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5659518519/10000000000 : ℝ)^67 ≤ (23669556062787/50000000000000 : ℝ)^51 := by
    have hnat : (5659518519 : ℕ)^67*50000000000000^51 ≤ 23669556062787^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5659518519 10000000000 23669556062787 50000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-2743316857/10000000000 : ℝ), (110906741/250000000 : ℝ), (5659518519/10000000000 : ℝ)] ![(18283057542933/100000000000000 : ℝ), (8594457579909/25000000000000 : ℝ), (23669556062787/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-2743316857/10000000000 : ℝ)|^67 ≤ (18283057542933/100000000000000 : ℝ)^51
        have hw : |(-2743316857/10000000000 : ℝ)|=(2743316857/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(110906741/250000000 : ℝ)|^67 ≤ (8594457579909/25000000000000 : ℝ)^51
        have hw : |(110906741/250000000 : ℝ)|=(110906741/250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5659518519/10000000000 : ℝ)|^67 ≤ (23669556062787/50000000000000 : ℝ)^51
        have hw : |(5659518519/10000000000 : ℝ)|=(5659518519/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304053_s7_s7_8 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (4365045063/10000000000 : ℝ)*x 0 + (-202272487/1000000000 : ℝ)*x 1 + (250572771/400000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4365045063/10000000000 : ℝ)^67 ≤ (33654567975399/100000000000000 : ℝ)^51 := by
    have hnat : (4365045063 : ℕ)^67*100000000000000^51 ≤ 33654567975399^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4365045063 10000000000 33654567975399 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (202272487/1000000000 : ℝ)^67 ≤ (12251563099023/100000000000000 : ℝ)^51 := by
    have hnat : (202272487 : ℕ)^67*100000000000000^51 ≤ 12251563099023^51*1000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      202272487 1000000000 12251563099023 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (250572771/400000000 : ℝ)^67 ≤ (5409386890789/10000000000000 : ℝ)^51 := by
    have hnat : (250572771 : ℕ)^67*10000000000000^51 ≤ 5409386890789^51*400000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      250572771 400000000 5409386890789 10000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4365045063/10000000000 : ℝ), (-202272487/1000000000 : ℝ), (250572771/400000000 : ℝ)] ![(33654567975399/100000000000000 : ℝ), (12251563099023/100000000000000 : ℝ), (5409386890789/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4365045063/10000000000 : ℝ)|^67 ≤ (33654567975399/100000000000000 : ℝ)^51
        have hw : |(4365045063/10000000000 : ℝ)|=(4365045063/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-202272487/1000000000 : ℝ)|^67 ≤ (12251563099023/100000000000000 : ℝ)^51
        have hw : |(-202272487/1000000000 : ℝ)|=(202272487/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(250572771/400000000 : ℝ)|^67 ≤ (5409386890789/10000000000000 : ℝ)^51
        have hw : |(250572771/400000000 : ℝ)|=(250572771/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304053_s7_s7_9 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (175139359/400000000 : ℝ)*x 0 + (1292808323/2000000000 : ℝ)*x 1 + (-106979489/625000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (175139359/400000000 : ℝ)^67 ≤ (8447688580239/25000000000000 : ℝ)^51 := by
    have hnat : (175139359 : ℕ)^67*25000000000000^51 ≤ 8447688580239^51*400000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      175139359 400000000 8447688580239 25000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1292808323/2000000000 : ℝ)^67 ≤ (56370834405847/100000000000000 : ℝ)^51 := by
    have hnat : (1292808323 : ℕ)^67*100000000000000^51 ≤ 56370834405847^51*2000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1292808323 2000000000 56370834405847 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (106979489/625000000 : ℝ)^67 ≤ (4919205631749/50000000000000 : ℝ)^51 := by
    have hnat : (106979489 : ℕ)^67*50000000000000^51 ≤ 4919205631749^51*625000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      106979489 625000000 4919205631749 50000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(175139359/400000000 : ℝ), (1292808323/2000000000 : ℝ), (-106979489/625000000 : ℝ)] ![(8447688580239/25000000000000 : ℝ), (56370834405847/100000000000000 : ℝ), (4919205631749/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(175139359/400000000 : ℝ)|^67 ≤ (8447688580239/25000000000000 : ℝ)^51
        have hw : |(175139359/400000000 : ℝ)|=(175139359/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1292808323/2000000000 : ℝ)|^67 ≤ (56370834405847/100000000000000 : ℝ)^51
        have hw : |(1292808323/2000000000 : ℝ)|=(1292808323/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-106979489/625000000 : ℝ)|^67 ≤ (4919205631749/50000000000000 : ℝ)^51
        have hw : |(-106979489/625000000 : ℝ)|=(106979489/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304053_s7_s7_13 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (38179759/62500000 : ℝ)*x 0 + (1014045241/2500000000 : ℝ)*x 1 + (2607409241/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (38179759/62500000 : ℝ)^67 ≤ (26168041601973/50000000000000 : ℝ)^51 := by
    have hnat : (38179759 : ℕ)^67*50000000000000^51 ≤ 26168041601973^51*62500000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      38179759 62500000 26168041601973 50000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1014045241/2500000000 : ℝ)^67 ≤ (30561434644167/100000000000000 : ℝ)^51 := by
    have hnat : (1014045241 : ℕ)^67*100000000000000^51 ≤ 30561434644167^51*2500000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1014045241 2500000000 30561434644167 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2607409241/10000000000 : ℝ)^67 ≤ (3420496428343/20000000000000 : ℝ)^51 := by
    have hnat : (2607409241 : ℕ)^67*20000000000000^51 ≤ 3420496428343^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2607409241 10000000000 3420496428343 20000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(38179759/62500000 : ℝ), (1014045241/2500000000 : ℝ), (2607409241/10000000000 : ℝ)] ![(26168041601973/50000000000000 : ℝ), (30561434644167/100000000000000 : ℝ), (3420496428343/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(38179759/62500000 : ℝ)|^67 ≤ (26168041601973/50000000000000 : ℝ)^51
        have hw : |(38179759/62500000 : ℝ)|=(38179759/62500000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1014045241/2500000000 : ℝ)|^67 ≤ (30561434644167/100000000000000 : ℝ)^51
        have hw : |(1014045241/2500000000 : ℝ)|=(1014045241/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2607409241/10000000000 : ℝ)|^67 ≤ (3420496428343/20000000000000 : ℝ)^51
        have hw : |(2607409241/10000000000 : ℝ)|=(2607409241/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304053_s7_s7_14 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-68524983/312500000 : ℝ)*x 0 + (309074929/625000000 : ℝ)*x 1 + (5603798181/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (68524983/312500000 : ℝ)^67 ≤ (2724479045167/20000000000000 : ℝ)^51 := by
    have hnat : (68524983 : ℕ)^67*20000000000000^51 ≤ 2724479045167^51*312500000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      68524983 312500000 2724479045167 20000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (309074929/625000000 : ℝ)^67 ≤ (7929967490903/20000000000000 : ℝ)^51 := by
    have hnat : (309074929 : ℕ)^67*20000000000000^51 ≤ 7929967490903^51*625000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      309074929 625000000 7929967490903 20000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5603798181/10000000000 : ℝ)^67 ≤ (730121364113/1562500000000 : ℝ)^51 := by
    have hnat : (5603798181 : ℕ)^67*1562500000000^51 ≤ 730121364113^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5603798181 10000000000 730121364113 1562500000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-68524983/312500000 : ℝ), (309074929/625000000 : ℝ), (5603798181/10000000000 : ℝ)] ![(2724479045167/20000000000000 : ℝ), (7929967490903/20000000000000 : ℝ), (730121364113/1562500000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-68524983/312500000 : ℝ)|^67 ≤ (2724479045167/20000000000000 : ℝ)^51
        have hw : |(-68524983/312500000 : ℝ)|=(68524983/312500000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(309074929/625000000 : ℝ)|^67 ≤ (7929967490903/20000000000000 : ℝ)^51
        have hw : |(309074929/625000000 : ℝ)|=(309074929/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5603798181/10000000000 : ℝ)|^67 ≤ (730121364113/1562500000000 : ℝ)^51
        have hw : |(5603798181/10000000000 : ℝ)|=(5603798181/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304053_s7_s7_15 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (4204093317/10000000000 : ℝ)*x 0 + (-135864669/625000000 : ℝ)*x 1 + (6299942321/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4204093317/10000000000 : ℝ)^67 ≤ (16016911443873/50000000000000 : ℝ)^51 := by
    have hnat : (4204093317 : ℕ)^67*50000000000000^51 ≤ 16016911443873^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4204093317 10000000000 16016911443873 50000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (135864669/625000000 : ℝ)^67 ≤ (13467828645551/100000000000000 : ℝ)^51 := by
    have hnat : (135864669 : ℕ)^67*100000000000000^51 ≤ 13467828645551^51*625000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      135864669 625000000 13467828645551 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (6299942321/10000000000 : ℝ)^67 ≤ (54498348453711/100000000000000 : ℝ)^51 := by
    have hnat : (6299942321 : ℕ)^67*100000000000000^51 ≤ 54498348453711^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6299942321 10000000000 54498348453711 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4204093317/10000000000 : ℝ), (-135864669/625000000 : ℝ), (6299942321/10000000000 : ℝ)] ![(16016911443873/50000000000000 : ℝ), (13467828645551/100000000000000 : ℝ), (54498348453711/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4204093317/10000000000 : ℝ)|^67 ≤ (16016911443873/50000000000000 : ℝ)^51
        have hw : |(4204093317/10000000000 : ℝ)|=(4204093317/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-135864669/625000000 : ℝ)|^67 ≤ (13467828645551/100000000000000 : ℝ)^51
        have hw : |(-135864669/625000000 : ℝ)|=(135864669/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(6299942321/10000000000 : ℝ)|^67 ≤ (54498348453711/100000000000000 : ℝ)^51
        have hw : |(6299942321/10000000000 : ℝ)|=(6299942321/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304053_s7_s7_16 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (5142385057/10000000000 : ℝ)*x 0 + (5719467777/10000000000 : ℝ)*x 1 + (-1767394429/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5142385057/10000000000 : ℝ)^67 ≤ (1669588923341/4000000000000 : ℝ)^51 := by
    have hnat : (5142385057 : ℕ)^67*4000000000000^51 ≤ 1669588923341^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5142385057 10000000000 1669588923341 4000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5719467777/10000000000 : ℝ)^67 ≤ (23999483435721/50000000000000 : ℝ)^51 := by
    have hnat : (5719467777 : ℕ)^67*50000000000000^51 ≤ 23999483435721^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5719467777 10000000000 23999483435721 50000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1767394429/10000000000 : ℝ)^67 ≤ (10261310029031/100000000000000 : ℝ)^51 := by
    have hnat : (1767394429 : ℕ)^67*100000000000000^51 ≤ 10261310029031^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1767394429 10000000000 10261310029031 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5142385057/10000000000 : ℝ), (5719467777/10000000000 : ℝ), (-1767394429/10000000000 : ℝ)] ![(1669588923341/4000000000000 : ℝ), (23999483435721/50000000000000 : ℝ), (10261310029031/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5142385057/10000000000 : ℝ)|^67 ≤ (1669588923341/4000000000000 : ℝ)^51
        have hw : |(5142385057/10000000000 : ℝ)|=(5142385057/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5719467777/10000000000 : ℝ)|^67 ≤ (23999483435721/50000000000000 : ℝ)^51
        have hw : |(5719467777/10000000000 : ℝ)|=(5719467777/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1767394429/10000000000 : ℝ)|^67 ≤ (10261310029031/100000000000000 : ℝ)^51
        have hw : |(-1767394429/10000000000 : ℝ)|=(1767394429/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304053_s7_s7_20 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (1717489757/2500000000 : ℝ)*x 0 + (641528317/2000000000 : ℝ)*x 1 + (633745719/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1717489757/2500000000 : ℝ)^67 ≤ (6106642652877/10000000000000 : ℝ)^51 := by
    have hnat : (1717489757 : ℕ)^67*10000000000000^51 ≤ 6106642652877^51*2500000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1717489757 2500000000 6106642652877 10000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (641528317/2000000000 : ℝ)^67 ≤ (22452450328129/100000000000000 : ℝ)^51 := by
    have hnat : (641528317 : ℕ)^67*100000000000000^51 ≤ 22452450328129^51*2000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      641528317 2000000000 22452450328129 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (633745719/2500000000 : ℝ)^67 ≤ (2060140391749/12500000000000 : ℝ)^51 := by
    have hnat : (633745719 : ℕ)^67*12500000000000^51 ≤ 2060140391749^51*2500000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      633745719 2500000000 2060140391749 12500000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1717489757/2500000000 : ℝ), (641528317/2000000000 : ℝ), (633745719/2500000000 : ℝ)] ![(6106642652877/10000000000000 : ℝ), (22452450328129/100000000000000 : ℝ), (2060140391749/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1717489757/2500000000 : ℝ)|^67 ≤ (6106642652877/10000000000000 : ℝ)^51
        have hw : |(1717489757/2500000000 : ℝ)|=(1717489757/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(641528317/2000000000 : ℝ)|^67 ≤ (22452450328129/100000000000000 : ℝ)^51
        have hw : |(641528317/2000000000 : ℝ)|=(641528317/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(633745719/2500000000 : ℝ)|^67 ≤ (2060140391749/12500000000000 : ℝ)^51
        have hw : |(633745719/2500000000 : ℝ)|=(633745719/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304053_s7_s7_21 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-427102071/2000000000 : ℝ)*x 0 + (212182747/400000000 : ℝ)*x 1 + (5294162593/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (427102071/2000000000 : ℝ)^67 ≤ (2631353911549/20000000000000 : ℝ)^51 := by
    have hnat : (427102071 : ℕ)^67*20000000000000^51 ≤ 2631353911549^51*2000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      427102071 2000000000 2631353911549 20000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (212182747/400000000 : ℝ)^67 ≤ (43477622413979/100000000000000 : ℝ)^51 := by
    have hnat : (212182747 : ℕ)^67*100000000000000^51 ≤ 43477622413979^51*400000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      212182747 400000000 43477622413979 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5294162593/10000000000 : ℝ)^67 ≤ (8673121602713/20000000000000 : ℝ)^51 := by
    have hnat : (5294162593 : ℕ)^67*20000000000000^51 ≤ 8673121602713^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5294162593 10000000000 8673121602713 20000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-427102071/2000000000 : ℝ), (212182747/400000000 : ℝ), (5294162593/10000000000 : ℝ)] ![(2631353911549/20000000000000 : ℝ), (43477622413979/100000000000000 : ℝ), (8673121602713/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-427102071/2000000000 : ℝ)|^67 ≤ (2631353911549/20000000000000 : ℝ)^51
        have hw : |(-427102071/2000000000 : ℝ)|=(427102071/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(212182747/400000000 : ℝ)|^67 ≤ (43477622413979/100000000000000 : ℝ)^51
        have hw : |(212182747/400000000 : ℝ)|=(212182747/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5294162593/10000000000 : ℝ)|^67 ≤ (8673121602713/20000000000000 : ℝ)^51
        have hw : |(5294162593/10000000000 : ℝ)|=(5294162593/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304053_s7_s7_22 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (5186240269/10000000000 : ℝ)*x 0 + (-455029203/2500000000 : ℝ)*x 1 + (5640178233/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5186240269/10000000000 : ℝ)^67 ≤ (42207986549173/100000000000000 : ℝ)^51 := by
    have hnat : (5186240269 : ℕ)^67*100000000000000^51 ≤ 42207986549173^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5186240269 10000000000 42207986549173 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (455029203/2500000000 : ℝ)^67 ≤ (10665311373117/100000000000000 : ℝ)^51 := by
    have hnat : (455029203 : ℕ)^67*100000000000000^51 ≤ 10665311373117^51*2500000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      455029203 2500000000 10665311373117 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5640178233/10000000000 : ℝ)^67 ≤ (47126702059371/100000000000000 : ℝ)^51 := by
    have hnat : (5640178233 : ℕ)^67*100000000000000^51 ≤ 47126702059371^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5640178233 10000000000 47126702059371 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5186240269/10000000000 : ℝ), (-455029203/2500000000 : ℝ), (5640178233/10000000000 : ℝ)] ![(42207986549173/100000000000000 : ℝ), (10665311373117/100000000000000 : ℝ), (47126702059371/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5186240269/10000000000 : ℝ)|^67 ≤ (42207986549173/100000000000000 : ℝ)^51
        have hw : |(5186240269/10000000000 : ℝ)|=(5186240269/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-455029203/2500000000 : ℝ)|^67 ≤ (10665311373117/100000000000000 : ℝ)^51
        have hw : |(-455029203/2500000000 : ℝ)|=(455029203/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5640178233/10000000000 : ℝ)|^67 ≤ (47126702059371/100000000000000 : ℝ)^51
        have hw : |(5640178233/10000000000 : ℝ)|=(5640178233/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304053_s7_s7_23 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (261857631/625000000 : ℝ)*x 0 + (3197685537/5000000000 : ℝ)*x 1 + (-82277601/400000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (261857631/625000000 : ℝ)^67 ≤ (15945020927951/50000000000000 : ℝ)^51 := by
    have hnat : (261857631 : ℕ)^67*50000000000000^51 ≤ 15945020927951^51*625000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      261857631 625000000 15945020927951 50000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3197685537/5000000000 : ℝ)^67 ≤ (1737044349047/3125000000000 : ℝ)^51 := by
    have hnat : (3197685537 : ℕ)^67*3125000000000^51 ≤ 1737044349047^51*5000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3197685537 5000000000 1737044349047 3125000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (82277601/400000000 : ℝ)^67 ≤ (3131134738823/25000000000000 : ℝ)^51 := by
    have hnat : (82277601 : ℕ)^67*25000000000000^51 ≤ 3131134738823^51*400000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      82277601 400000000 3131134738823 25000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(261857631/625000000 : ℝ), (3197685537/5000000000 : ℝ), (-82277601/400000000 : ℝ)] ![(15945020927951/50000000000000 : ℝ), (1737044349047/3125000000000 : ℝ), (3131134738823/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(261857631/625000000 : ℝ)|^67 ≤ (15945020927951/50000000000000 : ℝ)^51
        have hw : |(261857631/625000000 : ℝ)|=(261857631/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3197685537/5000000000 : ℝ)|^67 ≤ (1737044349047/3125000000000 : ℝ)^51
        have hw : |(3197685537/5000000000 : ℝ)|=(3197685537/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-82277601/400000000 : ℝ)|^67 ≤ (3131134738823/25000000000000 : ℝ)^51
        have hw : |(-82277601/400000000 : ℝ)|=(82277601/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304053_s7_s7_27 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (1731627947/2500000000 : ℝ)*x 0 + (2842175687/10000000000 : ℝ)*x 1 + (1419133243/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1731627947/2500000000 : ℝ)^67 ≤ (61727677272129/100000000000000 : ℝ)^51 := by
    have hnat : (1731627947 : ℕ)^67*100000000000000^51 ≤ 61727677272129^51*2500000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1731627947 2500000000 61727677272129 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2842175687/10000000000 : ℝ)^67 ≤ (19153462118419/100000000000000 : ℝ)^51 := by
    have hnat : (2842175687 : ℕ)^67*100000000000000^51 ≤ 19153462118419^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2842175687 10000000000 19153462118419 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1419133243/5000000000 : ℝ)^67 ≤ (19118860592229/100000000000000 : ℝ)^51 := by
    have hnat : (1419133243 : ℕ)^67*100000000000000^51 ≤ 19118860592229^51*5000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1419133243 5000000000 19118860592229 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1731627947/2500000000 : ℝ), (2842175687/10000000000 : ℝ), (1419133243/5000000000 : ℝ)] ![(61727677272129/100000000000000 : ℝ), (19153462118419/100000000000000 : ℝ), (19118860592229/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1731627947/2500000000 : ℝ)|^67 ≤ (61727677272129/100000000000000 : ℝ)^51
        have hw : |(1731627947/2500000000 : ℝ)|=(1731627947/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2842175687/10000000000 : ℝ)|^67 ≤ (19153462118419/100000000000000 : ℝ)^51
        have hw : |(2842175687/10000000000 : ℝ)|=(2842175687/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1419133243/5000000000 : ℝ)|^67 ≤ (19118860592229/100000000000000 : ℝ)^51
        have hw : |(1419133243/5000000000 : ℝ)|=(1419133243/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_c304053_s7 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (18959/12500 : ℝ) (187821/100000 : ℝ) (76617/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, false, true]])
    (hprev6 : (0 : ℝ) ≤ ((9557/25000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(9557/25000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(43987/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(43987/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(42537/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(42537/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((11713/50000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(11713/50000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(27131/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(27131/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(13137/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(13137/50000 : ℝ)*X 1 2) := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : RawLinearData _ _ X N P T := raw_linear_data (by linarith : (1 : ℝ) ≤ p) X hX.raw
  have bounds := raw_linear_data_bounds f (by norm_num)
  have main0 : (76617/100000 : ℝ)*P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.main 0
    change (76617/100000 : ℝ)*P 0 ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order0 : 0 ≤ ((1 : ℝ)*(X 1 2+X 2 2)) ∧ ((1 : ℝ)*(X 1 2+X 2 2)) ≤ ((1 : ℝ)*(X 1 1+X 2 1)) ∧ ((1 : ℝ)*(X 1 1+X 2 1)) ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.ordered 0
    change 0 ≤ ((1 : ℝ)*pair X 0 2) ∧ ((1 : ℝ)*pair X 0 2) ≤ ((1 : ℝ)*pair X 0 1) ∧ ((1 : ℝ)*pair X 0 1) ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main1 : (76617/100000 : ℝ)*P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.main 1
    change (76617/100000 : ℝ)*P 1 ≤ ((1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order1 : 0 ≤ ((-1 : ℝ)*(X 0 2+X 2 2)) ∧ ((-1 : ℝ)*(X 0 2+X 2 2)) ≤ ((1 : ℝ)*(X 0 0+X 2 0)) ∧ ((1 : ℝ)*(X 0 0+X 2 0)) ≤ ((1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.ordered 1
    change 0 ≤ ((-1 : ℝ)*pair X 1 2) ∧ ((-1 : ℝ)*pair X 1 2) ≤ ((1 : ℝ)*pair X 1 0) ∧ ((1 : ℝ)*pair X 1 0) ≤ ((1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main2 : (76617/100000 : ℝ)*P 2 ≤ ((1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.main 2
    change (76617/100000 : ℝ)*P 2 ≤ ((1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order2 : 0 ≤ ((-1 : ℝ)*(X 0 1+X 1 1)) ∧ ((-1 : ℝ)*(X 0 1+X 1 1)) ≤ ((1 : ℝ)*(X 0 0+X 1 0)) ∧ ((1 : ℝ)*(X 0 0+X 1 0)) ≤ ((1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.ordered 2
    change 0 ≤ ((-1 : ℝ)*pair X 2 1) ∧ ((-1 : ℝ)*pair X 2 1) ≤ ((1 : ℝ)*pair X 2 0) ∧ ((1 : ℝ)*pair X 2 0) ≤ ((1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have base39 : ((-1 : ℝ)*X 1 2+(-1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order0.1]
  have base40 : ((-1 : ℝ)*X 1 1+(1 : ℝ)*X 1 2+(-1 : ℝ)*X 2 1+(1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order0.2.1]
  have base49 : ((1 : ℝ)*X 0 2+(1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order1.1]
  have base59 : ((1 : ℝ)*X 0 1+(1 : ℝ)*X 1 1) ≤ (0 : ℝ) := by
    linarith only [order2.1]
  have base60 : ((-1 : ℝ)*X 0 0+(-1 : ℝ)*X 0 1+(-1 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1) ≤ (0 : ℝ) := by
    linarith only [order2.2.1]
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
  rcases hprev6 with ⟨ratio_s6_0,ratio_s6_1,ratio_s6_2⟩
  have s7_pow0 : (9557/25000 : ℝ) ^ (33/8 : ℝ) ≤ (473438983307054487/25000000000000000000 : ℝ) := by
    have hpowers : (9557/25000 : ℝ)^33 ≤ (473438983307054487/25000000000000000000 : ℝ)^8 := by
      have hnat : (9557 : ℕ)^33*25000000000000000000^8 ≤ 473438983307054487^8*25000^33 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        9557 25000 473438983307054487 25000000000000000000 33 8 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (9557/25000 : ℝ)) (X := (473438983307054487/25000000000000000000 : ℝ)) (by norm_num) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have s7_corner0a : (25473438983307054487/25000000000000000000 : ℝ) ≤ (2511395879977517/2500000000000000 : ℝ) ^ (33/8 : ℝ) := by
    have hpowers : (25473438983307054487/25000000000000000000 : ℝ)^8 ≤ (2511395879977517/2500000000000000 : ℝ)^33 := by
      have hnat : (25473438983307054487 : ℕ)^8*2500000000000000^33 ≤ 2511395879977517^33*25000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        25473438983307054487 25000000000000000000 2511395879977517 2500000000000000 8 33 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2511395879977517/2500000000000000 : ℝ)) (X := (25473438983307054487/25000000000000000000 : ℝ)) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have s7_corner0b : (12973438983307054487/12500000000000000000 : ℝ) ≤ (630658104443097/625000000000000 : ℝ) ^ (33/8 : ℝ) := by
    have hpowers : (12973438983307054487/12500000000000000000 : ℝ)^8 ≤ (630658104443097/625000000000000 : ℝ)^33 := by
      have hnat : (12973438983307054487 : ℕ)^8*625000000000000^33 ≤ 630658104443097^33*12500000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        12973438983307054487 12500000000000000000 630658104443097 625000000000000 8 33 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (630658104443097/625000000000000 : ℝ)) (X := (12973438983307054487/12500000000000000000 : ℝ)) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have major_s7_0 : P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0))+(11395879977517/955700000000000 : ℝ)*((1 : ℝ)*(X 1 1+X 2 1))+(11236537794871/955700000000000 : ℝ)*((1 : ℝ)*(X 1 2+X 2 2)) := by
    have hh := chart_majorant (a := (33/8 : ℝ)) (rho := (9557/25000 : ℝ)) (alpha := (11395879977517/955700000000000 : ℝ)) (beta := (11236537794871/955700000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s7_pow0,s7_corner0a]) (by linarith only [s7_pow0,s7_corner0b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, false, true]] hX 0 (by
        change ((1 : ℝ)*pair X 0 1) ≤ (9557/25000 : ℝ)*((1 : ℝ)*pair X 0 0)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s6_0])
    change lpNorm p (pair X 0) ≤ ((1 : ℝ)*pair X 0 0)+(11395879977517/955700000000000 : ℝ)*((1 : ℝ)*pair X 0 1)+(11236537794871/955700000000000 : ℝ)*((1 : ℝ)*pair X 0 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s7_pow1 : (43987/100000 : ℝ) ^ (33/8 : ℝ) ≤ (1689207185845666101/50000000000000000000 : ℝ) := by
    have hpowers : (43987/100000 : ℝ)^33 ≤ (1689207185845666101/50000000000000000000 : ℝ)^8 := by
      have hnat : (43987 : ℕ)^33*50000000000000000000^8 ≤ 1689207185845666101^8*100000^33 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        43987 100000 1689207185845666101 50000000000000000000 33 8 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (43987/100000 : ℝ)) (X := (1689207185845666101/50000000000000000000 : ℝ)) (by norm_num) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have s7_corner1a : (51689207185845666101/50000000000000000000 : ℝ) ≤ (5040436569651171/5000000000000000 : ℝ) ^ (33/8 : ℝ) := by
    have hpowers : (51689207185845666101/50000000000000000000 : ℝ)^8 ≤ (5040436569651171/5000000000000000 : ℝ)^33 := by
      have hnat : (51689207185845666101 : ℕ)^8*5000000000000000^33 ≤ 5040436569651171^33*50000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        51689207185845666101 50000000000000000000 5040436569651171 5000000000000000 8 33 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5040436569651171/5000000000000000 : ℝ)) (X := (51689207185845666101/50000000000000000000 : ℝ)) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have s7_corner1b : (26689207185845666101/25000000000000000000 : ℝ) ≤ (2539942038352733/2500000000000000 : ℝ) ^ (33/8 : ℝ) := by
    have hpowers : (26689207185845666101/25000000000000000000 : ℝ)^8 ≤ (2539942038352733/2500000000000000 : ℝ)^33 := by
      have hnat : (26689207185845666101 : ℕ)^8*2500000000000000^33 ≤ 2539942038352733^33*25000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        26689207185845666101 25000000000000000000 2539942038352733 2500000000000000 8 33 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2539942038352733/2500000000000000 : ℝ)) (X := (26689207185845666101/25000000000000000000 : ℝ)) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have major_s7_1 : P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1))+(40436569651171/2199350000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 2 0))+(7889501410859/439870000000000 : ℝ)*((-1 : ℝ)*(X 0 2+X 2 2)) := by
    have hh := chart_majorant (a := (33/8 : ℝ)) (rho := (43987/100000 : ℝ)) (alpha := (40436569651171/2199350000000000 : ℝ)) (beta := (7889501410859/439870000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s7_pow1,s7_corner1a]) (by linarith only [s7_pow1,s7_corner1b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, false, true]] hX 1 (by
        change ((1 : ℝ)*pair X 1 0) ≤ (43987/100000 : ℝ)*((1 : ℝ)*pair X 1 1)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s6_1])
    change lpNorm p (pair X 1) ≤ ((1 : ℝ)*pair X 1 1)+(40436569651171/2199350000000000 : ℝ)*((1 : ℝ)*pair X 1 0)+(7889501410859/439870000000000 : ℝ)*((-1 : ℝ)*pair X 1 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s7_pow2 : (42537/100000 : ℝ) ^ (33/8 : ℝ) ≤ (2942139671764616091/100000000000000000000 : ℝ) := by
    have hpowers : (42537/100000 : ℝ)^33 ≤ (2942139671764616091/100000000000000000000 : ℝ)^8 := by
      have hnat : (42537 : ℕ)^33*100000000000000000000^8 ≤ 2942139671764616091^8*100000^33 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        42537 100000 2942139671764616091 100000000000000000000 33 8 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (42537/100000 : ℝ)) (X := (2942139671764616091/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have s7_corner2a : (102942139671764616091/100000000000000000000 : ℝ) ≤ (5035271576277773/5000000000000000 : ℝ) ^ (33/8 : ℝ) := by
    have hpowers : (102942139671764616091/100000000000000000000 : ℝ)^8 ≤ (5035271576277773/5000000000000000 : ℝ)^33 := by
      have hnat : (102942139671764616091 : ℕ)^8*5000000000000000^33 ≤ 5035271576277773^33*100000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        102942139671764616091 100000000000000000000 5035271576277773 5000000000000000 8 33 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5035271576277773/5000000000000000 : ℝ)) (X := (102942139671764616091/100000000000000000000 : ℝ)) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have s7_corner2b : (52942139671764616091/50000000000000000000 : ℝ) ≤ (10139575047410239/10000000000000000 : ℝ) ^ (33/8 : ℝ) := by
    have hpowers : (52942139671764616091/50000000000000000000 : ℝ)^8 ≤ (10139575047410239/10000000000000000 : ℝ)^33 := by
      have hnat : (52942139671764616091 : ℕ)^8*10000000000000000^33 ≤ 10139575047410239^33*50000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        52942139671764616091 50000000000000000000 10139575047410239 10000000000000000 8 33 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10139575047410239/10000000000000000 : ℝ)) (X := (52942139671764616091/50000000000000000000 : ℝ)) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have major_s7_2 : P 2 ≤ ((1 : ℝ)*(X 0 2+X 1 2))+(1068835644781/64450000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 1 0))+(23010631618231/1417900000000000 : ℝ)*((-1 : ℝ)*(X 0 1+X 1 1)) := by
    have hh := chart_majorant (a := (33/8 : ℝ)) (rho := (42537/100000 : ℝ)) (alpha := (1068835644781/64450000000000 : ℝ)) (beta := (23010631618231/1417900000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s7_pow2,s7_corner2a]) (by linarith only [s7_pow2,s7_corner2b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, false, true]] hX 2 (by
        change ((1 : ℝ)*pair X 2 0) ≤ (42537/100000 : ℝ)*((1 : ℝ)*pair X 2 2)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s6_2])
    change lpNorm p (pair X 2) ≤ ((1 : ℝ)*pair X 2 2)+(1068835644781/64450000000000 : ℝ)*((1 : ℝ)*pair X 2 0)+(23010631618231/1417900000000000 : ℝ)*((-1 : ℝ)*pair X 2 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have sp_s7_0 : ((-1393760603/5000000000 : ℝ)*X 0 0+(5036411853/10000000000 : ℝ)*X 0 1+(5046055203/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c304053_s7_s7_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s7_1 : ((564514431/1250000000 : ℝ)*X 1 0+(-1157650833/5000000000 : ℝ)*X 1 1+(5915897907/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c304053_s7_s7_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s7_2 : ((452952123/1000000000 : ℝ)*X 2 0+(5909831159/10000000000 : ℝ)*X 2 1+(-230689877/1000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c304053_s7_s7_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s7_6 : ((6212706577/10000000000 : ℝ)*X 0 0+(103155121/312500000 : ℝ)*X 0 1+(1643034057/5000000000 : ℝ)*X 0 2+(6212706577/10000000000 : ℝ)*X 1 0+(103155121/312500000 : ℝ)*X 1 1+(1643034057/5000000000 : ℝ)*X 1 2+(6212706577/10000000000 : ℝ)*X 2 0+(103155121/312500000 : ℝ)*X 2 1+(1643034057/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c304053_s7_s7_6 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s7_7 : ((-2743316857/10000000000 : ℝ)*X 0 0+(110906741/250000000 : ℝ)*X 0 1+(5659518519/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c304053_s7_s7_7 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s7_8 : ((4365045063/10000000000 : ℝ)*X 1 0+(-202272487/1000000000 : ℝ)*X 1 1+(250572771/400000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c304053_s7_s7_8 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s7_9 : ((175139359/400000000 : ℝ)*X 2 0+(1292808323/2000000000 : ℝ)*X 2 1+(-106979489/625000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c304053_s7_s7_9 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s7_13 : ((38179759/62500000 : ℝ)*X 0 0+(1014045241/2500000000 : ℝ)*X 0 1+(2607409241/10000000000 : ℝ)*X 0 2+(38179759/62500000 : ℝ)*X 1 0+(1014045241/2500000000 : ℝ)*X 1 1+(2607409241/10000000000 : ℝ)*X 1 2+(38179759/62500000 : ℝ)*X 2 0+(1014045241/2500000000 : ℝ)*X 2 1+(2607409241/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c304053_s7_s7_13 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s7_14 : ((-68524983/312500000 : ℝ)*X 0 0+(309074929/625000000 : ℝ)*X 0 1+(5603798181/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c304053_s7_s7_14 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s7_15 : ((4204093317/10000000000 : ℝ)*X 1 0+(-135864669/625000000 : ℝ)*X 1 1+(6299942321/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c304053_s7_s7_15 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s7_16 : ((5142385057/10000000000 : ℝ)*X 2 0+(5719467777/10000000000 : ℝ)*X 2 1+(-1767394429/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c304053_s7_s7_16 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s7_20 : ((1717489757/2500000000 : ℝ)*X 0 0+(641528317/2000000000 : ℝ)*X 0 1+(633745719/2500000000 : ℝ)*X 0 2+(1717489757/2500000000 : ℝ)*X 1 0+(641528317/2000000000 : ℝ)*X 1 1+(633745719/2500000000 : ℝ)*X 1 2+(1717489757/2500000000 : ℝ)*X 2 0+(641528317/2000000000 : ℝ)*X 2 1+(633745719/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c304053_s7_s7_20 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s7_21 : ((-427102071/2000000000 : ℝ)*X 0 0+(212182747/400000000 : ℝ)*X 0 1+(5294162593/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c304053_s7_s7_21 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s7_22 : ((5186240269/10000000000 : ℝ)*X 1 0+(-455029203/2500000000 : ℝ)*X 1 1+(5640178233/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c304053_s7_s7_22 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s7_23 : ((261857631/625000000 : ℝ)*X 2 0+(3197685537/5000000000 : ℝ)*X 2 1+(-82277601/400000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c304053_s7_s7_23 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s7_27 : ((1731627947/2500000000 : ℝ)*X 0 0+(2842175687/10000000000 : ℝ)*X 0 1+(1419133243/5000000000 : ℝ)*X 0 2+(1731627947/2500000000 : ℝ)*X 1 0+(2842175687/10000000000 : ℝ)*X 1 1+(1419133243/5000000000 : ℝ)*X 1 2+(1731627947/2500000000 : ℝ)*X 2 0+(2842175687/10000000000 : ℝ)*X 2 1+(1419133243/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c304053_s7_s7_27 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have ratio_s7_0 : (0 : ℝ) ≤ ((11713/50000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(11713/50000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (1118061270958265748287445462093/59606213188610000000000000000000000 : ℝ) := by norm_num
    linear_combination (42080534923/100000000000 : ℝ)*(base49) + (497742472301/500000000000 : ℝ)*(base59) + (1320883/1000000000000 : ℝ)*(base60) + (1637618405407/200000000000 : ℝ)*(major_s7_0) + (1637618405407/200000000000 : ℝ)*(major_s7_1) + (1637618405407/200000000000 : ℝ)*(major_s7_2) + (69209687/500000000000 : ℝ)*(sp_s7_0) + (1943541/50000000000 : ℝ)*(sp_s7_6) + (686092951597/62500000000 : ℝ)*(sp_s7_7) + (10977257464509/1000000000000 : ℝ)*(sp_s7_8) + (2744311474379/250000000000 : ℝ)*(sp_s7_9) + (539851328583/100000000000 : ℝ)*(sp_s7_13) + (368180417/1000000000000 : ℝ)*(sp_s7_15) + (379747411/1000000000000 : ℝ)*(sp_s7_23) + (5398552156651/1000000000000 : ℝ)*(f.failure) + (5488812822463/500000000000 : ℝ)*(f.sum) + (55987111361135943/283496215000000000000000000000 : ℝ)*base63 + (74573684235587/283580000000000000000000000 : ℝ)*base65 + (64638791220579/87974000000000000000000000 : ℝ)*base67 + (5820522082623/12890000000000000000000000 : ℝ)*base69 + (244426053902277/33877175750000000000000000000 : ℝ)*base71 + (75193869852509/191140000000000000000000000 : ℝ)*base73 + (4826711874049/87974000000000000000000000 : ℝ)*base75 + (44863557643777/191140000000000000000000000 : ℝ)*base76 + (5625742381915350711/8407675180000000000000000000000 : ℝ)*base79 + (1/1000000000000 : ℝ)*base85 + (8809/12500000000000000 : ℝ)*base87 + (8809/12500000000000000 : ℝ)*base89 + (8809/12500000000000000 : ℝ)*base91 + (1/1000000000000 : ℝ)*base92 + hcertificate_margin
  have ratio_s7_1 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(27131/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(27131/100000 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (187330870979142919503878541741/11921242637722000000000000000000000 : ℝ) := by norm_num
    linear_combination (6053/1953125000 : ℝ)*(base39) + (513229378783/1000000000000 : ℝ)*(base49) + (610137255353/1000000000000 : ℝ)*(base59) + (8064968898397/1000000000000 : ℝ)*(major_s7_0) + (8064968898397/1000000000000 : ℝ)*(major_s7_1) + (8064968898397/1000000000000 : ℝ)*(major_s7_2) + (21212999/500000000000 : ℝ)*(sp_s7_0) + (76091123/1000000000000 : ℝ)*(sp_s7_1) + (30865377/250000000000 : ℝ)*(sp_s7_7) + (10812391744851/1000000000000 : ℝ)*(sp_s7_14) + (5406240770617/500000000000 : ℝ)*(sp_s7_15) + (2703139408089/250000000000 : ℝ)*(sp_s7_16) + (5317258702211/1000000000000 : ℝ)*(sp_s7_20) + (116224207/1000000000000 : ℝ)*(sp_s7_27) + (2658687463209/500000000000 : ℝ)*(f.failure) + (2703139408089/250000000000 : ℝ)*(f.sum) + (438699331027110721/1417481075000000000000000000000 : ℝ)*base63 + (1310025667913/1417900000000000000000000000 : ℝ)*base65 + (31455803356091/54983750000000000000000000 : ℝ)*base66 + (10548383636113/64450000000000000000000000 : ℝ)*base68 + (428269032310750567/846929393750000000000000000000 : ℝ)*base71 + (767962889207623/955700000000000000000000000 : ℝ)*base72 + (651310103428427/2199350000000000000000000000 : ℝ)*base75 + (216091294434329/955700000000000000000000000 : ℝ)*base77 + (28937239570850802601/42038375900000000000000000000000 : ℝ)*base78 + (1/1000000000000 : ℝ)*base81 + (1/1000000000000 : ℝ)*base83 + (1819/6250000000000000 : ℝ)*base86 + (1819/6250000000000000 : ℝ)*base88 + (1819/6250000000000000 : ℝ)*base90 + hcertificate_margin
  have ratio_s7_2 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(13137/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(13137/50000 : ℝ)*X 1 2) := by
    have hcertificate_margin : (0 : ℝ) ≤ (225253159255667183697588639/21019187950000000000000000000000 : ℝ) := by norm_num
    linear_combination (242847536187/1000000000000 : ℝ)*(base40) + (183078527511/500000000000 : ℝ)*(base49) + (62928270857/100000000000 : ℝ)*(base59) + (3692685695543/500000000000 : ℝ)*(major_s7_0) + (3692685695543/500000000000 : ℝ)*(major_s7_1) + (3692685695543/500000000000 : ℝ)*(major_s7_2) + (39796909/1000000000000 : ℝ)*(sp_s7_0) + (31280269/500000000000 : ℝ)*(sp_s7_2) + (19321037/1000000000000 : ℝ)*(sp_s7_9) + (247491053/1000000000000 : ℝ)*(sp_s7_20) + (1237674374861/125000000000 : ℝ)*(sp_s7_21) + (9901434795797/1000000000000 : ℝ)*(sp_s7_22) + (4950676457111/500000000000 : ℝ)*(sp_s7_23) + (2434528461567/500000000000 : ℝ)*(sp_s7_27) + (4869304414187/1000000000000 : ℝ)*(f.failure) + (9901434795797/1000000000000 : ℝ)*(f.sum) + (177790448465736127/1417481075000000000000000000000 : ℝ)*base62 + (441225116288767/708950000000000000000000000 : ℝ)*base65 + (32554425120149/87974000000000000000000000 : ℝ)*base67 + (32372179894461/64450000000000000000000000 : ℝ)*base69 + (1749128997579957317/6775435150000000000000000000000 : ℝ)*base70 + (98306029500087/119462500000000000000000000 : ℝ)*base73 + (1062654060359901/2199350000000000000000000000 : ℝ)*base75 + (150575009062151/477850000000000000000000000 : ℝ)*base77 + (159472126914044591/21019187950000000000000000000000 : ℝ)*base79 + (3667/12500000000000000 : ℝ)*base86 + (3667/12500000000000000 : ℝ)*base88 + (3667/12500000000000000 : ℝ)*base90 + hcertificate_margin
  exact ⟨ratio_s7_0,ratio_s7_1,ratio_s7_2⟩

end HlawkaSchatten.DiagonalCutoff4

theorem solution (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (18959/12500 : ℝ) (187821/100000 : ℝ) (76617/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, false, true]])
    (hprev6 : (0 : ℝ) ≤ ((9557/25000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(9557/25000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(43987/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(43987/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(42537/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(42537/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((11713/50000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(11713/50000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(27131/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(27131/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(13137/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(13137/50000 : ℝ)*X 1 2) := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c304053_s7 p hpa hpb X hX hprev6

#print axioms solution
