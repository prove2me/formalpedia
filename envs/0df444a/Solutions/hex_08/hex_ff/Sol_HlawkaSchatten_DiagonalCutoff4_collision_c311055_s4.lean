-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c311055_s4
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T23:59:50.889995+00:00
-- url     : https://prove2.me/submissions/4acf6461-a475-467b-831e-85db3bbafc56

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
theorem collision_support_c311055_s4_s4_0 (p : ℝ) (hpa : (71/16 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ)) (x : Fin 3 → ℝ) :
    (-2423671459/10000000000 : ℝ)*x 0 + (5454294617/10000000000 : ℝ)*x 1 + (4708146053/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2423671459/10000000000 : ℝ)^9 ≤ (2020780388421/12500000000000 : ℝ)^7 := by
    have hnat : (2423671459 : ℕ)^9*12500000000000^7 ≤ 2020780388421^7*10000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2423671459 10000000000 2020780388421 12500000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5454294617/10000000000 : ℝ)^9 ≤ (45869187571211/100000000000000 : ℝ)^7 := by
    have hnat : (5454294617 : ℕ)^9*100000000000000^7 ≤ 45869187571211^7*10000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5454294617 10000000000 45869187571211 100000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4708146053/10000000000 : ℝ)^9 ≤ (18982284650963/50000000000000 : ℝ)^7 := by
    have hnat : (4708146053 : ℕ)^9*50000000000000^7 ≤ 18982284650963^7*10000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4708146053 10000000000 18982284650963 50000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (9/2 : ℝ)) 9 7 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-2423671459/10000000000 : ℝ), (5454294617/10000000000 : ℝ), (4708146053/10000000000 : ℝ)] ![(2020780388421/12500000000000 : ℝ), (45869187571211/100000000000000 : ℝ), (18982284650963/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-2423671459/10000000000 : ℝ)|^9 ≤ (2020780388421/12500000000000 : ℝ)^7
        have hw : |(-2423671459/10000000000 : ℝ)|=(2423671459/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5454294617/10000000000 : ℝ)|^9 ≤ (45869187571211/100000000000000 : ℝ)^7
        have hw : |(5454294617/10000000000 : ℝ)|=(5454294617/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4708146053/10000000000 : ℝ)|^9 ≤ (18982284650963/50000000000000 : ℝ)^7
        have hw : |(4708146053/10000000000 : ℝ)|=(4708146053/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c311055_s4_s4_1 (p : ℝ) (hpa : (71/16 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ)) (x : Fin 3 → ℝ) :
    (1176551811/2500000000 : ℝ)*x 0 + (-419931467/2500000000 : ℝ)*x 1 + (6010238699/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1176551811/2500000000 : ℝ)^9 ≤ (37944469929617/100000000000000 : ℝ)^7 := by
    have hnat : (1176551811 : ℕ)^9*100000000000000^7 ≤ 37944469929617^7*2500000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1176551811 2500000000 37944469929617 100000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (419931467/2500000000 : ℝ)^9 ≤ (10089693097187/100000000000000 : ℝ)^7 := by
    have hnat : (419931467 : ℕ)^9*100000000000000^7 ≤ 10089693097187^7*2500000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      419931467 2500000000 10089693097187 100000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (6010238699/10000000000 : ℝ)^9 ≤ (51965836956951/100000000000000 : ℝ)^7 := by
    have hnat : (6010238699 : ℕ)^9*100000000000000^7 ≤ 51965836956951^7*10000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6010238699 10000000000 51965836956951 100000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (9/2 : ℝ)) 9 7 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1176551811/2500000000 : ℝ), (-419931467/2500000000 : ℝ), (6010238699/10000000000 : ℝ)] ![(37944469929617/100000000000000 : ℝ), (10089693097187/100000000000000 : ℝ), (51965836956951/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1176551811/2500000000 : ℝ)|^9 ≤ (37944469929617/100000000000000 : ℝ)^7
        have hw : |(1176551811/2500000000 : ℝ)|=(1176551811/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-419931467/2500000000 : ℝ)|^9 ≤ (10089693097187/100000000000000 : ℝ)^7
        have hw : |(-419931467/2500000000 : ℝ)|=(419931467/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(6010238699/10000000000 : ℝ)|^9 ≤ (51965836956951/100000000000000 : ℝ)^7
        have hw : |(6010238699/10000000000 : ℝ)|=(6010238699/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c311055_s4_s4_2 (p : ℝ) (hpa : (71/16 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ)) (x : Fin 3 → ℝ) :
    (188321419/400000000 : ℝ)*x 0 + (5452375247/10000000000 : ℝ)*x 1 + (-2426224579/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (188321419/400000000 : ℝ)^9 ≤ (37963422891061/100000000000000 : ℝ)^7 := by
    have hnat : (188321419 : ℕ)^9*100000000000000^7 ≤ 37963422891061^7*400000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      188321419 400000000 37963422891061 100000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5452375247/10000000000 : ℝ)^9 ≤ (22924217694023/50000000000000 : ℝ)^7 := by
    have hnat : (5452375247 : ℕ)^9*50000000000000^7 ≤ 22924217694023^7*10000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5452375247 10000000000 22924217694023 50000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2426224579/10000000000 : ℝ)^9 ≤ (8094070854629/50000000000000 : ℝ)^7 := by
    have hnat : (2426224579 : ℕ)^9*50000000000000^7 ≤ 8094070854629^7*10000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2426224579 10000000000 8094070854629 50000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (9/2 : ℝ)) 9 7 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(188321419/400000000 : ℝ), (5452375247/10000000000 : ℝ), (-2426224579/10000000000 : ℝ)] ![(37963422891061/100000000000000 : ℝ), (22924217694023/50000000000000 : ℝ), (8094070854629/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(188321419/400000000 : ℝ)|^9 ≤ (37963422891061/100000000000000 : ℝ)^7
        have hw : |(188321419/400000000 : ℝ)|=(188321419/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5452375247/10000000000 : ℝ)|^9 ≤ (22924217694023/50000000000000 : ℝ)^7
        have hw : |(5452375247/10000000000 : ℝ)|=(5452375247/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2426224579/10000000000 : ℝ)|^9 ≤ (8094070854629/50000000000000 : ℝ)^7
        have hw : |(-2426224579/10000000000 : ℝ)|=(2426224579/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c311055_s4_s4_6 (p : ℝ) (hpa : (71/16 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ)) (x : Fin 3 → ℝ) :
    (2886103223/5000000000 : ℝ)*x 0 + (4058910571/10000000000 : ℝ)*x 1 + (139056833/500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2886103223/5000000000 : ℝ)^9 ≤ (15417140699/31250000000 : ℝ)^7 := by
    have hnat : (2886103223 : ℕ)^9*31250000000^7 ≤ 15417140699^7*5000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2886103223 5000000000 15417140699 31250000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4058910571/10000000000 : ℝ)^9 ≤ (3921357980171/12500000000000 : ℝ)^7 := by
    have hnat : (4058910571 : ℕ)^9*12500000000000^7 ≤ 3921357980171^7*10000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4058910571 10000000000 3921357980171 12500000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (139056833/500000000 : ℝ)^9 ≤ (19294285910269/100000000000000 : ℝ)^7 := by
    have hnat : (139056833 : ℕ)^9*100000000000000^7 ≤ 19294285910269^7*500000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      139056833 500000000 19294285910269 100000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (9/2 : ℝ)) 9 7 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2886103223/5000000000 : ℝ), (4058910571/10000000000 : ℝ), (139056833/500000000 : ℝ)] ![(15417140699/31250000000 : ℝ), (3921357980171/12500000000000 : ℝ), (19294285910269/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2886103223/5000000000 : ℝ)|^9 ≤ (15417140699/31250000000 : ℝ)^7
        have hw : |(2886103223/5000000000 : ℝ)|=(2886103223/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4058910571/10000000000 : ℝ)|^9 ≤ (3921357980171/12500000000000 : ℝ)^7
        have hw : |(4058910571/10000000000 : ℝ)|=(4058910571/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(139056833/500000000 : ℝ)|^9 ≤ (19294285910269/100000000000000 : ℝ)^7
        have hw : |(139056833/500000000 : ℝ)|=(139056833/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c311055_s4_s4_7 (p : ℝ) (hpa : (71/16 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ)) (x : Fin 3 → ℝ) :
    (-468282821/2000000000 : ℝ)*x 0 + (2596142199/5000000000 : ℝ)*x 1 + (1260963327/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (468282821/2000000000 : ℝ)^9 ≤ (483258136521/3125000000000 : ℝ)^7 := by
    have hnat : (468282821 : ℕ)^9*3125000000000^7 ≤ 483258136521^7*2000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      468282821 2000000000 483258136521 3125000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2596142199/5000000000 : ℝ)^9 ≤ (1345495789349/3125000000000 : ℝ)^7 := by
    have hnat : (2596142199 : ℕ)^9*3125000000000^7 ≤ 1345495789349^7*5000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2596142199 5000000000 1345495789349 3125000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1260963327/2500000000 : ℝ)^9 ≤ (1036996859123/2500000000000 : ℝ)^7 := by
    have hnat : (1260963327 : ℕ)^9*2500000000000^7 ≤ 1036996859123^7*2500000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1260963327 2500000000 1036996859123 2500000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (9/2 : ℝ)) 9 7 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-468282821/2000000000 : ℝ), (2596142199/5000000000 : ℝ), (1260963327/2500000000 : ℝ)] ![(483258136521/3125000000000 : ℝ), (1345495789349/3125000000000 : ℝ), (1036996859123/2500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-468282821/2000000000 : ℝ)|^9 ≤ (483258136521/3125000000000 : ℝ)^7
        have hw : |(-468282821/2000000000 : ℝ)|=(468282821/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2596142199/5000000000 : ℝ)|^9 ≤ (1345495789349/3125000000000 : ℝ)^7
        have hw : |(2596142199/5000000000 : ℝ)|=(2596142199/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1260963327/2500000000 : ℝ)|^9 ≤ (1036996859123/2500000000000 : ℝ)^7
        have hw : |(1260963327/2500000000 : ℝ)|=(1260963327/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c311055_s4_s4_8 (p : ℝ) (hpa : (71/16 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ)) (x : Fin 3 → ℝ) :
    (1169606389/2500000000 : ℝ)*x 0 + (-351403807/2500000000 : ℝ)*x 1 + (3110441951/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1169606389/2500000000 : ℝ)^9 ≤ (9414180265443/25000000000000 : ℝ)^7 := by
    have hnat : (1169606389 : ℕ)^9*25000000000000^7 ≤ 9414180265443^7*2500000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1169606389 2500000000 9414180265443 25000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (351403807/2500000000 : ℝ)^9 ≤ (8024162699839/100000000000000 : ℝ)^7 := by
    have hnat : (351403807 : ℕ)^9*100000000000000^7 ≤ 8024162699839^7*2500000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      351403807 2500000000 8024162699839 100000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3110441951/5000000000 : ℝ)^9 ≤ (54319116220707/100000000000000 : ℝ)^7 := by
    have hnat : (3110441951 : ℕ)^9*100000000000000^7 ≤ 54319116220707^7*5000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3110441951 5000000000 54319116220707 100000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (9/2 : ℝ)) 9 7 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1169606389/2500000000 : ℝ), (-351403807/2500000000 : ℝ), (3110441951/5000000000 : ℝ)] ![(9414180265443/25000000000000 : ℝ), (8024162699839/100000000000000 : ℝ), (54319116220707/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1169606389/2500000000 : ℝ)|^9 ≤ (9414180265443/25000000000000 : ℝ)^7
        have hw : |(1169606389/2500000000 : ℝ)|=(1169606389/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-351403807/2500000000 : ℝ)|^9 ≤ (8024162699839/100000000000000 : ℝ)^7
        have hw : |(-351403807/2500000000 : ℝ)|=(351403807/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(3110441951/5000000000 : ℝ)|^9 ≤ (54319116220707/100000000000000 : ℝ)^7
        have hw : |(3110441951/5000000000 : ℝ)|=(3110441951/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c311055_s4_s4_9 (p : ℝ) (hpa : (71/16 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ)) (x : Fin 3 → ℝ) :
    (2340126213/5000000000 : ℝ)*x 0 + (573295471/1000000000 : ℝ)*x 1 + (-8387959/40000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2340126213/5000000000 : ℝ)^9 ≤ (7535125581803/20000000000000 : ℝ)^7 := by
    have hnat : (2340126213 : ℕ)^9*20000000000000^7 ≤ 7535125581803^7*5000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2340126213 5000000000 7535125581803 20000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (573295471/1000000000 : ℝ)^9 ≤ (6112991792901/12500000000000 : ℝ)^7 := by
    have hnat : (573295471 : ℕ)^9*12500000000000^7 ≤ 6112991792901^7*1000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      573295471 1000000000 6112991792901 12500000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (8387959/40000000 : ℝ)^9 ≤ (6710218864521/50000000000000 : ℝ)^7 := by
    have hnat : (8387959 : ℕ)^9*50000000000000^7 ≤ 6710218864521^7*40000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      8387959 40000000 6710218864521 50000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (9/2 : ℝ)) 9 7 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2340126213/5000000000 : ℝ), (573295471/1000000000 : ℝ), (-8387959/40000000 : ℝ)] ![(7535125581803/20000000000000 : ℝ), (6112991792901/12500000000000 : ℝ), (6710218864521/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2340126213/5000000000 : ℝ)|^9 ≤ (7535125581803/20000000000000 : ℝ)^7
        have hw : |(2340126213/5000000000 : ℝ)|=(2340126213/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(573295471/1000000000 : ℝ)|^9 ≤ (6112991792901/12500000000000 : ℝ)^7
        have hw : |(573295471/1000000000 : ℝ)|=(573295471/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-8387959/40000000 : ℝ)|^9 ≤ (6710218864521/50000000000000 : ℝ)^7
        have hw : |(-8387959/40000000 : ℝ)|=(8387959/40000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c311055_s4_s4_13 (p : ℝ) (hpa : (71/16 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ)) (x : Fin 3 → ℝ) :
    (1115811509/2000000000 : ℝ)*x 0 + (291839343/625000000 : ℝ)*x 1 + (288982919/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1115811509/2000000000 : ℝ)^9 ≤ (47222573653313/100000000000000 : ℝ)^7 := by
    have hnat : (1115811509 : ℕ)^9*100000000000000^7 ≤ 47222573653313^7*2000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1115811509 2000000000 47222573653313 100000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (291839343/625000000 : ℝ)^9 ≤ (7512729745497/20000000000000 : ℝ)^7 := by
    have hnat : (291839343 : ℕ)^9*20000000000000^7 ≤ 7512729745497^7*625000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      291839343 625000000 7512729745497 20000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (288982919/1250000000 : ℝ)^9 ≤ (3803444402071/25000000000000 : ℝ)^7 := by
    have hnat : (288982919 : ℕ)^9*25000000000000^7 ≤ 3803444402071^7*1250000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      288982919 1250000000 3803444402071 25000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (9/2 : ℝ)) 9 7 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1115811509/2000000000 : ℝ), (291839343/625000000 : ℝ), (288982919/1250000000 : ℝ)] ![(47222573653313/100000000000000 : ℝ), (7512729745497/20000000000000 : ℝ), (3803444402071/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1115811509/2000000000 : ℝ)|^9 ≤ (47222573653313/100000000000000 : ℝ)^7
        have hw : |(1115811509/2000000000 : ℝ)|=(1115811509/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(291839343/625000000 : ℝ)|^9 ≤ (7512729745497/20000000000000 : ℝ)^7
        have hw : |(291839343/625000000 : ℝ)|=(291839343/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(288982919/1250000000 : ℝ)|^9 ≤ (3803444402071/25000000000000 : ℝ)^7
        have hw : |(288982919/1250000000 : ℝ)|=(288982919/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c311055_s4_s4_14 (p : ℝ) (hpa : (71/16 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ)) (x : Fin 3 → ℝ) :
    (-411925319/2000000000 : ℝ)*x 0 + (5377309159/10000000000 : ℝ)*x 1 + (39676651/78125000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (411925319/2000000000 : ℝ)^9 ≤ (13113785022747/100000000000000 : ℝ)^7 := by
    have hnat : (411925319 : ℕ)^9*100000000000000^7 ≤ 13113785022747^7*2000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      411925319 2000000000 13113785022747 100000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5377309159/10000000000 : ℝ)^9 ≤ (45038464887673/100000000000000 : ℝ)^7 := by
    have hnat : (5377309159 : ℕ)^9*100000000000000^7 ≤ 45038464887673^7*10000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5377309159 10000000000 45038464887673 100000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (39676651/78125000 : ℝ)^9 ≤ (10461937519341/25000000000000 : ℝ)^7 := by
    have hnat : (39676651 : ℕ)^9*25000000000000^7 ≤ 10461937519341^7*78125000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      39676651 78125000 10461937519341 25000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (9/2 : ℝ)) 9 7 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-411925319/2000000000 : ℝ), (5377309159/10000000000 : ℝ), (39676651/78125000 : ℝ)] ![(13113785022747/100000000000000 : ℝ), (45038464887673/100000000000000 : ℝ), (10461937519341/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-411925319/2000000000 : ℝ)|^9 ≤ (13113785022747/100000000000000 : ℝ)^7
        have hw : |(-411925319/2000000000 : ℝ)|=(411925319/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5377309159/10000000000 : ℝ)|^9 ≤ (45038464887673/100000000000000 : ℝ)^7
        have hw : |(5377309159/10000000000 : ℝ)|=(5377309159/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(39676651/78125000 : ℝ)|^9 ≤ (10461937519341/25000000000000 : ℝ)^7
        have hw : |(39676651/78125000 : ℝ)|=(39676651/78125000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c311055_s4_s4_15 (p : ℝ) (hpa : (71/16 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ)) (x : Fin 3 → ℝ) :
    (22568211/50000000 : ℝ)*x 0 + (-1637348889/10000000000 : ℝ)*x 1 + (1554267889/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (22568211/50000000 : ℝ)^9 ≤ (17980037743749/50000000000000 : ℝ)^7 := by
    have hnat : (22568211 : ℕ)^9*50000000000000^7 ≤ 17980037743749^7*50000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      22568211 50000000 17980037743749 50000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1637348889/10000000000 : ℝ)^9 ≤ (1952720779841/20000000000000 : ℝ)^7 := by
    have hnat : (1637348889 : ℕ)^9*20000000000000^7 ≤ 1952720779841^7*10000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1637348889 10000000000 1952720779841 20000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1554267889/2500000000 : ℝ)^9 ≤ (27138160299039/50000000000000 : ℝ)^7 := by
    have hnat : (1554267889 : ℕ)^9*50000000000000^7 ≤ 27138160299039^7*2500000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1554267889 2500000000 27138160299039 50000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (9/2 : ℝ)) 9 7 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(22568211/50000000 : ℝ), (-1637348889/10000000000 : ℝ), (1554267889/2500000000 : ℝ)] ![(17980037743749/50000000000000 : ℝ), (1952720779841/20000000000000 : ℝ), (27138160299039/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(22568211/50000000 : ℝ)|^9 ≤ (17980037743749/50000000000000 : ℝ)^7
        have hw : |(22568211/50000000 : ℝ)|=(22568211/50000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1637348889/10000000000 : ℝ)|^9 ≤ (1952720779841/20000000000000 : ℝ)^7
        have hw : |(-1637348889/10000000000 : ℝ)|=(1637348889/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1554267889/2500000000 : ℝ)|^9 ≤ (27138160299039/50000000000000 : ℝ)^7
        have hw : |(1554267889/2500000000 : ℝ)|=(1554267889/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c311055_s4_s4_16 (p : ℝ) (hpa : (71/16 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ)) (x : Fin 3 → ℝ) :
    (634818541/1250000000 : ℝ)*x 0 + (5375390753/10000000000 : ℝ)*x 1 + (-2062231121/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (634818541/1250000000 : ℝ)^9 ≤ (20923541319331/50000000000000 : ℝ)^7 := by
    have hnat : (634818541 : ℕ)^9*50000000000000^7 ≤ 20923541319331^7*1250000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      634818541 1250000000 20923541319331 50000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5375390753/10000000000 : ℝ)^9 ≤ (2813612950823/6250000000000 : ℝ)^7 := by
    have hnat : (5375390753 : ℕ)^9*6250000000000^7 ≤ 2813612950823^7*10000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5375390753 10000000000 2813612950823 6250000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2062231121/10000000000 : ℝ)^9 ≤ (6567555063447/50000000000000 : ℝ)^7 := by
    have hnat : (2062231121 : ℕ)^9*50000000000000^7 ≤ 6567555063447^7*10000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2062231121 10000000000 6567555063447 50000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (9/2 : ℝ)) 9 7 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(634818541/1250000000 : ℝ), (5375390753/10000000000 : ℝ), (-2062231121/10000000000 : ℝ)] ![(20923541319331/50000000000000 : ℝ), (2813612950823/6250000000000 : ℝ), (6567555063447/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(634818541/1250000000 : ℝ)|^9 ≤ (20923541319331/50000000000000 : ℝ)^7
        have hw : |(634818541/1250000000 : ℝ)|=(634818541/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5375390753/10000000000 : ℝ)|^9 ≤ (2813612950823/6250000000000 : ℝ)^7
        have hw : |(5375390753/10000000000 : ℝ)|=(5375390753/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2062231121/10000000000 : ℝ)|^9 ≤ (6567555063447/50000000000000 : ℝ)^7
        have hw : |(-2062231121/10000000000 : ℝ)|=(2062231121/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c311055_s4_s4_20 (p : ℝ) (hpa : (71/16 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ)) (x : Fin 3 → ℝ) :
    (6222359053/10000000000 : ℝ)*x 0 + (3958510587/10000000000 : ℝ)*x 1 + (2320583829/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (6222359053/10000000000 : ℝ)^9 ≤ (54335677590607/100000000000000 : ℝ)^7 := by
    have hnat : (6222359053 : ℕ)^9*100000000000000^7 ≤ 54335677590607^7*10000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6222359053 10000000000 54335677590607 100000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3958510587/10000000000 : ℝ)^9 ≤ (7594180376541/25000000000000 : ℝ)^7 := by
    have hnat : (3958510587 : ℕ)^9*25000000000000^7 ≤ 7594180376541^7*10000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3958510587 10000000000 7594180376541 25000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2320583829/10000000000 : ℝ)^9 ≤ (7643800446659/50000000000000 : ℝ)^7 := by
    have hnat : (2320583829 : ℕ)^9*50000000000000^7 ≤ 7643800446659^7*10000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2320583829 10000000000 7643800446659 50000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (9/2 : ℝ)) 9 7 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(6222359053/10000000000 : ℝ), (3958510587/10000000000 : ℝ), (2320583829/10000000000 : ℝ)] ![(54335677590607/100000000000000 : ℝ), (7594180376541/25000000000000 : ℝ), (7643800446659/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(6222359053/10000000000 : ℝ)|^9 ≤ (54335677590607/100000000000000 : ℝ)^7
        have hw : |(6222359053/10000000000 : ℝ)|=(6222359053/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3958510587/10000000000 : ℝ)|^9 ≤ (7594180376541/25000000000000 : ℝ)^7
        have hw : |(3958510587/10000000000 : ℝ)|=(3958510587/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2320583829/10000000000 : ℝ)|^9 ≤ (7643800446659/50000000000000 : ℝ)^7
        have hw : |(2320583829/10000000000 : ℝ)|=(2320583829/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c311055_s4_s4_21 (p : ℝ) (hpa : (71/16 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ)) (x : Fin 3 → ℝ) :
    (-104536473/500000000 : ℝ)*x 0 + (5735933781/10000000000 : ℝ)*x 1 + (2341035089/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (104536473/500000000 : ℝ)^9 ≤ (6684473804463/50000000000000 : ℝ)^7 := by
    have hnat : (104536473 : ℕ)^9*50000000000000^7 ≤ 6684473804463^7*500000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      104536473 500000000 6684473804463 50000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5735933781/10000000000 : ℝ)^9 ≤ (24468304944347/50000000000000 : ℝ)^7 := by
    have hnat : (5735933781 : ℕ)^9*50000000000000^7 ≤ 24468304944347^7*10000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5735933781 10000000000 24468304944347 50000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2341035089/5000000000 : ℝ)^9 ≤ (4711805310521/12500000000000 : ℝ)^7 := by
    have hnat : (2341035089 : ℕ)^9*12500000000000^7 ≤ 4711805310521^7*5000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2341035089 5000000000 4711805310521 12500000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (9/2 : ℝ)) 9 7 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-104536473/500000000 : ℝ), (5735933781/10000000000 : ℝ), (2341035089/5000000000 : ℝ)] ![(6684473804463/50000000000000 : ℝ), (24468304944347/50000000000000 : ℝ), (4711805310521/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-104536473/500000000 : ℝ)|^9 ≤ (6684473804463/50000000000000 : ℝ)^7
        have hw : |(-104536473/500000000 : ℝ)|=(104536473/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5735933781/10000000000 : ℝ)|^9 ≤ (24468304944347/50000000000000 : ℝ)^7
        have hw : |(5735933781/10000000000 : ℝ)|=(5735933781/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2341035089/5000000000 : ℝ)|^9 ≤ (4711805310521/12500000000000 : ℝ)^7
        have hw : |(2341035089/5000000000 : ℝ)|=(2341035089/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c311055_s4_s4_22 (p : ℝ) (hpa : (71/16 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ)) (x : Fin 3 → ℝ) :
    (5045616879/10000000000 : ℝ)*x 0 + (-70227779/500000000 : ℝ)*x 1 + (5876610309/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5045616879/10000000000 : ℝ)^9 ≤ (41498522443631/100000000000000 : ℝ)^7 := by
    have hnat : (5045616879 : ℕ)^9*100000000000000^7 ≤ 41498522443631^7*10000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5045616879 10000000000 41498522443631 100000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (70227779/500000000 : ℝ)^9 ≤ (4008193024661/50000000000000 : ℝ)^7 := by
    have hnat : (70227779 : ℕ)^9*50000000000000^7 ≤ 4008193024661^7*500000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      70227779 500000000 4008193024661 50000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5876610309/10000000000 : ℝ)^9 ≤ (50485091496023/100000000000000 : ℝ)^7 := by
    have hnat : (5876610309 : ℕ)^9*100000000000000^7 ≤ 50485091496023^7*10000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5876610309 10000000000 50485091496023 100000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (9/2 : ℝ)) 9 7 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5045616879/10000000000 : ℝ), (-70227779/500000000 : ℝ), (5876610309/10000000000 : ℝ)] ![(41498522443631/100000000000000 : ℝ), (4008193024661/50000000000000 : ℝ), (50485091496023/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5045616879/10000000000 : ℝ)|^9 ≤ (41498522443631/100000000000000 : ℝ)^7
        have hw : |(5045616879/10000000000 : ℝ)|=(5045616879/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-70227779/500000000 : ℝ)|^9 ≤ (4008193024661/50000000000000 : ℝ)^7
        have hw : |(-70227779/500000000 : ℝ)|=(70227779/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5876610309/10000000000 : ℝ)|^9 ≤ (50485091496023/100000000000000 : ℝ)^7
        have hw : |(5876610309/10000000000 : ℝ)|=(5876610309/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c311055_s4_s4_23 (p : ℝ) (hpa : (71/16 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ)) (x : Fin 3 → ℝ) :
    (896894227/2000000000 : ℝ)*x 0 + (5734014487/10000000000 : ℝ)*x 1 + (-233654163/1000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (896894227/2000000000 : ℝ)^9 ≤ (7132309033593/20000000000000 : ℝ)^7 := by
    have hnat : (896894227 : ℕ)^9*20000000000000^7 ≤ 7132309033593^7*2000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      896894227 2000000000 7132309033593 20000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5734014487/10000000000 : ℝ)^9 ≤ (48915557810997/100000000000000 : ℝ)^7 := by
    have hnat : (5734014487 : ℕ)^9*100000000000000^7 ≤ 48915557810997^7*10000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5734014487 10000000000 48915557810997 100000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (233654163/1000000000 : ℝ)^9 ≤ (15422897007773/100000000000000 : ℝ)^7 := by
    have hnat : (233654163 : ℕ)^9*100000000000000^7 ≤ 15422897007773^7*1000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      233654163 1000000000 15422897007773 100000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (9/2 : ℝ)) 9 7 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(896894227/2000000000 : ℝ), (5734014487/10000000000 : ℝ), (-233654163/1000000000 : ℝ)] ![(7132309033593/20000000000000 : ℝ), (48915557810997/100000000000000 : ℝ), (15422897007773/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(896894227/2000000000 : ℝ)|^9 ≤ (7132309033593/20000000000000 : ℝ)^7
        have hw : |(896894227/2000000000 : ℝ)|=(896894227/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5734014487/10000000000 : ℝ)|^9 ≤ (48915557810997/100000000000000 : ℝ)^7
        have hw : |(5734014487/10000000000 : ℝ)|=(5734014487/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-233654163/1000000000 : ℝ)|^9 ≤ (15422897007773/100000000000000 : ℝ)^7
        have hw : |(-233654163/1000000000 : ℝ)|=(233654163/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c311055_s4_s4_27 (p : ℝ) (hpa : (71/16 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ)) (x : Fin 3 → ℝ) :
    (6293255549/10000000000 : ℝ)*x 0 + (3426123349/10000000000 : ℝ)*x 1 + (2819669291/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (6293255549/10000000000 : ℝ)^9 ≤ (55132944385477/100000000000000 : ℝ)^7 := by
    have hnat : (6293255549 : ℕ)^9*100000000000000^7 ≤ 55132944385477^7*10000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6293255549 10000000000 55132944385477 100000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3426123349/10000000000 : ℝ)^9 ≤ (25228391652587/100000000000000 : ℝ)^7 := by
    have hnat : (3426123349 : ℕ)^9*100000000000000^7 ≤ 25228391652587^7*10000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3426123349 10000000000 25228391652587 100000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2819669291/10000000000 : ℝ)^9 ≤ (392773278887/2000000000000 : ℝ)^7 := by
    have hnat : (2819669291 : ℕ)^9*2000000000000^7 ≤ 392773278887^7*10000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2819669291 10000000000 392773278887 2000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (9/2 : ℝ)) 9 7 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(6293255549/10000000000 : ℝ), (3426123349/10000000000 : ℝ), (2819669291/10000000000 : ℝ)] ![(55132944385477/100000000000000 : ℝ), (25228391652587/100000000000000 : ℝ), (392773278887/2000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(6293255549/10000000000 : ℝ)|^9 ≤ (55132944385477/100000000000000 : ℝ)^7
        have hw : |(6293255549/10000000000 : ℝ)|=(6293255549/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3426123349/10000000000 : ℝ)|^9 ≤ (25228391652587/100000000000000 : ℝ)^7
        have hw : |(3426123349/10000000000 : ℝ)|=(3426123349/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2819669291/10000000000 : ℝ)|^9 ≤ (392773278887/2000000000000 : ℝ)^7
        have hw : |(2819669291/10000000000 : ℝ)|=(2819669291/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_c311055_s4 (p : ℝ) (hpa : (71/16 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (41087/25000 : ℝ) (89829/50000 : ℝ) (19517/25000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, true]])
    (hprev3 : (0 : ℝ) ≤ ((35487/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(35487/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(36397/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(36397/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(18001/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(18001/50000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((21473/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(21473/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(5587/25000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(5587/25000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(1357/6250 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(1357/6250 : ℝ)*X 1 2) := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : RawLinearData _ _ X N P T := raw_linear_data (by linarith : (1 : ℝ) ≤ p) X hX.raw
  have bounds := raw_linear_data_bounds f (by norm_num)
  have main0 : (19517/25000 : ℝ)*P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.main 0
    change (19517/25000 : ℝ)*P 0 ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order0 : 0 ≤ ((1 : ℝ)*(X 1 2+X 2 2)) ∧ ((1 : ℝ)*(X 1 2+X 2 2)) ≤ ((1 : ℝ)*(X 1 1+X 2 1)) ∧ ((1 : ℝ)*(X 1 1+X 2 1)) ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.ordered 0
    change 0 ≤ ((1 : ℝ)*pair X 0 2) ∧ ((1 : ℝ)*pair X 0 2) ≤ ((1 : ℝ)*pair X 0 1) ∧ ((1 : ℝ)*pair X 0 1) ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main1 : (19517/25000 : ℝ)*P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.main 1
    change (19517/25000 : ℝ)*P 1 ≤ ((1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order1 : 0 ≤ ((-1 : ℝ)*(X 0 2+X 2 2)) ∧ ((-1 : ℝ)*(X 0 2+X 2 2)) ≤ ((1 : ℝ)*(X 0 0+X 2 0)) ∧ ((1 : ℝ)*(X 0 0+X 2 0)) ≤ ((1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.ordered 1
    change 0 ≤ ((-1 : ℝ)*pair X 1 2) ∧ ((-1 : ℝ)*pair X 1 2) ≤ ((1 : ℝ)*pair X 1 0) ∧ ((1 : ℝ)*pair X 1 0) ≤ ((1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main2 : (19517/25000 : ℝ)*P 2 ≤ ((1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.main 2
    change (19517/25000 : ℝ)*P 2 ≤ ((1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order2 : 0 ≤ ((1 : ℝ)*(X 0 1+X 1 1)) ∧ ((1 : ℝ)*(X 0 1+X 1 1)) ≤ ((1 : ℝ)*(X 0 0+X 1 0)) ∧ ((1 : ℝ)*(X 0 0+X 1 0)) ≤ ((1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.ordered 2
    change 0 ≤ ((1 : ℝ)*pair X 2 1) ∧ ((1 : ℝ)*pair X 2 1) ≤ ((1 : ℝ)*pair X 2 0) ∧ ((1 : ℝ)*pair X 2 0) ≤ ((1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have base39 : ((-1 : ℝ)*X 1 2+(-1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order0.1]
  have base40 : ((-1 : ℝ)*X 1 1+(1 : ℝ)*X 1 2+(-1 : ℝ)*X 2 1+(1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order0.2.1]
  have base49 : ((1 : ℝ)*X 0 2+(1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order1.1]
  have base59 : ((-1 : ℝ)*X 0 1+(-1 : ℝ)*X 1 1) ≤ (0 : ℝ) := by
    linarith only [order2.1]
  have base60 : ((-1 : ℝ)*X 0 0+(1 : ℝ)*X 0 1+(-1 : ℝ)*X 1 0+(1 : ℝ)*X 1 1) ≤ (0 : ℝ) := by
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
  rcases hprev3 with ⟨ratio_s3_0,ratio_s3_1,ratio_s3_2⟩
  have s4_pow0 : (35487/100000 : ℝ) ^ (71/16 : ℝ) ≤ (1007934844023224723/100000000000000000000 : ℝ) := by
    have hpowers : (35487/100000 : ℝ)^71 ≤ (1007934844023224723/100000000000000000000 : ℝ)^16 := by
      have hnat : (35487 : ℕ)^71*100000000000000000000^16 ≤ 1007934844023224723^16*100000^71 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        35487 100000 1007934844023224723 100000000000000000000 71 16 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (35487/100000 : ℝ)) (X := (1007934844023224723/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 71 16 (by norm_num) hpowers
    exact h
  have s4_corner0a : (101007934844023224723/100000000000000000000 : ℝ) ≤ (10022625874764891/10000000000000000 : ℝ) ^ (71/16 : ℝ) := by
    have hpowers : (101007934844023224723/100000000000000000000 : ℝ)^16 ≤ (10022625874764891/10000000000000000 : ℝ)^71 := by
      have hnat : (101007934844023224723 : ℕ)^16*10000000000000000^71 ≤ 10022625874764891^71*100000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        101007934844023224723 100000000000000000000 10022625874764891 10000000000000000 16 71 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10022625874764891/10000000000000000 : ℝ)) (X := (101007934844023224723/100000000000000000000 : ℝ)) (by norm_num) 71 16 (by norm_num) hpowers
    exact h
  have s4_corner0b : (51007934844023224723/50000000000000000000 : ℝ) ≤ (10045077521039317/10000000000000000 : ℝ) ^ (71/16 : ℝ) := by
    have hpowers : (51007934844023224723/50000000000000000000 : ℝ)^16 ≤ (10045077521039317/10000000000000000 : ℝ)^71 := by
      have hnat : (51007934844023224723 : ℕ)^16*10000000000000000^71 ≤ 10045077521039317^71*50000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        51007934844023224723 50000000000000000000 10045077521039317 10000000000000000 16 71 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10045077521039317/10000000000000000 : ℝ)) (X := (51007934844023224723/50000000000000000000 : ℝ)) (by norm_num) 71 16 (by norm_num) hpowers
    exact h
  have major_s4_0 : P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0))+(22625874764891/3548700000000000 : ℝ)*((1 : ℝ)*(X 1 1+X 2 1))+(11225823137213/1774350000000000 : ℝ)*((1 : ℝ)*(X 1 2+X 2 2)) := by
    have hh := chart_majorant (a := (71/16 : ℝ)) (rho := (35487/100000 : ℝ)) (alpha := (22625874764891/3548700000000000 : ℝ)) (beta := (11225823137213/1774350000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s4_pow0,s4_corner0a]) (by linarith only [s4_pow0,s4_corner0b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, true]] hX 0 (by
        change ((1 : ℝ)*pair X 0 1) ≤ (35487/100000 : ℝ)*((1 : ℝ)*pair X 0 0)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s3_0])
    change lpNorm p (pair X 0) ≤ ((1 : ℝ)*pair X 0 0)+(22625874764891/3548700000000000 : ℝ)*((1 : ℝ)*pair X 0 1)+(11225823137213/1774350000000000 : ℝ)*((1 : ℝ)*pair X 0 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s4_pow1 : (36397/100000 : ℝ) ^ (71/16 : ℝ) ≤ (112779080582609541/10000000000000000000 : ℝ) := by
    have hpowers : (36397/100000 : ℝ)^71 ≤ (112779080582609541/10000000000000000000 : ℝ)^16 := by
      have hnat : (36397 : ℕ)^71*10000000000000000000^16 ≤ 112779080582609541^16*100000^71 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        36397 100000 112779080582609541 10000000000000000000 71 16 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (36397/100000 : ℝ)) (X := (112779080582609541/10000000000000000000 : ℝ)) (by norm_num) (by norm_num) 71 16 (by norm_num) hpowers
    exact h
  have s4_corner1a : (10112779080582609541/10000000000000000000 : ℝ) ≤ (2005060944212181/2000000000000000 : ℝ) ^ (71/16 : ℝ) := by
    have hpowers : (10112779080582609541/10000000000000000000 : ℝ)^16 ≤ (2005060944212181/2000000000000000 : ℝ)^71 := by
      have hnat : (10112779080582609541 : ℕ)^16*2000000000000000^71 ≤ 2005060944212181^71*10000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        10112779080582609541 10000000000000000000 2005060944212181 2000000000000000 16 71 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2005060944212181/2000000000000000 : ℝ)) (X := (10112779080582609541/10000000000000000000 : ℝ)) (by norm_num) 71 16 (by norm_num) hpowers
    exact h
  have s4_corner1b : (5112779080582609541/5000000000000000000 : ℝ) ≤ (5025195885258063/5000000000000000 : ℝ) ^ (71/16 : ℝ) := by
    have hpowers : (5112779080582609541/5000000000000000000 : ℝ)^16 ≤ (5025195885258063/5000000000000000 : ℝ)^71 := by
      have hnat : (5112779080582609541 : ℕ)^16*5000000000000000^71 ≤ 5025195885258063^71*5000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        5112779080582609541 5000000000000000000 5025195885258063 5000000000000000 16 71 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5025195885258063/5000000000000000 : ℝ)) (X := (5112779080582609541/5000000000000000000 : ℝ)) (by norm_num) 71 16 (by norm_num) hpowers
    exact h
  have major_s4_1 : P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1))+(5060944212181/727940000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 2 0))+(25087049455221/3639700000000000 : ℝ)*((-1 : ℝ)*(X 0 2+X 2 2)) := by
    have hh := chart_majorant (a := (71/16 : ℝ)) (rho := (36397/100000 : ℝ)) (alpha := (5060944212181/727940000000000 : ℝ)) (beta := (25087049455221/3639700000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s4_pow1,s4_corner1a]) (by linarith only [s4_pow1,s4_corner1b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, true]] hX 1 (by
        change ((1 : ℝ)*pair X 1 0) ≤ (36397/100000 : ℝ)*((1 : ℝ)*pair X 1 1)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s3_1])
    change lpNorm p (pair X 1) ≤ ((1 : ℝ)*pair X 1 1)+(5060944212181/727940000000000 : ℝ)*((1 : ℝ)*pair X 1 0)+(25087049455221/3639700000000000 : ℝ)*((-1 : ℝ)*pair X 1 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s4_pow2 : (18001/50000 : ℝ) ^ (71/16 : ℝ) ≤ (134310332065268513/12500000000000000000 : ℝ) := by
    have hpowers : (18001/50000 : ℝ)^71 ≤ (134310332065268513/12500000000000000000 : ℝ)^16 := by
      have hnat : (18001 : ℕ)^71*12500000000000000000^16 ≤ 134310332065268513^16*50000^71 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        18001 50000 134310332065268513 12500000000000000000 71 16 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (18001/50000 : ℝ)) (X := (134310332065268513/12500000000000000000 : ℝ)) (by norm_num) (by norm_num) 71 16 (by norm_num) hpowers
    exact h
  have s4_corner2a : (12634310332065268513/12500000000000000000 : ℝ) ≤ (2506028389655013/2500000000000000 : ℝ) ^ (71/16 : ℝ) := by
    have hpowers : (12634310332065268513/12500000000000000000 : ℝ)^16 ≤ (2506028389655013/2500000000000000 : ℝ)^71 := by
      have hnat : (12634310332065268513 : ℕ)^16*2500000000000000^71 ≤ 2506028389655013^71*12500000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        12634310332065268513 12500000000000000000 2506028389655013 2500000000000000 16 71 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2506028389655013/2500000000000000 : ℝ)) (X := (12634310332065268513/12500000000000000000 : ℝ)) (by norm_num) 71 16 (by norm_num) hpowers
    exact h
  have s4_corner2b : (6384310332065268513/6250000000000000000 : ℝ) ≤ (5024014676478781/5000000000000000 : ℝ) ^ (71/16 : ℝ) := by
    have hpowers : (6384310332065268513/6250000000000000000 : ℝ)^16 ≤ (5024014676478781/5000000000000000 : ℝ)^71 := by
      have hnat : (6384310332065268513 : ℕ)^16*5000000000000000^71 ≤ 5024014676478781^71*6250000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        6384310332065268513 6250000000000000000 5024014676478781 5000000000000000 16 71 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5024014676478781/5000000000000000 : ℝ)) (X := (6384310332065268513/6250000000000000000 : ℝ)) (by norm_num) 71 16 (by norm_num) hpowers
    exact h
  have major_s4_2 : P 2 ≤ ((1 : ℝ)*(X 0 2+X 1 2))+(6028389655013/900050000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 1 0))+(2391579433751/360020000000000 : ℝ)*((1 : ℝ)*(X 0 1+X 1 1)) := by
    have hh := chart_majorant (a := (71/16 : ℝ)) (rho := (18001/50000 : ℝ)) (alpha := (6028389655013/900050000000000 : ℝ)) (beta := (2391579433751/360020000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s4_pow2,s4_corner2a]) (by linarith only [s4_pow2,s4_corner2b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, true]] hX 2 (by
        change ((1 : ℝ)*pair X 2 0) ≤ (18001/50000 : ℝ)*((1 : ℝ)*pair X 2 2)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s3_2])
    change lpNorm p (pair X 2) ≤ ((1 : ℝ)*pair X 2 2)+(6028389655013/900050000000000 : ℝ)*((1 : ℝ)*pair X 2 0)+(2391579433751/360020000000000 : ℝ)*((1 : ℝ)*pair X 2 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have sp_s4_0 : ((-2423671459/10000000000 : ℝ)*X 0 0+(5454294617/10000000000 : ℝ)*X 0 1+(4708146053/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c311055_s4_s4_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_1 : ((1176551811/2500000000 : ℝ)*X 1 0+(-419931467/2500000000 : ℝ)*X 1 1+(6010238699/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c311055_s4_s4_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_2 : ((188321419/400000000 : ℝ)*X 2 0+(5452375247/10000000000 : ℝ)*X 2 1+(-2426224579/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c311055_s4_s4_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_6 : ((2886103223/5000000000 : ℝ)*X 0 0+(4058910571/10000000000 : ℝ)*X 0 1+(139056833/500000000 : ℝ)*X 0 2+(2886103223/5000000000 : ℝ)*X 1 0+(4058910571/10000000000 : ℝ)*X 1 1+(139056833/500000000 : ℝ)*X 1 2+(2886103223/5000000000 : ℝ)*X 2 0+(4058910571/10000000000 : ℝ)*X 2 1+(139056833/500000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c311055_s4_s4_6 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_7 : ((-468282821/2000000000 : ℝ)*X 0 0+(2596142199/5000000000 : ℝ)*X 0 1+(1260963327/2500000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c311055_s4_s4_7 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_8 : ((1169606389/2500000000 : ℝ)*X 1 0+(-351403807/2500000000 : ℝ)*X 1 1+(3110441951/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c311055_s4_s4_8 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_9 : ((2340126213/5000000000 : ℝ)*X 2 0+(573295471/1000000000 : ℝ)*X 2 1+(-8387959/40000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c311055_s4_s4_9 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_13 : ((1115811509/2000000000 : ℝ)*X 0 0+(291839343/625000000 : ℝ)*X 0 1+(288982919/1250000000 : ℝ)*X 0 2+(1115811509/2000000000 : ℝ)*X 1 0+(291839343/625000000 : ℝ)*X 1 1+(288982919/1250000000 : ℝ)*X 1 2+(1115811509/2000000000 : ℝ)*X 2 0+(291839343/625000000 : ℝ)*X 2 1+(288982919/1250000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c311055_s4_s4_13 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_14 : ((-411925319/2000000000 : ℝ)*X 0 0+(5377309159/10000000000 : ℝ)*X 0 1+(39676651/78125000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c311055_s4_s4_14 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_15 : ((22568211/50000000 : ℝ)*X 1 0+(-1637348889/10000000000 : ℝ)*X 1 1+(1554267889/2500000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c311055_s4_s4_15 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_16 : ((634818541/1250000000 : ℝ)*X 2 0+(5375390753/10000000000 : ℝ)*X 2 1+(-2062231121/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c311055_s4_s4_16 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_20 : ((6222359053/10000000000 : ℝ)*X 0 0+(3958510587/10000000000 : ℝ)*X 0 1+(2320583829/10000000000 : ℝ)*X 0 2+(6222359053/10000000000 : ℝ)*X 1 0+(3958510587/10000000000 : ℝ)*X 1 1+(2320583829/10000000000 : ℝ)*X 1 2+(6222359053/10000000000 : ℝ)*X 2 0+(3958510587/10000000000 : ℝ)*X 2 1+(2320583829/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c311055_s4_s4_20 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_21 : ((-104536473/500000000 : ℝ)*X 0 0+(5735933781/10000000000 : ℝ)*X 0 1+(2341035089/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c311055_s4_s4_21 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_22 : ((5045616879/10000000000 : ℝ)*X 1 0+(-70227779/500000000 : ℝ)*X 1 1+(5876610309/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c311055_s4_s4_22 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_23 : ((896894227/2000000000 : ℝ)*X 2 0+(5734014487/10000000000 : ℝ)*X 2 1+(-233654163/1000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c311055_s4_s4_23 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_27 : ((6293255549/10000000000 : ℝ)*X 0 0+(3426123349/10000000000 : ℝ)*X 0 1+(2819669291/10000000000 : ℝ)*X 0 2+(6293255549/10000000000 : ℝ)*X 1 0+(3426123349/10000000000 : ℝ)*X 1 1+(2819669291/10000000000 : ℝ)*X 1 2+(6293255549/10000000000 : ℝ)*X 2 0+(3426123349/10000000000 : ℝ)*X 2 1+(2819669291/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c311055_s4_s4_27 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have ratio_s4_0 : (0 : ℝ) ≤ ((21473/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(21473/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (44168450915598171/10000000000000000000000 : ℝ) := by norm_num
    linear_combination (249277240269/125000000000 : ℝ)*(base49) + (6622279647039/500000000000 : ℝ)*(major_s4_0) + (6622279647039/500000000000 : ℝ)*(major_s4_1) + (6622279647039/500000000000 : ℝ)*(major_s4_2) + (109388937/1000000000000 : ℝ)*(sp_s4_0) + (59486063/500000000000 : ℝ)*(sp_s4_2) + (63557223/1000000000000 : ℝ)*(sp_s4_6) + (18430120720189/1000000000000 : ℝ)*(sp_s4_7) + (4607504539757/250000000000 : ℝ)*(sp_s4_8) + (1151883592567/62500000000 : ℝ)*(sp_s4_9) + (8058786744623/1000000000000 : ℝ)*(sp_s4_13) + (36704899/1000000000000 : ℝ)*(sp_s4_14) + (248654997/1000000000000 : ℝ)*(sp_s4_15) + (2590207/250000000000 : ℝ)*(sp_s4_16) + (4029425150923/500000000000 : ℝ)*(f.failure) + (737210672561/40000000000 : ℝ)*(f.sum) + (2130879103653563253/32759119850000000000000000000000 : ℝ)*base63 + (64115340617/2250125000000000000000000 : ℝ)*base64 + (17497574998663/227481250000000000000000000 : ℝ)*base66 + (18357203491791/900050000000000000000000000 : ℝ)*base68 + (27578046704184237/443612143750000000000000000000 : ℝ)*base71 + (5594297503957/98575000000000000000000000 : ℝ)*base72 + (44808404303311/90992500000000000000000000 : ℝ)*base74 + (28417859552621/49287500000000000000000000 : ℝ)*base76 + (70156554895669303/287026742000000000000000000000 : ℝ)*base79 + (1/1000000000000 : ℝ)*base85 + (1699/12500000000000000 : ℝ)*base86 + (1699/12500000000000000 : ℝ)*base88 + (1699/12500000000000000 : ℝ)*base90 + hcertificate_margin
  have ratio_s4_1 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(5587/25000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(5587/25000 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (770859624906242630198012829279/64584604784275000000000000000000000 : ℝ) := by norm_num
    linear_combination (1853148635011/1000000000000 : ℝ)*(base49) + (291031/62500000000 : ℝ)*(base60) + (6381316147501/500000000000 : ℝ)*(major_s4_0) + (6381316147501/500000000000 : ℝ)*(major_s4_1) + (6381316147501/500000000000 : ℝ)*(major_s4_2) + (160716923/1000000000000 : ℝ)*(sp_s4_1) + (50044077/500000000000 : ℝ)*(sp_s4_2) + (14730171/125000000000 : ℝ)*(sp_s4_7) + (24489393/200000000000 : ℝ)*(sp_s4_8) + (554985255083/31250000000 : ℝ)*(sp_s4_14) + (2219920355017/125000000000 : ℝ)*(sp_s4_15) + (1775954591587/100000000000 : ℝ)*(sp_s4_16) + (7765489221973/1000000000000 : ℝ)*(sp_s4_20) + (62692723/500000000000 : ℝ)*(sp_s4_27) + (7765614607419/1000000000000 : ℝ)*(f.failure) + (17759646004023/1000000000000 : ℝ)*(f.sum) + (2568335923237035709/4094889981250000000000000000000 : ℝ)*base63 + (7248326728661/90005000000000000000000000 : ℝ)*base64 + (65167984173499/454962500000000000000000000 : ℝ)*base66 + (464711688503151/900050000000000000000000000 : ℝ)*base69 + (1167714991705790681/31940074350000000000000000000000 : ℝ)*base71 + (23977030865029/443587500000000000000000000 : ℝ)*base73 + (2697869296707/9099250000000000000000000 : ℝ)*base75 + (60130089447959/443587500000000000000000000 : ℝ)*base77 + (27336839101195393/6458101695000000000000000000000 : ℝ)*base79 + (1/1000000000000 : ℝ)*base81 + (1/1000000000000 : ℝ)*base83 + (1/1000000000000 : ℝ)*base85 + (25547/25000000000000000 : ℝ)*base86 + (25547/25000000000000000 : ℝ)*base88 + (25547/25000000000000000 : ℝ)*base90 + hcertificate_margin
  have ratio_s4_2 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(1357/6250 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(1357/6250 : ℝ)*X 1 2) := by
    have hcertificate_margin : (0 : ℝ) ≤ (2234369797727216624181878593051/387507628705650000000000000000000000 : ℝ) := by norm_num
    linear_combination (36567/500000000000 : ℝ)*(base39) + (1617813/500000000000 : ℝ)*(base40) + (1953097438847/1000000000000 : ℝ)*(base49) + (66933/15625000000 : ℝ)*(base59) + (6382449108727/500000000000 : ℝ)*(major_s4_0) + (6382449108727/500000000000 : ℝ)*(major_s4_1) + (6382449108727/500000000000 : ℝ)*(major_s4_2) + (35444653/1000000000000 : ℝ)*(sp_s4_0) + (77209869/1000000000000 : ℝ)*(sp_s4_2) + (125489337/1000000000000 : ℝ)*(sp_s4_20) + (17762765726407/1000000000000 : ℝ)*(sp_s4_21) + (888140058553/50000000000 : ℝ)*(sp_s4_22) + (17762723961191/1000000000000 : ℝ)*(sp_s4_23) + (7766867852507/1000000000000 : ℝ)*(sp_s4_27) + (1941748335461/250000000000 : ℝ)*(f.failure) + (888140058553/50000000000 : ℝ)*(f.sum) + (725716218018977471/8189779962500000000000000000000 : ℝ)*base63 + (2831394479553/180010000000000000000000000 : ℝ)*base64 + (75702249013649/227481250000000000000000000 : ℝ)*base66 + (11081988741091/450025000000000000000000000 : ℝ)*base69 + (2192506794998518141/15970037175000000000000000000000 : ℝ)*base71 + (131094696064381/221793750000000000000000000 : ℝ)*base72 + (13553769955279/363970000000000000000000000 : ℝ)*base75 + (200109895321187/1774350000000000000000000000 : ℝ)*base77 + (5477700817140091229/6458101695000000000000000000000 : ℝ)*base78 + (1393/6250000000000000 : ℝ)*base86 + (1393/6250000000000000 : ℝ)*base88 + (1393/6250000000000000 : ℝ)*base90 + hcertificate_margin
  exact ⟨ratio_s4_0,ratio_s4_1,ratio_s4_2⟩

end HlawkaSchatten.DiagonalCutoff4

theorem solution (p : ℝ) (hpa : (71/16 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (41087/25000 : ℝ) (89829/50000 : ℝ) (19517/25000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, true]])
    (hprev3 : (0 : ℝ) ≤ ((35487/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(35487/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(36397/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(36397/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(18001/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(18001/50000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((21473/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(21473/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(5587/25000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(5587/25000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(1357/6250 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(1357/6250 : ℝ)*X 1 2) := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c311055_s4 p hpa hpb X hX hprev3

#print axioms solution
