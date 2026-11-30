-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c305061_s5
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T20:31:38.311323+00:00
-- url     : https://prove2.me/submissions/61bafd4b-e1ba-4efa-ad16-7d119f19578e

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
theorem collision_support_c305061_s5_s5_0 (p : ℝ) (hpa : (133/32 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-397229977/2000000000 : ℝ)*x 0 + (2308697169/5000000000 : ℝ)*x 1 + (3030767539/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (397229977/2000000000 : ℝ)^67 ≤ (11961358200633/100000000000000 : ℝ)^51 := by
    have hnat : (397229977 : ℕ)^67*100000000000000^51 ≤ 11961358200633^51*2000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      397229977 2000000000 11961358200633 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2308697169/5000000000 : ℝ)^67 ≤ (36233454337677/100000000000000 : ℝ)^51 := by
    have hnat : (2308697169 : ℕ)^67*100000000000000^51 ≤ 36233454337677^51*5000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2308697169 5000000000 36233454337677 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3030767539/5000000000 : ℝ)^67 ≤ (6475648431721/12500000000000 : ℝ)^51 := by
    have hnat : (3030767539 : ℕ)^67*12500000000000^51 ≤ 6475648431721^51*5000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3030767539 5000000000 6475648431721 12500000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-397229977/2000000000 : ℝ), (2308697169/5000000000 : ℝ), (3030767539/5000000000 : ℝ)] ![(11961358200633/100000000000000 : ℝ), (36233454337677/100000000000000 : ℝ), (6475648431721/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-397229977/2000000000 : ℝ)|^67 ≤ (11961358200633/100000000000000 : ℝ)^51
        have hw : |(-397229977/2000000000 : ℝ)|=(397229977/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2308697169/5000000000 : ℝ)|^67 ≤ (36233454337677/100000000000000 : ℝ)^51
        have hw : |(2308697169/5000000000 : ℝ)|=(2308697169/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(3030767539/5000000000 : ℝ)|^67 ≤ (6475648431721/12500000000000 : ℝ)^51
        have hw : |(3030767539/5000000000 : ℝ)|=(3030767539/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c305061_s5_s5_1 (p : ℝ) (hpa : (133/32 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (952563413/2000000000 : ℝ)*x 0 + (-206647177/1000000000 : ℝ)*x 1 + (2934720261/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (952563413/2000000000 : ℝ)^67 ≤ (150959895591/400000000000 : ℝ)^51 := by
    have hnat : (952563413 : ℕ)^67*400000000000^51 ≤ 150959895591^51*2000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      952563413 2000000000 150959895591 400000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (206647177/1000000000 : ℝ)^67 ≤ (6300420168111/50000000000000 : ℝ)^51 := by
    have hnat : (206647177 : ℕ)^67*50000000000000^51 ≤ 6300420168111^51*1000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      206647177 1000000000 6300420168111 50000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2934720261/5000000000 : ℝ)^67 ≤ (49659185747151/100000000000000 : ℝ)^51 := by
    have hnat : (2934720261 : ℕ)^67*100000000000000^51 ≤ 49659185747151^51*5000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2934720261 5000000000 49659185747151 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(952563413/2000000000 : ℝ), (-206647177/1000000000 : ℝ), (2934720261/5000000000 : ℝ)] ![(150959895591/400000000000 : ℝ), (6300420168111/50000000000000 : ℝ), (49659185747151/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(952563413/2000000000 : ℝ)|^67 ≤ (150959895591/400000000000 : ℝ)^51
        have hw : |(952563413/2000000000 : ℝ)|=(952563413/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-206647177/1000000000 : ℝ)|^67 ≤ (6300420168111/50000000000000 : ℝ)^51
        have hw : |(-206647177/1000000000 : ℝ)|=(206647177/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2934720261/5000000000 : ℝ)|^67 ≤ (49659185747151/100000000000000 : ℝ)^51
        have hw : |(2934720261/5000000000 : ℝ)|=(2934720261/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c305061_s5_s5_2 (p : ℝ) (hpa : (133/32 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (4870161987/10000000000 : ℝ)*x 0 + (1620339213/2500000000 : ℝ)*x 1 + (-954751429/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4870161987/10000000000 : ℝ)^67 ≤ (19430671653459/50000000000000 : ℝ)^51 := by
    have hnat : (4870161987 : ℕ)^67*50000000000000^51 ≤ 19430671653459^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4870161987 10000000000 19430671653459 50000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1620339213/2500000000 : ℝ)^67 ≤ (56569291085983/100000000000000 : ℝ)^51 := by
    have hnat : (1620339213 : ℕ)^67*100000000000000^51 ≤ 56569291085983^51*2500000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1620339213 2500000000 56569291085983 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (954751429/10000000000 : ℝ)^67 ≤ (4569365588473/100000000000000 : ℝ)^51 := by
    have hnat : (954751429 : ℕ)^67*100000000000000^51 ≤ 4569365588473^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      954751429 10000000000 4569365588473 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4870161987/10000000000 : ℝ), (1620339213/2500000000 : ℝ), (-954751429/10000000000 : ℝ)] ![(19430671653459/50000000000000 : ℝ), (56569291085983/100000000000000 : ℝ), (4569365588473/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4870161987/10000000000 : ℝ)|^67 ≤ (19430671653459/50000000000000 : ℝ)^51
        have hw : |(4870161987/10000000000 : ℝ)|=(4870161987/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1620339213/2500000000 : ℝ)|^67 ≤ (56569291085983/100000000000000 : ℝ)^51
        have hw : |(1620339213/2500000000 : ℝ)|=(1620339213/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-954751429/10000000000 : ℝ)|^67 ≤ (4569365588473/100000000000000 : ℝ)^51
        have hw : |(-954751429/10000000000 : ℝ)|=(954751429/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c305061_s5_s5_6 (p : ℝ) (hpa : (133/32 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (3114070709/5000000000 : ℝ)*x 0 + (1493516339/5000000000 : ℝ)*x 1 + (893235023/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (3114070709/5000000000 : ℝ)^67 ≤ (26841913857027/50000000000000 : ℝ)^51 := by
    have hnat : (3114070709 : ℕ)^67*50000000000000^51 ≤ 26841913857027^51*5000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3114070709 5000000000 26841913857027 50000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1493516339/5000000000 : ℝ)^67 ≤ (10223024030757/50000000000000 : ℝ)^51 := by
    have hnat : (1493516339 : ℕ)^67*50000000000000^51 ≤ 10223024030757^51*5000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1493516339 5000000000 10223024030757 50000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (893235023/2500000000 : ℝ)^67 ≤ (1034804968173/4000000000000 : ℝ)^51 := by
    have hnat : (893235023 : ℕ)^67*4000000000000^51 ≤ 1034804968173^51*2500000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      893235023 2500000000 1034804968173 4000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(3114070709/5000000000 : ℝ), (1493516339/5000000000 : ℝ), (893235023/2500000000 : ℝ)] ![(26841913857027/50000000000000 : ℝ), (10223024030757/50000000000000 : ℝ), (1034804968173/4000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(3114070709/5000000000 : ℝ)|^67 ≤ (26841913857027/50000000000000 : ℝ)^51
        have hw : |(3114070709/5000000000 : ℝ)|=(3114070709/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1493516339/5000000000 : ℝ)|^67 ≤ (10223024030757/50000000000000 : ℝ)^51
        have hw : |(1493516339/5000000000 : ℝ)|=(1493516339/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(893235023/2500000000 : ℝ)|^67 ≤ (1034804968173/4000000000000 : ℝ)^51
        have hw : |(893235023/2500000000 : ℝ)|=(893235023/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c305061_s5_s5_7 (p : ℝ) (hpa : (133/32 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-912428017/5000000000 : ℝ)*x 0 + (3755613727/10000000000 : ℝ)*x 1 + (6922155217/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (912428017/5000000000 : ℝ)^67 ≤ (10701808879967/100000000000000 : ℝ)^51 := by
    have hnat : (912428017 : ℕ)^67*100000000000000^51 ≤ 10701808879967^51*5000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      912428017 5000000000 10701808879967 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3755613727/10000000000 : ℝ)^67 ≤ (27621514038451/100000000000000 : ℝ)^51 := by
    have hnat : (3755613727 : ℕ)^67*100000000000000^51 ≤ 27621514038451^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3755613727 10000000000 27621514038451 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (6922155217/10000000000 : ℝ)^67 ≤ (12335335413377/20000000000000 : ℝ)^51 := by
    have hnat : (6922155217 : ℕ)^67*20000000000000^51 ≤ 12335335413377^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6922155217 10000000000 12335335413377 20000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-912428017/5000000000 : ℝ), (3755613727/10000000000 : ℝ), (6922155217/10000000000 : ℝ)] ![(10701808879967/100000000000000 : ℝ), (27621514038451/100000000000000 : ℝ), (12335335413377/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-912428017/5000000000 : ℝ)|^67 ≤ (10701808879967/100000000000000 : ℝ)^51
        have hw : |(-912428017/5000000000 : ℝ)|=(912428017/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3755613727/10000000000 : ℝ)|^67 ≤ (27621514038451/100000000000000 : ℝ)^51
        have hw : |(3755613727/10000000000 : ℝ)|=(3755613727/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(6922155217/10000000000 : ℝ)|^67 ≤ (12335335413377/20000000000000 : ℝ)^51
        have hw : |(6922155217/10000000000 : ℝ)|=(6922155217/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c305061_s5_s5_8 (p : ℝ) (hpa : (133/32 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (4162994379/10000000000 : ℝ)*x 0 + (-342298837/2500000000 : ℝ)*x 1 + (137352849/200000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4162994379/10000000000 : ℝ)^67 ≤ (31623048215007/100000000000000 : ℝ)^51 := by
    have hnat : (4162994379 : ℕ)^67*100000000000000^51 ≤ 31623048215007^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4162994379 10000000000 31623048215007 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (342298837/2500000000 : ℝ)^67 ≤ (7337575853769/100000000000000 : ℝ)^51 := by
    have hnat : (342298837 : ℕ)^67*100000000000000^51 ≤ 7337575853769^51*2500000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      342298837 2500000000 7337575853769 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (137352849/200000000 : ℝ)^67 ≤ (30519687963223/50000000000000 : ℝ)^51 := by
    have hnat : (137352849 : ℕ)^67*50000000000000^51 ≤ 30519687963223^51*200000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      137352849 200000000 30519687963223 50000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4162994379/10000000000 : ℝ), (-342298837/2500000000 : ℝ), (137352849/200000000 : ℝ)] ![(31623048215007/100000000000000 : ℝ), (7337575853769/100000000000000 : ℝ), (30519687963223/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4162994379/10000000000 : ℝ)|^67 ≤ (31623048215007/100000000000000 : ℝ)^51
        have hw : |(4162994379/10000000000 : ℝ)|=(4162994379/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-342298837/2500000000 : ℝ)|^67 ≤ (7337575853769/100000000000000 : ℝ)^51
        have hw : |(-342298837/2500000000 : ℝ)|=(342298837/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(137352849/200000000 : ℝ)|^67 ≤ (30519687963223/50000000000000 : ℝ)^51
        have hw : |(137352849/200000000 : ℝ)|=(137352849/200000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c305061_s5_s5_9 (p : ℝ) (hpa : (133/32 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (4272310323/10000000000 : ℝ)*x 0 + (7380833959/10000000000 : ℝ)*x 1 + (-20434851/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4272310323/10000000000 : ℝ)^67 ≤ (1308736710729/4000000000000 : ℝ)^51 := by
    have hnat : (4272310323 : ℕ)^67*4000000000000^51 ≤ 1308736710729^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4272310323 10000000000 1308736710729 4000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (7380833959/10000000000 : ℝ)^67 ≤ (1677516332473/2500000000000 : ℝ)^51 := by
    have hnat : (7380833959 : ℕ)^67*2500000000000^51 ≤ 1677516332473^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      7380833959 10000000000 1677516332473 2500000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (20434851/2500000000 : ℝ)^67 ≤ (3618578521/2000000000000 : ℝ)^51 := by
    have hnat : (20434851 : ℕ)^67*2000000000000^51 ≤ 3618578521^51*2500000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      20434851 2500000000 3618578521 2000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4272310323/10000000000 : ℝ), (7380833959/10000000000 : ℝ), (-20434851/2500000000 : ℝ)] ![(1308736710729/4000000000000 : ℝ), (1677516332473/2500000000000 : ℝ), (3618578521/2000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4272310323/10000000000 : ℝ)|^67 ≤ (1308736710729/4000000000000 : ℝ)^51
        have hw : |(4272310323/10000000000 : ℝ)|=(4272310323/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(7380833959/10000000000 : ℝ)|^67 ≤ (1677516332473/2500000000000 : ℝ)^51
        have hw : |(7380833959/10000000000 : ℝ)|=(7380833959/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-20434851/2500000000 : ℝ)|^67 ≤ (3618578521/2000000000000 : ℝ)^51
        have hw : |(-20434851/2500000000 : ℝ)|=(20434851/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c305061_s5_s5_13 (p : ℝ) (hpa : (133/32 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (727637873/1250000000 : ℝ)*x 0 + (2420992333/5000000000 : ℝ)*x 1 + (101510479/500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (727637873/1250000000 : ℝ)^67 ≤ (24561305901907/50000000000000 : ℝ)^51 := by
    have hnat : (727637873 : ℕ)^67*50000000000000^51 ≤ 24561305901907^51*1250000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      727637873 1250000000 24561305901907 50000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2420992333/5000000000 : ℝ)^67 ≤ (4820779167549/12500000000000 : ℝ)^51 := by
    have hnat : (2420992333 : ℕ)^67*12500000000000^51 ≤ 4820779167549^51*5000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2420992333 5000000000 4820779167549 12500000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (101510479/500000000 : ℝ)^67 ≤ (1231115484193/10000000000000 : ℝ)^51 := by
    have hnat : (101510479 : ℕ)^67*10000000000000^51 ≤ 1231115484193^51*500000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      101510479 500000000 1231115484193 10000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(727637873/1250000000 : ℝ), (2420992333/5000000000 : ℝ), (101510479/500000000 : ℝ)] ![(24561305901907/50000000000000 : ℝ), (4820779167549/12500000000000 : ℝ), (1231115484193/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(727637873/1250000000 : ℝ)|^67 ≤ (24561305901907/50000000000000 : ℝ)^51
        have hw : |(727637873/1250000000 : ℝ)|=(727637873/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2420992333/5000000000 : ℝ)|^67 ≤ (4820779167549/12500000000000 : ℝ)^51
        have hw : |(2420992333/5000000000 : ℝ)|=(2420992333/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(101510479/500000000 : ℝ)|^67 ≤ (1231115484193/10000000000000 : ℝ)^51
        have hw : |(101510479/500000000 : ℝ)|=(101510479/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c305061_s5_s5_14 (p : ℝ) (hpa : (133/32 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-77081811/1000000000 : ℝ)*x 0 + (4498981833/10000000000 : ℝ)*x 1 + (6909859321/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (77081811/1000000000 : ℝ)^67 ≤ (862383345111/25000000000000 : ℝ)^51 := by
    have hnat : (77081811 : ℕ)^67*25000000000000^51 ≤ 862383345111^51*1000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      77081811 1000000000 862383345111 25000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4498981833/10000000000 : ℝ)^67 ≤ (17508838568803/50000000000000 : ℝ)^51 := by
    have hnat : (4498981833 : ℕ)^67*50000000000000^51 ≤ 17508838568803^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4498981833 10000000000 17508838568803 50000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (6909859321/10000000000 : ℝ)^67 ≤ (15383197367013/25000000000000 : ℝ)^51 := by
    have hnat : (6909859321 : ℕ)^67*25000000000000^51 ≤ 15383197367013^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6909859321 10000000000 15383197367013 25000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-77081811/1000000000 : ℝ), (4498981833/10000000000 : ℝ), (6909859321/10000000000 : ℝ)] ![(862383345111/25000000000000 : ℝ), (17508838568803/50000000000000 : ℝ), (15383197367013/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-77081811/1000000000 : ℝ)|^67 ≤ (862383345111/25000000000000 : ℝ)^51
        have hw : |(-77081811/1000000000 : ℝ)|=(77081811/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4498981833/10000000000 : ℝ)|^67 ≤ (17508838568803/50000000000000 : ℝ)^51
        have hw : |(4498981833/10000000000 : ℝ)|=(4498981833/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(6909859321/10000000000 : ℝ)|^67 ≤ (15383197367013/25000000000000 : ℝ)^51
        have hw : |(6909859321/10000000000 : ℝ)|=(6909859321/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c305061_s5_s5_15 (p : ℝ) (hpa : (133/32 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (2083805799/5000000000 : ℝ)*x 0 + (-172876979/1250000000 : ℝ)*x 1 + (1371069169/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2083805799/5000000000 : ℝ)^67 ≤ (15834566551613/50000000000000 : ℝ)^51 := by
    have hnat : (2083805799 : ℕ)^67*50000000000000^51 ≤ 15834566551613^51*5000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2083805799 5000000000 15834566551613 50000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (172876979/1250000000 : ℝ)^67 ≤ (1858757514917/25000000000000 : ℝ)^51 := by
    have hnat : (172876979 : ℕ)^67*25000000000000^51 ≤ 1858757514917^51*1250000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      172876979 1250000000 1858757514917 25000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1371069169/2000000000 : ℝ)^67 ≤ (60895836828627/100000000000000 : ℝ)^51 := by
    have hnat : (1371069169 : ℕ)^67*100000000000000^51 ≤ 60895836828627^51*2000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1371069169 2000000000 60895836828627 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2083805799/5000000000 : ℝ), (-172876979/1250000000 : ℝ), (1371069169/2000000000 : ℝ)] ![(15834566551613/50000000000000 : ℝ), (1858757514917/25000000000000 : ℝ), (60895836828627/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2083805799/5000000000 : ℝ)|^67 ≤ (15834566551613/50000000000000 : ℝ)^51
        have hw : |(2083805799/5000000000 : ℝ)|=(2083805799/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-172876979/1250000000 : ℝ)|^67 ≤ (1858757514917/25000000000000 : ℝ)^51
        have hw : |(-172876979/1250000000 : ℝ)|=(172876979/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1371069169/2000000000 : ℝ)|^67 ≤ (60895836828627/100000000000000 : ℝ)^51
        have hw : |(1371069169/2000000000 : ℝ)|=(1371069169/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c305061_s5_s5_16 (p : ℝ) (hpa : (133/32 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (1552818063/2500000000 : ℝ)*x 0 + (1112751171/2000000000 : ℝ)*x 1 + (-47017791/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1552818063/2500000000 : ℝ)^67 ≤ (53492886985531/100000000000000 : ℝ)^51 := by
    have hnat : (1552818063 : ℕ)^67*100000000000000^51 ≤ 53492886985531^51*2500000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1552818063 2500000000 53492886985531 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1112751171/2000000000 : ℝ)^67 ≤ (23144805730383/50000000000000 : ℝ)^51 := by
    have hnat : (1112751171 : ℕ)^67*50000000000000^51 ≤ 23144805730383^51*2000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1112751171 2000000000 23144805730383 50000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (47017791/5000000000 : ℝ)^67 ≤ (108750766937/50000000000000 : ℝ)^51 := by
    have hnat : (47017791 : ℕ)^67*50000000000000^51 ≤ 108750766937^51*5000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      47017791 5000000000 108750766937 50000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1552818063/2500000000 : ℝ), (1112751171/2000000000 : ℝ), (-47017791/5000000000 : ℝ)] ![(53492886985531/100000000000000 : ℝ), (23144805730383/50000000000000 : ℝ), (108750766937/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1552818063/2500000000 : ℝ)|^67 ≤ (53492886985531/100000000000000 : ℝ)^51
        have hw : |(1552818063/2500000000 : ℝ)|=(1552818063/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1112751171/2000000000 : ℝ)|^67 ≤ (23144805730383/50000000000000 : ℝ)^51
        have hw : |(1112751171/2000000000 : ℝ)|=(1112751171/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-47017791/5000000000 : ℝ)|^67 ≤ (108750766937/50000000000000 : ℝ)^51
        have hw : |(-47017791/5000000000 : ℝ)|=(47017791/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c305061_s5_s5_20 (p : ℝ) (hpa : (133/32 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (7633269711/10000000000 : ℝ)*x 0 + (1318341577/5000000000 : ℝ)*x 1 + (2055521333/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (7633269711/10000000000 : ℝ)^67 ≤ (35065815234569/50000000000000 : ℝ)^51 := by
    have hnat : (7633269711 : ℕ)^67*50000000000000^51 ≤ 35065815234569^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      7633269711 10000000000 35065815234569 50000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1318341577/5000000000 : ℝ)^67 ≤ (17355177680199/100000000000000 : ℝ)^51 := by
    have hnat : (1318341577 : ℕ)^67*100000000000000^51 ≤ 17355177680199^51*5000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1318341577 5000000000 17355177680199 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2055521333/10000000000 : ℝ)^67 ≤ (3128297957377/25000000000000 : ℝ)^51 := by
    have hnat : (2055521333 : ℕ)^67*25000000000000^51 ≤ 3128297957377^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2055521333 10000000000 3128297957377 25000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(7633269711/10000000000 : ℝ), (1318341577/5000000000 : ℝ), (2055521333/10000000000 : ℝ)] ![(35065815234569/50000000000000 : ℝ), (17355177680199/100000000000000 : ℝ), (3128297957377/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(7633269711/10000000000 : ℝ)|^67 ≤ (35065815234569/50000000000000 : ℝ)^51
        have hw : |(7633269711/10000000000 : ℝ)|=(7633269711/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1318341577/5000000000 : ℝ)|^67 ≤ (17355177680199/100000000000000 : ℝ)^51
        have hw : |(1318341577/5000000000 : ℝ)|=(1318341577/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2055521333/10000000000 : ℝ)|^67 ≤ (3128297957377/25000000000000 : ℝ)^51
        have hw : |(2055521333/10000000000 : ℝ)|=(2055521333/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c305061_s5_s5_21 (p : ℝ) (hpa : (133/32 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-170546461/2500000000 : ℝ)*x 0 + (1145515053/2000000000 : ℝ)*x 1 + (58076493/100000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (170546461/2500000000 : ℝ)^67 ≤ (45907990499/1562500000000 : ℝ)^51 := by
    have hnat : (170546461 : ℕ)^67*1562500000000^51 ≤ 45907990499^51*2500000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      170546461 2500000000 45907990499 1562500000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1145515053/2000000000 : ℝ)^67 ≤ (12022093067299/25000000000000 : ℝ)^51 := by
    have hnat : (1145515053 : ℕ)^67*25000000000000^51 ≤ 12022093067299^51*2000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1145515053 2000000000 12022093067299 25000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (58076493/100000000 : ℝ)^67 ≤ (48973516331367/100000000000000 : ℝ)^51 := by
    have hnat : (58076493 : ℕ)^67*100000000000000^51 ≤ 48973516331367^51*100000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      58076493 100000000 48973516331367 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-170546461/2500000000 : ℝ), (1145515053/2000000000 : ℝ), (58076493/100000000 : ℝ)] ![(45907990499/1562500000000 : ℝ), (12022093067299/25000000000000 : ℝ), (48973516331367/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-170546461/2500000000 : ℝ)|^67 ≤ (45907990499/1562500000000 : ℝ)^51
        have hw : |(-170546461/2500000000 : ℝ)|=(170546461/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1145515053/2000000000 : ℝ)|^67 ≤ (12022093067299/25000000000000 : ℝ)^51
        have hw : |(1145515053/2000000000 : ℝ)|=(1145515053/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(58076493/100000000 : ℝ)|^67 ≤ (48973516331367/100000000000000 : ℝ)^51
        have hw : |(58076493/100000000 : ℝ)|=(58076493/100000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c305061_s5_s5_22 (p : ℝ) (hpa : (133/32 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (61905901/100000000 : ℝ)*x 0 + (-380013777/5000000000 : ℝ)*x 1 + (5293154163/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (61905901/100000000 : ℝ)^67 ≤ (53259009319293/100000000000000 : ℝ)^51 := by
    have hnat : (61905901 : ℕ)^67*100000000000000^51 ≤ 53259009319293^51*100000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      61905901 100000000 53259009319293 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (380013777/5000000000 : ℝ)^67 ≤ (3386234052533/100000000000000 : ℝ)^51 := by
    have hnat : (380013777 : ℕ)^67*100000000000000^51 ≤ 3386234052533^51*5000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      380013777 5000000000 3386234052533 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5293154163/10000000000 : ℝ)^67 ≤ (43354756618593/100000000000000 : ℝ)^51 := by
    have hnat : (5293154163 : ℕ)^67*100000000000000^51 ≤ 43354756618593^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5293154163 10000000000 43354756618593 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(61905901/100000000 : ℝ), (-380013777/5000000000 : ℝ), (5293154163/10000000000 : ℝ)] ![(53259009319293/100000000000000 : ℝ), (3386234052533/100000000000000 : ℝ), (43354756618593/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(61905901/100000000 : ℝ)|^67 ≤ (53259009319293/100000000000000 : ℝ)^51
        have hw : |(61905901/100000000 : ℝ)|=(61905901/100000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-380013777/5000000000 : ℝ)|^67 ≤ (3386234052533/100000000000000 : ℝ)^51
        have hw : |(-380013777/5000000000 : ℝ)|=(380013777/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5293154163/10000000000 : ℝ)|^67 ≤ (43354756618593/100000000000000 : ℝ)^51
        have hw : |(5293154163/10000000000 : ℝ)|=(5293154163/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c305061_s5_s5_23 (p : ℝ) (hpa : (133/32 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (4058729003/10000000000 : ℝ)*x 0 + (7394251099/10000000000 : ℝ)*x 1 + (-538307561/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4058729003/10000000000 : ℝ)^67 ≤ (14934891801/48828125000 : ℝ)^51 := by
    have hnat : (4058729003 : ℕ)^67*48828125000^51 ≤ 14934891801^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4058729003 10000000000 14934891801 48828125000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (7394251099/10000000000 : ℝ)^67 ≤ (13452188898391/20000000000000 : ℝ)^51 := by
    have hnat : (7394251099 : ℕ)^67*20000000000000^51 ≤ 13452188898391^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      7394251099 10000000000 13452188898391 20000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (538307561/10000000000 : ℝ)^67 ≤ (1076198542401/50000000000000 : ℝ)^51 := by
    have hnat : (538307561 : ℕ)^67*50000000000000^51 ≤ 1076198542401^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      538307561 10000000000 1076198542401 50000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4058729003/10000000000 : ℝ), (7394251099/10000000000 : ℝ), (-538307561/10000000000 : ℝ)] ![(14934891801/48828125000 : ℝ), (13452188898391/20000000000000 : ℝ), (1076198542401/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4058729003/10000000000 : ℝ)|^67 ≤ (14934891801/48828125000 : ℝ)^51
        have hw : |(4058729003/10000000000 : ℝ)|=(4058729003/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(7394251099/10000000000 : ℝ)|^67 ≤ (13452188898391/20000000000000 : ℝ)^51
        have hw : |(7394251099/10000000000 : ℝ)|=(7394251099/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-538307561/10000000000 : ℝ)|^67 ≤ (1076198542401/50000000000000 : ℝ)^51
        have hw : |(-538307561/10000000000 : ℝ)|=(538307561/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c305061_s5_s5_27 (p : ℝ) (hpa : (133/32 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (4041221837/5000000000 : ℝ)*x 0 + (1607177/8000000 : ℝ)*x 1 + (2023182589/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4041221837/5000000000 : ℝ)^67 ≤ (75602554651489/100000000000000 : ℝ)^51 := by
    have hnat : (4041221837 : ℕ)^67*100000000000000^51 ≤ 75602554651489^51*5000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4041221837 5000000000 75602554651489 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1607177/8000000 : ℝ)^67 ≤ (6071119973223/50000000000000 : ℝ)^51 := by
    have hnat : (1607177 : ℕ)^67*50000000000000^51 ≤ 6071119973223^51*8000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1607177 8000000 6071119973223 50000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2023182589/10000000000 : ℝ)^67 ≤ (1225520538187/10000000000000 : ℝ)^51 := by
    have hnat : (2023182589 : ℕ)^67*10000000000000^51 ≤ 1225520538187^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2023182589 10000000000 1225520538187 10000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4041221837/5000000000 : ℝ), (1607177/8000000 : ℝ), (2023182589/10000000000 : ℝ)] ![(75602554651489/100000000000000 : ℝ), (6071119973223/50000000000000 : ℝ), (1225520538187/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4041221837/5000000000 : ℝ)|^67 ≤ (75602554651489/100000000000000 : ℝ)^51
        have hw : |(4041221837/5000000000 : ℝ)|=(4041221837/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1607177/8000000 : ℝ)|^67 ≤ (6071119973223/50000000000000 : ℝ)^51
        have hw : |(1607177/8000000 : ℝ)|=(1607177/8000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2023182589/10000000000 : ℝ)|^67 ≤ (1225520538187/10000000000000 : ℝ)^51
        have hw : |(2023182589/10000000000 : ℝ)|=(2023182589/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_c305061_s5 (p : ℝ) (hpa : (133/32 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (4779/3125 : ℝ) (93447/50000 : ℝ) (76771/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, false, true]])
    (hprev4 : (0 : ℝ) ≤ ((67441/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(67441/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(7093/10000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(7093/10000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(32867/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(32867/50000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((48549/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(48549/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(3443/6250 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(3443/6250 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(24941/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(24941/50000 : ℝ)*X 1 2) := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : RawLinearData _ _ X N P T := raw_linear_data (by linarith : (1 : ℝ) ≤ p) X hX.raw
  have bounds := raw_linear_data_bounds f (by norm_num)
  have main0 : (76771/100000 : ℝ)*P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.main 0
    change (76771/100000 : ℝ)*P 0 ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order0 : 0 ≤ ((1 : ℝ)*(X 1 2+X 2 2)) ∧ ((1 : ℝ)*(X 1 2+X 2 2)) ≤ ((1 : ℝ)*(X 1 1+X 2 1)) ∧ ((1 : ℝ)*(X 1 1+X 2 1)) ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.ordered 0
    change 0 ≤ ((1 : ℝ)*pair X 0 2) ∧ ((1 : ℝ)*pair X 0 2) ≤ ((1 : ℝ)*pair X 0 1) ∧ ((1 : ℝ)*pair X 0 1) ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main1 : (76771/100000 : ℝ)*P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.main 1
    change (76771/100000 : ℝ)*P 1 ≤ ((1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order1 : 0 ≤ ((1 : ℝ)*(X 0 2+X 2 2)) ∧ ((1 : ℝ)*(X 0 2+X 2 2)) ≤ ((1 : ℝ)*(X 0 0+X 2 0)) ∧ ((1 : ℝ)*(X 0 0+X 2 0)) ≤ ((1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.ordered 1
    change 0 ≤ ((1 : ℝ)*pair X 1 2) ∧ ((1 : ℝ)*pair X 1 2) ≤ ((1 : ℝ)*pair X 1 0) ∧ ((1 : ℝ)*pair X 1 0) ≤ ((1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main2 : (76771/100000 : ℝ)*P 2 ≤ ((1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.main 2
    change (76771/100000 : ℝ)*P 2 ≤ ((1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order2 : 0 ≤ ((-1 : ℝ)*(X 0 1+X 1 1)) ∧ ((-1 : ℝ)*(X 0 1+X 1 1)) ≤ ((1 : ℝ)*(X 0 0+X 1 0)) ∧ ((1 : ℝ)*(X 0 0+X 1 0)) ≤ ((1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.ordered 2
    change 0 ≤ ((-1 : ℝ)*pair X 2 1) ∧ ((-1 : ℝ)*pair X 2 1) ≤ ((1 : ℝ)*pair X 2 0) ∧ ((1 : ℝ)*pair X 2 0) ≤ ((1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have base11 : ((1 : ℝ)*X 0 1+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    linarith only [(f.coord 0 1).2]
  have base13 : ((1 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    linarith only [(f.coord 0 2).2]
  have base15 : ((1 : ℝ)*X 1 0+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    linarith only [(f.coord 1 0).2]
  have base19 : ((1 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    linarith only [(f.coord 1 2).2]
  have base39 : ((-1 : ℝ)*X 1 2+(-1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order0.1]
  have base40 : ((-1 : ℝ)*X 1 1+(1 : ℝ)*X 1 2+(-1 : ℝ)*X 2 1+(1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order0.2.1]
  have base50 : ((-1 : ℝ)*X 0 0+(1 : ℝ)*X 0 2+(-1 : ℝ)*X 2 0+(1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order1.2.1]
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
  rcases hprev4 with ⟨ratio_s4_0,ratio_s4_1,ratio_s4_2⟩
  have s5_pow0 : (67441/100000 : ℝ) ^ (133/32 : ℝ) ≤ (4863012534986783637/25000000000000000000 : ℝ) := by
    have hpowers : (67441/100000 : ℝ)^133 ≤ (4863012534986783637/25000000000000000000 : ℝ)^32 := by
      have hnat : (67441 : ℕ)^133*25000000000000000000^32 ≤ 4863012534986783637^32*100000^133 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        67441 100000 4863012534986783637 25000000000000000000 133 32 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (67441/100000 : ℝ)) (X := (4863012534986783637/25000000000000000000 : ℝ)) (by norm_num) (by norm_num) 133 32 (by norm_num) hpowers
    exact h
  have s5_corner0a : (29863012534986783637/25000000000000000000 : ℝ) ≤ (2087386612595339/2000000000000000 : ℝ) ^ (133/32 : ℝ) := by
    have hpowers : (29863012534986783637/25000000000000000000 : ℝ)^32 ≤ (2087386612595339/2000000000000000 : ℝ)^133 := by
      have hnat : (29863012534986783637 : ℕ)^32*2000000000000000^133 ≤ 2087386612595339^133*25000000000000000000^32 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        29863012534986783637 25000000000000000000 2087386612595339 2000000000000000 32 133 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2087386612595339/2000000000000000 : ℝ)) (X := (29863012534986783637/25000000000000000000 : ℝ)) (by norm_num) 133 32 (by norm_num) hpowers
    exact h
  have s5_corner0b : (17363012534986783637/12500000000000000000 : ℝ) ≤ (10822745834615989/10000000000000000 : ℝ) ^ (133/32 : ℝ) := by
    have hpowers : (17363012534986783637/12500000000000000000 : ℝ)^32 ≤ (10822745834615989/10000000000000000 : ℝ)^133 := by
      have hnat : (17363012534986783637 : ℕ)^32*10000000000000000^133 ≤ 10822745834615989^133*12500000000000000000^32 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        17363012534986783637 12500000000000000000 10822745834615989 10000000000000000 32 133 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10822745834615989/10000000000000000 : ℝ)) (X := (17363012534986783637/12500000000000000000 : ℝ)) (by norm_num) 133 32 (by norm_num) hpowers
    exact h
  have major_s5_0 : P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0))+(87386612595339/1348820000000000 : ℝ)*((1 : ℝ)*(X 1 1+X 2 1))+(192906385819647/3372050000000000 : ℝ)*((1 : ℝ)*(X 1 2+X 2 2)) := by
    have hh := chart_majorant (a := (133/32 : ℝ)) (rho := (67441/100000 : ℝ)) (alpha := (87386612595339/1348820000000000 : ℝ)) (beta := (192906385819647/3372050000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s5_pow0,s5_corner0a]) (by linarith only [s5_pow0,s5_corner0b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, false, true]] hX 0 (by
        change ((1 : ℝ)*pair X 0 1) ≤ (67441/100000 : ℝ)*((1 : ℝ)*pair X 0 0)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s4_0])
    change lpNorm p (pair X 0) ≤ ((1 : ℝ)*pair X 0 0)+(87386612595339/1348820000000000 : ℝ)*((1 : ℝ)*pair X 0 1)+(192906385819647/3372050000000000 : ℝ)*((1 : ℝ)*pair X 0 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s5_pow1 : (7093/10000 : ℝ) ^ (133/32 : ℝ) ≤ (11994496580194255567/50000000000000000000 : ℝ) := by
    have hpowers : (7093/10000 : ℝ)^133 ≤ (11994496580194255567/50000000000000000000 : ℝ)^32 := by
      have hnat : (7093 : ℕ)^133*50000000000000000000^32 ≤ 11994496580194255567^32*10000^133 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        7093 10000 11994496580194255567 50000000000000000000 133 32 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (7093/10000 : ℝ)) (X := (11994496580194255567/50000000000000000000 : ℝ)) (by norm_num) (by norm_num) 133 32 (by norm_num) hpowers
    exact h
  have s5_corner1a : (61994496580194255567/50000000000000000000 : ℝ) ≤ (5265481929394897/5000000000000000 : ℝ) ^ (133/32 : ℝ) := by
    have hpowers : (61994496580194255567/50000000000000000000 : ℝ)^32 ≤ (5265481929394897/5000000000000000 : ℝ)^133 := by
      have hnat : (61994496580194255567 : ℕ)^32*5000000000000000^133 ≤ 5265481929394897^133*50000000000000000000^32 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        61994496580194255567 50000000000000000000 5265481929394897 5000000000000000 32 133 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5265481929394897/5000000000000000 : ℝ)) (X := (61994496580194255567/50000000000000000000 : ℝ)) (by norm_num) 133 32 (by norm_num) hpowers
    exact h
  have s5_corner1b : (36994496580194255567/25000000000000000000 : ℝ) ≤ (5494392563777833/5000000000000000 : ℝ) ^ (133/32 : ℝ) := by
    have hpowers : (36994496580194255567/25000000000000000000 : ℝ)^32 ≤ (5494392563777833/5000000000000000 : ℝ)^133 := by
      have hnat : (36994496580194255567 : ℕ)^32*5000000000000000^133 ≤ 5494392563777833^133*25000000000000000000^32 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        36994496580194255567 25000000000000000000 5494392563777833 5000000000000000 32 133 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5494392563777833/5000000000000000 : ℝ)) (X := (36994496580194255567/25000000000000000000 : ℝ)) (by norm_num) 133 32 (by norm_num) hpowers
    exact h
  have major_s5_1 : P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1))+(265481929394897/3546500000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 2 0))+(28613829297867/443312500000000 : ℝ)*((1 : ℝ)*(X 0 2+X 2 2)) := by
    have hh := chart_majorant (a := (133/32 : ℝ)) (rho := (7093/10000 : ℝ)) (alpha := (265481929394897/3546500000000000 : ℝ)) (beta := (28613829297867/443312500000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s5_pow1,s5_corner1a]) (by linarith only [s5_pow1,s5_corner1b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, false, true]] hX 1 (by
        change ((1 : ℝ)*pair X 1 0) ≤ (7093/10000 : ℝ)*((1 : ℝ)*pair X 1 1)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s4_1])
    change lpNorm p (pair X 1) ≤ ((1 : ℝ)*pair X 1 1)+(265481929394897/3546500000000000 : ℝ)*((1 : ℝ)*pair X 1 0)+(28613829297867/443312500000000 : ℝ)*((1 : ℝ)*pair X 1 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s5_pow2 : (32867/50000 : ℝ) ^ (133/32 : ℝ) ≤ (17485978450716142027/100000000000000000000 : ℝ) := by
    have hpowers : (32867/50000 : ℝ)^133 ≤ (17485978450716142027/100000000000000000000 : ℝ)^32 := by
      have hnat : (32867 : ℕ)^133*100000000000000000000^32 ≤ 17485978450716142027^32*50000^133 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        32867 50000 17485978450716142027 100000000000000000000 133 32 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (32867/50000 : ℝ)) (X := (17485978450716142027/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 133 32 (by norm_num) hpowers
    exact h
  have s5_corner2a : (117485978450716142027/100000000000000000000 : ℝ) ≤ (1039534114093069/1000000000000000 : ℝ) ^ (133/32 : ℝ) := by
    have hpowers : (117485978450716142027/100000000000000000000 : ℝ)^32 ≤ (1039534114093069/1000000000000000 : ℝ)^133 := by
      have hnat : (117485978450716142027 : ℕ)^32*1000000000000000^133 ≤ 1039534114093069^133*100000000000000000000^32 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        117485978450716142027 100000000000000000000 1039534114093069 1000000000000000 32 133 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (1039534114093069/1000000000000000 : ℝ)) (X := (117485978450716142027/100000000000000000000 : ℝ)) (by norm_num) 133 32 (by norm_num) hpowers
    exact h
  have s5_corner2b : (67485978450716142027/50000000000000000000 : ℝ) ≤ (5374113037538813/5000000000000000 : ℝ) ^ (133/32 : ℝ) := by
    have hpowers : (67485978450716142027/50000000000000000000 : ℝ)^32 ≤ (5374113037538813/5000000000000000 : ℝ)^133 := by
      have hnat : (67485978450716142027 : ℕ)^32*5000000000000000^133 ≤ 5374113037538813^133*50000000000000000000^32 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        67485978450716142027 50000000000000000000 5374113037538813 5000000000000000 32 133 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5374113037538813/5000000000000000 : ℝ)) (X := (67485978450716142027/50000000000000000000 : ℝ)) (by norm_num) 133 32 (by norm_num) hpowers
    exact h
  have major_s5_2 : P 2 ≤ ((1 : ℝ)*(X 0 2+X 1 2))+(39534114093069/657340000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 1 0))+(44110616768367/821675000000000 : ℝ)*((-1 : ℝ)*(X 0 1+X 1 1)) := by
    have hh := chart_majorant (a := (133/32 : ℝ)) (rho := (32867/50000 : ℝ)) (alpha := (39534114093069/657340000000000 : ℝ)) (beta := (44110616768367/821675000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s5_pow2,s5_corner2a]) (by linarith only [s5_pow2,s5_corner2b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, false, true]] hX 2 (by
        change ((1 : ℝ)*pair X 2 0) ≤ (32867/50000 : ℝ)*((1 : ℝ)*pair X 2 2)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s4_2])
    change lpNorm p (pair X 2) ≤ ((1 : ℝ)*pair X 2 2)+(39534114093069/657340000000000 : ℝ)*((1 : ℝ)*pair X 2 0)+(44110616768367/821675000000000 : ℝ)*((-1 : ℝ)*pair X 2 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have sp_s5_0 : ((-397229977/2000000000 : ℝ)*X 0 0+(2308697169/5000000000 : ℝ)*X 0 1+(3030767539/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c305061_s5_s5_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s5_1 : ((952563413/2000000000 : ℝ)*X 1 0+(-206647177/1000000000 : ℝ)*X 1 1+(2934720261/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c305061_s5_s5_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s5_2 : ((4870161987/10000000000 : ℝ)*X 2 0+(1620339213/2500000000 : ℝ)*X 2 1+(-954751429/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c305061_s5_s5_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s5_6 : ((3114070709/5000000000 : ℝ)*X 0 0+(1493516339/5000000000 : ℝ)*X 0 1+(893235023/2500000000 : ℝ)*X 0 2+(3114070709/5000000000 : ℝ)*X 1 0+(1493516339/5000000000 : ℝ)*X 1 1+(893235023/2500000000 : ℝ)*X 1 2+(3114070709/5000000000 : ℝ)*X 2 0+(1493516339/5000000000 : ℝ)*X 2 1+(893235023/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c305061_s5_s5_6 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s5_7 : ((-912428017/5000000000 : ℝ)*X 0 0+(3755613727/10000000000 : ℝ)*X 0 1+(6922155217/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c305061_s5_s5_7 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s5_8 : ((4162994379/10000000000 : ℝ)*X 1 0+(-342298837/2500000000 : ℝ)*X 1 1+(137352849/200000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c305061_s5_s5_8 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s5_9 : ((4272310323/10000000000 : ℝ)*X 2 0+(7380833959/10000000000 : ℝ)*X 2 1+(-20434851/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c305061_s5_s5_9 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s5_13 : ((727637873/1250000000 : ℝ)*X 0 0+(2420992333/5000000000 : ℝ)*X 0 1+(101510479/500000000 : ℝ)*X 0 2+(727637873/1250000000 : ℝ)*X 1 0+(2420992333/5000000000 : ℝ)*X 1 1+(101510479/500000000 : ℝ)*X 1 2+(727637873/1250000000 : ℝ)*X 2 0+(2420992333/5000000000 : ℝ)*X 2 1+(101510479/500000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c305061_s5_s5_13 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s5_14 : ((-77081811/1000000000 : ℝ)*X 0 0+(4498981833/10000000000 : ℝ)*X 0 1+(6909859321/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c305061_s5_s5_14 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s5_15 : ((2083805799/5000000000 : ℝ)*X 1 0+(-172876979/1250000000 : ℝ)*X 1 1+(1371069169/2000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c305061_s5_s5_15 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s5_16 : ((1552818063/2500000000 : ℝ)*X 2 0+(1112751171/2000000000 : ℝ)*X 2 1+(-47017791/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c305061_s5_s5_16 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s5_20 : ((7633269711/10000000000 : ℝ)*X 0 0+(1318341577/5000000000 : ℝ)*X 0 1+(2055521333/10000000000 : ℝ)*X 0 2+(7633269711/10000000000 : ℝ)*X 1 0+(1318341577/5000000000 : ℝ)*X 1 1+(2055521333/10000000000 : ℝ)*X 1 2+(7633269711/10000000000 : ℝ)*X 2 0+(1318341577/5000000000 : ℝ)*X 2 1+(2055521333/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c305061_s5_s5_20 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s5_21 : ((-170546461/2500000000 : ℝ)*X 0 0+(1145515053/2000000000 : ℝ)*X 0 1+(58076493/100000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c305061_s5_s5_21 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s5_22 : ((61905901/100000000 : ℝ)*X 1 0+(-380013777/5000000000 : ℝ)*X 1 1+(5293154163/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c305061_s5_s5_22 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s5_23 : ((4058729003/10000000000 : ℝ)*X 2 0+(7394251099/10000000000 : ℝ)*X 2 1+(-538307561/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c305061_s5_s5_23 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s5_27 : ((4041221837/5000000000 : ℝ)*X 0 0+(1607177/8000000 : ℝ)*X 0 1+(2023182589/10000000000 : ℝ)*X 0 2+(4041221837/5000000000 : ℝ)*X 1 0+(1607177/8000000 : ℝ)*X 1 1+(2023182589/10000000000 : ℝ)*X 1 2+(4041221837/5000000000 : ℝ)*X 2 0+(1607177/8000000 : ℝ)*X 2 1+(2023182589/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c305061_s5_s5_27 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have ratio_s5_0 : (0 : ℝ) ≤ ((48549/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(48549/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (317250896599041014057440653/29140703875000000000000000000000 : ℝ) := by norm_num
    linear_combination (7021289/500000000000 : ℝ)*(base19) + (3625247/1000000000000 : ℝ)*(base50) + (253002784429/500000000000 : ℝ)*(base59) + (2037799374697/500000000000 : ℝ)*(major_s5_0) + (2037799374697/500000000000 : ℝ)*(major_s5_1) + (2037799374697/500000000000 : ℝ)*(major_s5_2) + (12231821/1000000000000 : ℝ)*(sp_s5_0) + (548610541371/100000000000 : ℝ)*(sp_s5_7) + (5484257580947/1000000000000 : ℝ)*(sp_s5_8) + (342879170533/62500000000 : ℝ)*(sp_s5_9) + (2665044170717/1000000000000 : ℝ)*(sp_s5_13) + (16026791/500000000000 : ℝ)*(sp_s5_14) + (1878075587/1000000000000 : ℝ)*(sp_s5_15) + (16594117/200000000000 : ℝ)*(sp_s5_23) + (2665044170717/1000000000000 : ℝ)*(f.failure) + (685768712389/125000000000 : ℝ)*(f.sum) + (11017269776599815603/58281407750000000000000000000000 : ℝ)*base63 + (827300578423/12838671875000000000000000 : ℝ)*base65 + (362544893608179/886625000000000000000000000 : ℝ)*base66 + (22935822342051/82167500000000000000000000 : ℝ)*base69 + (3992586537848949599/110829167350000000000000000000000 : ℝ)*base71 + (1690258991838793/3372050000000000000000000000 : ℝ)*base73 + (78721248411717/886625000000000000000000000 : ℝ)*base75 + (94440870651833/337205000000000000000000000 : ℝ)*base76 + (24096650627261634233/119589753250000000000000000000000 : ℝ)*base78 + (1/1000000000000 : ℝ)*base81 + (1/1000000000000 : ℝ)*base85 + (293/3125000000000000 : ℝ)*base87 + (293/3125000000000000 : ℝ)*base89 + (293/3125000000000000 : ℝ)*base91 + hcertificate_margin
  have ratio_s5_1 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(3443/6250 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(3443/6250 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (396509842465011928883993254917/89330827728812500000000000000000000 : ℝ) := by norm_num
    linear_combination (877213/1000000000000 : ℝ)*(base13) + (752529/1000000000000 : ℝ)*(base39) + (19093495671/200000000000 : ℝ)*(base59) + (1920257167873/500000000000 : ℝ)*(major_s5_0) + (1920257167873/500000000000 : ℝ)*(major_s5_1) + (1920257167873/500000000000 : ℝ)*(major_s5_2) + (3006579/500000000000 : ℝ)*(sp_s5_6) + (10053251/1000000000000 : ℝ)*(sp_s5_7) + (404492709/500000000000 : ℝ)*(sp_s5_8) + (2584847187103/500000000000 : ℝ)*(sp_s5_14) + (5168896319251/1000000000000 : ℝ)*(sp_s5_15) + (516970530467/100000000000 : ℝ)*(sp_s5_16) + (251127510051/100000000000 : ℝ)*(sp_s5_20) + (40773591/1000000000000 : ℝ)*(sp_s5_27) + (1255660943629/500000000000 : ℝ)*(f.failure) + (516970530467/100000000000 : ℝ)*(f.sum) + (16953845833327844549/29140703875000000000000000000000 : ℝ)*base62 + (616366151353379/1643350000000000000000000000 : ℝ)*base64 + (857890103784861/886625000000000000000000000 : ℝ)*base66 + (227659561618199/328670000000000000000000000 : ℝ)*base68 + (200799866168750981/10075378850000000000000000000000 : ℝ)*base71 + (80112984469029/153275000000000000000000000 : ℝ)*base72 + (2132239367781019/1773250000000000000000000000 : ℝ)*base74 + (51234402193407/61310000000000000000000000 : ℝ)*base76 + (5843676204712334577/10871795750000000000000000000000 : ℝ)*base78 + (1/1000000000000 : ℝ)*base82 + (67/781250000000000 : ℝ)*base86 + (67/781250000000000 : ℝ)*base88 + (67/781250000000000 : ℝ)*base90 + (1/1000000000000 : ℝ)*base93 + hcertificate_margin
  have ratio_s5_2 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(24941/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(24941/50000 : ℝ)*X 1 2) := by
    have hcertificate_margin : (0 : ℝ) ≤ (143848942446495764688337443/11082916735000000000000000000000 : ℝ) := by norm_num
    linear_combination (1892163/125000000000 : ℝ)*(base11) + (2167103/200000000000 : ℝ)*(base15) + (205237447999/1000000000000 : ℝ)*(base40) + (36429121997/250000000000 : ℝ)*(base59) + (828680217753/250000000000 : ℝ)*(major_s5_0) + (828680217753/250000000000 : ℝ)*(major_s5_1) + (828680217753/250000000000 : ℝ)*(major_s5_2) + (1628997/500000000000 : ℝ)*(sp_s5_1) + (36811/50000000000 : ℝ)*(sp_s5_2) + (70159083/1000000000000 : ℝ)*(sp_s5_9) + (2230959023429/500000000000 : ℝ)*(sp_s5_21) + (2230959545327/500000000000 : ℝ)*(sp_s5_22) + (4461862288859/1000000000000 : ℝ)*(sp_s5_23) + (2167504231411/1000000000000 : ℝ)*(sp_s5_27) + (2167504231411/1000000000000 : ℝ)*(f.failure) + (2230966592081/500000000000 : ℝ)*(f.sum) + (7094685217816490153/29140703875000000000000000000000 : ℝ)*base62 + (65481298913751/205418750000000000000000000 : ℝ)*base64 + (742477370336941/1773250000000000000000000000 : ℝ)*base67 + (105481651179947/164335000000000000000000000 : ℝ)*base68 + (1101755144436860641/13853645918750000000000000000000 : ℝ)*base70 + (1282249367492781/3372050000000000000000000000 : ℝ)*base72 + (87305098228691/886625000000000000000000000 : ℝ)*base75 + (197822008763693/337205000000000000000000000 : ℝ)*base77 + (6176102389750777273/14948719156250000000000000000000 : ℝ)*base78 + (1/1000000000000 : ℝ)*base83 + (669/3125000000000000 : ℝ)*base87 + (669/3125000000000000 : ℝ)*base89 + (669/3125000000000000 : ℝ)*base91 + hcertificate_margin
  exact ⟨ratio_s5_0,ratio_s5_1,ratio_s5_2⟩

end HlawkaSchatten.DiagonalCutoff4

theorem solution (p : ℝ) (hpa : (133/32 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (4779/3125 : ℝ) (93447/50000 : ℝ) (76771/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, false, true]])
    (hprev4 : (0 : ℝ) ≤ ((67441/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(67441/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(7093/10000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(7093/10000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(32867/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(32867/50000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((48549/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(48549/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(3443/6250 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(3443/6250 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(24941/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(24941/50000 : ℝ)*X 1 2) := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c305061_s5 p hpa hpb X hX hprev4

#print axioms solution
