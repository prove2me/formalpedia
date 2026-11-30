-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c316063_s2
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-29T01:07:59.005316+00:00
-- url     : https://prove2.me/submissions/7306fab1-1114-435f-b12e-008db492a104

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
theorem collision_support_c316063_s2_s2_0 (p : ℝ) (hpa : (19/4 : ℝ) ≤ p) (hpb : p ≤ (77/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-642161543/5000000000 : ℝ)*x 0 + (2704366467/5000000000 : ℝ)*x 1 + (2724504411/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (642161543/5000000000 : ℝ)^77 ≤ (3748469168799/50000000000000 : ℝ)^61 := by
    have hnat : (642161543 : ℕ)^77*50000000000000^61 ≤ 3748469168799^61*5000000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      642161543 5000000000 3748469168799 50000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2704366467/5000000000 : ℝ)^77 ≤ (1841398569603/4000000000000 : ℝ)^61 := by
    have hnat : (2704366467 : ℕ)^77*4000000000000^61 ≤ 1841398569603^61*5000000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2704366467 5000000000 1841398569603 4000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2724504411/5000000000 : ℝ)^77 ≤ (46468097397911/100000000000000 : ℝ)^61 := by
    have hnat : (2724504411 : ℕ)^77*100000000000000^61 ≤ 46468097397911^61*5000000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2724504411 5000000000 46468097397911 100000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (77/16 : ℝ)) 77 61 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-642161543/5000000000 : ℝ), (2704366467/5000000000 : ℝ), (2724504411/5000000000 : ℝ)] ![(3748469168799/50000000000000 : ℝ), (1841398569603/4000000000000 : ℝ), (46468097397911/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-642161543/5000000000 : ℝ)|^77 ≤ (3748469168799/50000000000000 : ℝ)^61
        have hw : |(-642161543/5000000000 : ℝ)|=(642161543/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2704366467/5000000000 : ℝ)|^77 ≤ (1841398569603/4000000000000 : ℝ)^61
        have hw : |(2704366467/5000000000 : ℝ)|=(2704366467/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2724504411/5000000000 : ℝ)|^77 ≤ (46468097397911/100000000000000 : ℝ)^61
        have hw : |(2724504411/5000000000 : ℝ)|=(2724504411/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c316063_s2_s2_1 (p : ℝ) (hpa : (19/4 : ℝ) ≤ p) (hpb : p ≤ (77/16 : ℝ)) (x : Fin 3 → ℝ) :
    (1081836211/2000000000 : ℝ)*x 0 + (-1288666923/10000000000 : ℝ)*x 1 + (272279331/500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1081836211/2000000000 : ℝ)^77 ≤ (23019889381049/50000000000000 : ℝ)^61 := by
    have hnat : (1081836211 : ℕ)^77*50000000000000^61 ≤ 23019889381049^61*2000000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1081836211 2000000000 23019889381049 50000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1288666923/10000000000 : ℝ)^77 ≤ (3764479727989/50000000000000 : ℝ)^61 := by
    have hnat : (1288666923 : ℕ)^77*50000000000000^61 ≤ 3764479727989^61*10000000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1288666923 10000000000 3764479727989 50000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (272279331/500000000 : ℝ)^77 ≤ (23215630882651/50000000000000 : ℝ)^61 := by
    have hnat : (272279331 : ℕ)^77*50000000000000^61 ≤ 23215630882651^61*500000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      272279331 500000000 23215630882651 50000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (77/16 : ℝ)) 77 61 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1081836211/2000000000 : ℝ), (-1288666923/10000000000 : ℝ), (272279331/500000000 : ℝ)] ![(23019889381049/50000000000000 : ℝ), (3764479727989/50000000000000 : ℝ), (23215630882651/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1081836211/2000000000 : ℝ)|^77 ≤ (23019889381049/50000000000000 : ℝ)^61
        have hw : |(1081836211/2000000000 : ℝ)|=(1081836211/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1288666923/10000000000 : ℝ)|^77 ≤ (3764479727989/50000000000000 : ℝ)^61
        have hw : |(-1288666923/10000000000 : ℝ)|=(1288666923/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(272279331/500000000 : ℝ)|^77 ≤ (23215630882651/50000000000000 : ℝ)^61
        have hw : |(272279331/500000000 : ℝ)|=(272279331/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c316063_s2_s2_2 (p : ℝ) (hpa : (19/4 : ℝ) ≤ p) (hpb : p ≤ (77/16 : ℝ)) (x : Fin 3 → ℝ) :
    (679504463/1250000000 : ℝ)*x 0 + (5439315449/10000000000 : ℝ)*x 1 + (-1258576981/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (679504463/1250000000 : ℝ)^77 ≤ (46328490481667/100000000000000 : ℝ)^61 := by
    have hnat : (679504463 : ℕ)^77*100000000000000^61 ≤ 46328490481667^61*1250000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      679504463 1250000000 46328490481667 100000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5439315449/10000000000 : ℝ)^77 ≤ (23181888189881/50000000000000 : ℝ)^61 := by
    have hnat : (5439315449 : ℕ)^77*50000000000000^61 ≤ 23181888189881^61*10000000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5439315449 10000000000 23181888189881 50000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1258576981/10000000000 : ℝ)^77 ≤ (3653866561561/50000000000000 : ℝ)^61 := by
    have hnat : (1258576981 : ℕ)^77*50000000000000^61 ≤ 3653866561561^61*10000000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1258576981 10000000000 3653866561561 50000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (77/16 : ℝ)) 77 61 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(679504463/1250000000 : ℝ), (5439315449/10000000000 : ℝ), (-1258576981/10000000000 : ℝ)] ![(46328490481667/100000000000000 : ℝ), (23181888189881/50000000000000 : ℝ), (3653866561561/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(679504463/1250000000 : ℝ)|^77 ≤ (46328490481667/100000000000000 : ℝ)^61
        have hw : |(679504463/1250000000 : ℝ)|=(679504463/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5439315449/10000000000 : ℝ)|^77 ≤ (23181888189881/50000000000000 : ℝ)^61
        have hw : |(5439315449/10000000000 : ℝ)|=(5439315449/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1258576981/10000000000 : ℝ)|^77 ≤ (3653866561561/50000000000000 : ℝ)^61
        have hw : |(-1258576981/10000000000 : ℝ)|=(1258576981/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c316063_s2_s2_6 (p : ℝ) (hpa : (19/4 : ℝ) ≤ p) (hpb : p ≤ (77/16 : ℝ)) (x : Fin 3 → ℝ) :
    (4214563297/10000000000 : ℝ)*x 0 + (262255173/625000000 : ℝ)*x 1 + (4153702313/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4214563297/10000000000 : ℝ)^77 ≤ (16799526163641/50000000000000 : ℝ)^61 := by
    have hnat : (4214563297 : ℕ)^77*50000000000000^61 ≤ 16799526163641^61*10000000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4214563297 10000000000 16799526163641 50000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (262255173/625000000 : ℝ)^77 ≤ (33413186459401/100000000000000 : ℝ)^61 := by
    have hnat : (262255173 : ℕ)^77*100000000000000^61 ≤ 33413186459401^61*625000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      262255173 625000000 33413186459401 100000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4153702313/10000000000 : ℝ)^77 ≤ (3298776119973/10000000000000 : ℝ)^61 := by
    have hnat : (4153702313 : ℕ)^77*10000000000000^61 ≤ 3298776119973^61*10000000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4153702313 10000000000 3298776119973 10000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (77/16 : ℝ)) 77 61 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4214563297/10000000000 : ℝ), (262255173/625000000 : ℝ), (4153702313/10000000000 : ℝ)] ![(16799526163641/50000000000000 : ℝ), (33413186459401/100000000000000 : ℝ), (3298776119973/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4214563297/10000000000 : ℝ)|^77 ≤ (16799526163641/50000000000000 : ℝ)^61
        have hw : |(4214563297/10000000000 : ℝ)|=(4214563297/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(262255173/625000000 : ℝ)|^77 ≤ (33413186459401/100000000000000 : ℝ)^61
        have hw : |(262255173/625000000 : ℝ)|=(262255173/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4153702313/10000000000 : ℝ)|^77 ≤ (3298776119973/10000000000000 : ℝ)^61
        have hw : |(4153702313/10000000000 : ℝ)|=(4153702313/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c316063_s2_s2_7 (p : ℝ) (hpa : (19/4 : ℝ) ≤ p) (hpb : p ≤ (77/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-568114159/5000000000 : ℝ)*x 0 + (4574622659/10000000000 : ℝ)*x 1 + (3172584141/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (568114159/5000000000 : ℝ)^77 ≤ (1284543686853/20000000000000 : ℝ)^61 := by
    have hnat : (568114159 : ℕ)^77*20000000000000^61 ≤ 1284543686853^61*5000000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      568114159 5000000000 1284543686853 20000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4574622659/10000000000 : ℝ)^77 ≤ (7452433886811/20000000000000 : ℝ)^61 := by
    have hnat : (4574622659 : ℕ)^77*20000000000000^61 ≤ 7452433886811^61*10000000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4574622659 10000000000 7452433886811 20000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3172584141/5000000000 : ℝ)^77 ≤ (28157556056971/50000000000000 : ℝ)^61 := by
    have hnat : (3172584141 : ℕ)^77*50000000000000^61 ≤ 28157556056971^61*5000000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3172584141 5000000000 28157556056971 50000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (77/16 : ℝ)) 77 61 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-568114159/5000000000 : ℝ), (4574622659/10000000000 : ℝ), (3172584141/5000000000 : ℝ)] ![(1284543686853/20000000000000 : ℝ), (7452433886811/20000000000000 : ℝ), (28157556056971/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-568114159/5000000000 : ℝ)|^77 ≤ (1284543686853/20000000000000 : ℝ)^61
        have hw : |(-568114159/5000000000 : ℝ)|=(568114159/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4574622659/10000000000 : ℝ)|^77 ≤ (7452433886811/20000000000000 : ℝ)^61
        have hw : |(4574622659/10000000000 : ℝ)|=(4574622659/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(3172584141/5000000000 : ℝ)|^77 ≤ (28157556056971/50000000000000 : ℝ)^61
        have hw : |(3172584141/5000000000 : ℝ)|=(3172584141/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c316063_s2_s2_8 (p : ℝ) (hpa : (19/4 : ℝ) ≤ p) (hpb : p ≤ (77/16 : ℝ)) (x : Fin 3 → ℝ) :
    (622962749/1250000000 : ℝ)*x 0 + (-121872459/2500000000 : ℝ)*x 1 + (1268340973/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (622962749/1250000000 : ℝ)^77 ≤ (10379142340279/25000000000000 : ℝ)^61 := by
    have hnat : (622962749 : ℕ)^77*25000000000000^61 ≤ 10379142340279^61*1250000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      622962749 1250000000 10379142340279 25000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (121872459/2500000000 : ℝ)^77 ≤ (2207117151233/100000000000000 : ℝ)^61 := by
    have hnat : (121872459 : ℕ)^77*100000000000000^61 ≤ 2207117151233^61*2500000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      121872459 2500000000 2207117151233 100000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1268340973/2000000000 : ℝ)^77 ≤ (56276313484123/100000000000000 : ℝ)^61 := by
    have hnat : (1268340973 : ℕ)^77*100000000000000^61 ≤ 56276313484123^61*2000000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1268340973 2000000000 56276313484123 100000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (77/16 : ℝ)) 77 61 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(622962749/1250000000 : ℝ), (-121872459/2500000000 : ℝ), (1268340973/2000000000 : ℝ)] ![(10379142340279/25000000000000 : ℝ), (2207117151233/100000000000000 : ℝ), (56276313484123/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(622962749/1250000000 : ℝ)|^77 ≤ (10379142340279/25000000000000 : ℝ)^61
        have hw : |(622962749/1250000000 : ℝ)|=(622962749/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-121872459/2500000000 : ℝ)|^77 ≤ (2207117151233/100000000000000 : ℝ)^61
        have hw : |(-121872459/2500000000 : ℝ)|=(121872459/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1268340973/2000000000 : ℝ)|^77 ≤ (56276313484123/100000000000000 : ℝ)^61
        have hw : |(1268340973/2000000000 : ℝ)|=(1268340973/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c316063_s2_s2_9 (p : ℝ) (hpa : (19/4 : ℝ) ≤ p) (hpb : p ≤ (77/16 : ℝ)) (x : Fin 3 → ℝ) :
    (4743432499/10000000000 : ℝ)*x 0 + (658758179/1000000000 : ℝ)*x 1 + (-441823329/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4743432499/10000000000 : ℝ)^77 ≤ (3900618169921/10000000000000 : ℝ)^61 := by
    have hnat : (4743432499 : ℕ)^77*10000000000000^61 ≤ 3900618169921^61*10000000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4743432499 10000000000 3900618169921 10000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (658758179/1000000000 : ℝ)^77 ≤ (59044404525147/100000000000000 : ℝ)^61 := by
    have hnat : (658758179 : ℕ)^77*100000000000000^61 ≤ 59044404525147^61*1000000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      658758179 1000000000 59044404525147 100000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (441823329/10000000000 : ℝ)^77 ≤ (194941375243/10000000000000 : ℝ)^61 := by
    have hnat : (441823329 : ℕ)^77*10000000000000^61 ≤ 194941375243^61*10000000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      441823329 10000000000 194941375243 10000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (77/16 : ℝ)) 77 61 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4743432499/10000000000 : ℝ), (658758179/1000000000 : ℝ), (-441823329/10000000000 : ℝ)] ![(3900618169921/10000000000000 : ℝ), (59044404525147/100000000000000 : ℝ), (194941375243/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4743432499/10000000000 : ℝ)|^77 ≤ (3900618169921/10000000000000 : ℝ)^61
        have hw : |(4743432499/10000000000 : ℝ)|=(4743432499/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(658758179/1000000000 : ℝ)|^77 ≤ (59044404525147/100000000000000 : ℝ)^61
        have hw : |(658758179/1000000000 : ℝ)|=(658758179/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-441823329/10000000000 : ℝ)|^77 ≤ (194941375243/10000000000000 : ℝ)^61
        have hw : |(-441823329/10000000000 : ℝ)|=(441823329/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c316063_s2_s2_13 (p : ℝ) (hpa : (19/4 : ℝ) ≤ p) (hpb : p ≤ (77/16 : ℝ)) (x : Fin 3 → ℝ) :
    (4479623221/10000000000 : ℝ)*x 0 + (5801296301/10000000000 : ℝ)*x 1 + (2037029103/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4479623221/10000000000 : ℝ)^77 ≤ (36288067819233/100000000000000 : ℝ)^61 := by
    have hnat : (4479623221 : ℕ)^77*100000000000000^61 ≤ 36288067819233^61*10000000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4479623221 10000000000 36288067819233 100000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5801296301/10000000000 : ℝ)^77 ≤ (50291991165161/100000000000000 : ℝ)^61 := by
    have hnat : (5801296301 : ℕ)^77*100000000000000^61 ≤ 50291991165161^61*10000000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5801296301 10000000000 50291991165161 100000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2037029103/10000000000 : ℝ)^77 ≤ (13419941003601/100000000000000 : ℝ)^61 := by
    have hnat : (2037029103 : ℕ)^77*100000000000000^61 ≤ 13419941003601^61*10000000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2037029103 10000000000 13419941003601 100000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (77/16 : ℝ)) 77 61 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4479623221/10000000000 : ℝ), (5801296301/10000000000 : ℝ), (2037029103/10000000000 : ℝ)] ![(36288067819233/100000000000000 : ℝ), (50291991165161/100000000000000 : ℝ), (13419941003601/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4479623221/10000000000 : ℝ)|^77 ≤ (36288067819233/100000000000000 : ℝ)^61
        have hw : |(4479623221/10000000000 : ℝ)|=(4479623221/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5801296301/10000000000 : ℝ)|^77 ≤ (50291991165161/100000000000000 : ℝ)^61
        have hw : |(5801296301/10000000000 : ℝ)|=(5801296301/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2037029103/10000000000 : ℝ)|^77 ≤ (13419941003601/100000000000000 : ℝ)^61
        have hw : |(2037029103/10000000000 : ℝ)|=(2037029103/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c316063_s2_s2_14 (p : ℝ) (hpa : (19/4 : ℝ) ≤ p) (hpb : p ≤ (77/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-481939303/10000000000 : ℝ)*x 0 + (999200399/2000000000 : ℝ)*x 1 + (6332980571/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (481939303/10000000000 : ℝ)^77 ≤ (2175443029459/100000000000000 : ℝ)^61 := by
    have hnat : (481939303 : ℕ)^77*100000000000000^61 ≤ 2175443029459^61*10000000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      481939303 10000000000 2175443029459 100000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (999200399/2000000000 : ℝ)^77 ≤ (1301435999633/3125000000000 : ℝ)^61 := by
    have hnat : (999200399 : ℕ)^77*3125000000000^61 ≤ 1301435999633^61*2000000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      999200399 2000000000 1301435999633 3125000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (6332980571/10000000000 : ℝ)^77 ≤ (56178604970387/100000000000000 : ℝ)^61 := by
    have hnat : (6332980571 : ℕ)^77*100000000000000^61 ≤ 56178604970387^61*10000000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6332980571 10000000000 56178604970387 100000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (77/16 : ℝ)) 77 61 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-481939303/10000000000 : ℝ), (999200399/2000000000 : ℝ), (6332980571/10000000000 : ℝ)] ![(2175443029459/100000000000000 : ℝ), (1301435999633/3125000000000 : ℝ), (56178604970387/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-481939303/10000000000 : ℝ)|^77 ≤ (2175443029459/100000000000000 : ℝ)^61
        have hw : |(-481939303/10000000000 : ℝ)|=(481939303/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(999200399/2000000000 : ℝ)|^77 ≤ (1301435999633/3125000000000 : ℝ)^61
        have hw : |(999200399/2000000000 : ℝ)|=(999200399/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(6332980571/10000000000 : ℝ)|^77 ≤ (56178604970387/100000000000000 : ℝ)^61
        have hw : |(6332980571/10000000000 : ℝ)|=(6332980571/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c316063_s2_s2_15 (p : ℝ) (hpa : (19/4 : ℝ) ≤ p) (hpb : p ≤ (77/16 : ℝ)) (x : Fin 3 → ℝ) :
    (4598559503/10000000000 : ℝ)*x 0 + (-563133009/5000000000 : ℝ)*x 1 + (1265903493/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4598559503/10000000000 : ℝ)^77 ≤ (37508454558781/100000000000000 : ℝ)^61 := by
    have hnat : (4598559503 : ℕ)^77*100000000000000^61 ≤ 37508454558781^61*10000000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4598559503 10000000000 37508454558781 100000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (563133009/5000000000 : ℝ)^77 ≤ (198491126103/3125000000000 : ℝ)^61 := by
    have hnat : (563133009 : ℕ)^77*3125000000000^61 ≤ 198491126103^61*5000000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      563133009 5000000000 198491126103 3125000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1265903493/2000000000 : ℝ)^77 ≤ (11227965877793/20000000000000 : ℝ)^61 := by
    have hnat : (1265903493 : ℕ)^77*20000000000000^61 ≤ 11227965877793^61*2000000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1265903493 2000000000 11227965877793 20000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (77/16 : ℝ)) 77 61 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4598559503/10000000000 : ℝ), (-563133009/5000000000 : ℝ), (1265903493/2000000000 : ℝ)] ![(37508454558781/100000000000000 : ℝ), (198491126103/3125000000000 : ℝ), (11227965877793/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4598559503/10000000000 : ℝ)|^77 ≤ (37508454558781/100000000000000 : ℝ)^61
        have hw : |(4598559503/10000000000 : ℝ)|=(4598559503/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-563133009/5000000000 : ℝ)|^77 ≤ (198491126103/3125000000000 : ℝ)^61
        have hw : |(-563133009/5000000000 : ℝ)|=(563133009/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1265903493/2000000000 : ℝ)|^77 ≤ (11227965877793/20000000000000 : ℝ)^61
        have hw : |(1265903493/2000000000 : ℝ)|=(1265903493/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c316063_s2_s2_16 (p : ℝ) (hpa : (19/4 : ℝ) ≤ p) (hpb : p ≤ (77/16 : ℝ)) (x : Fin 3 → ℝ) :
    (394873519/625000000 : ℝ)*x 0 + (5026945977/10000000000 : ℝ)*x 1 + (-56751351/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (394873519/625000000 : ℝ)^77 ≤ (28005322957019/50000000000000 : ℝ)^61 := by
    have hnat : (394873519 : ℕ)^77*50000000000000^61 ≤ 28005322957019^61*625000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      394873519 625000000 28005322957019 50000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5026945977/10000000000 : ℝ)^77 ≤ (41971818234233/100000000000000 : ℝ)^61 := by
    have hnat : (5026945977 : ℕ)^77*100000000000000^61 ≤ 41971818234233^61*10000000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5026945977 10000000000 41971818234233 100000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (56751351/1250000000 : ℝ)^77 ≤ (126095989971/6250000000000 : ℝ)^61 := by
    have hnat : (56751351 : ℕ)^77*6250000000000^61 ≤ 126095989971^61*1250000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      56751351 1250000000 126095989971 6250000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (77/16 : ℝ)) 77 61 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(394873519/625000000 : ℝ), (5026945977/10000000000 : ℝ), (-56751351/1250000000 : ℝ)] ![(28005322957019/50000000000000 : ℝ), (41971818234233/100000000000000 : ℝ), (126095989971/6250000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(394873519/625000000 : ℝ)|^77 ≤ (28005322957019/50000000000000 : ℝ)^61
        have hw : |(394873519/625000000 : ℝ)|=(394873519/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5026945977/10000000000 : ℝ)|^77 ≤ (41971818234233/100000000000000 : ℝ)^61
        have hw : |(5026945977/10000000000 : ℝ)|=(5026945977/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-56751351/1250000000 : ℝ)|^77 ≤ (126095989971/6250000000000 : ℝ)^61
        have hw : |(-56751351/1250000000 : ℝ)|=(56751351/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c316063_s2_s2_20 (p : ℝ) (hpa : (19/4 : ℝ) ≤ p) (hpb : p ≤ (77/16 : ℝ)) (x : Fin 3 → ℝ) :
    (6440685867/10000000000 : ℝ)*x 0 + (1871961299/5000000000 : ℝ)*x 1 + (206804767/1000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (6440685867/10000000000 : ℝ)^77 ≤ (57387321098633/100000000000000 : ℝ)^61 := by
    have hnat : (6440685867 : ℕ)^77*100000000000000^61 ≤ 57387321098633^61*10000000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6440685867 10000000000 57387321098633 100000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1871961299/5000000000 : ℝ)^77 ≤ (5786854878757/20000000000000 : ℝ)^61 := by
    have hnat : (1871961299 : ℕ)^77*20000000000000^61 ≤ 5786854878757^61*5000000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1871961299 5000000000 5786854878757 20000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (206804767/1000000000 : ℝ)^77 ≤ (6839202247873/50000000000000 : ℝ)^61 := by
    have hnat : (206804767 : ℕ)^77*50000000000000^61 ≤ 6839202247873^61*1000000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      206804767 1000000000 6839202247873 50000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (77/16 : ℝ)) 77 61 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(6440685867/10000000000 : ℝ), (1871961299/5000000000 : ℝ), (206804767/1000000000 : ℝ)] ![(57387321098633/100000000000000 : ℝ), (5786854878757/20000000000000 : ℝ), (6839202247873/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(6440685867/10000000000 : ℝ)|^77 ≤ (57387321098633/100000000000000 : ℝ)^61
        have hw : |(6440685867/10000000000 : ℝ)|=(6440685867/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1871961299/5000000000 : ℝ)|^77 ≤ (5786854878757/20000000000000 : ℝ)^61
        have hw : |(1871961299/5000000000 : ℝ)|=(1871961299/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(206804767/1000000000 : ℝ)|^77 ≤ (6839202247873/50000000000000 : ℝ)^61
        have hw : |(206804767/1000000000 : ℝ)|=(206804767/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c316063_s2_s2_21 (p : ℝ) (hpa : (19/4 : ℝ) ≤ p) (hpb : p ≤ (77/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-423911079/10000000000 : ℝ)*x 0 + (5975455217/10000000000 : ℝ)*x 1 + (168759891/312500000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (423911079/10000000000 : ℝ)^77 ≤ (185018727463/10000000000000 : ℝ)^61 := by
    have hnat : (423911079 : ℕ)^77*10000000000000^61 ≤ 185018727463^61*10000000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      423911079 10000000000 185018727463 10000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5975455217/10000000000 : ℝ)^77 ≤ (26102626690619/50000000000000 : ℝ)^61 := by
    have hnat : (5975455217 : ℕ)^77*50000000000000^61 ≤ 26102626690619^61*10000000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5975455217 10000000000 26102626690619 50000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (168759891/312500000 : ℝ)^77 ≤ (45944559335273/100000000000000 : ℝ)^61 := by
    have hnat : (168759891 : ℕ)^77*100000000000000^61 ≤ 45944559335273^61*312500000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      168759891 312500000 45944559335273 100000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (77/16 : ℝ)) 77 61 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-423911079/10000000000 : ℝ), (5975455217/10000000000 : ℝ), (168759891/312500000 : ℝ)] ![(185018727463/10000000000000 : ℝ), (26102626690619/50000000000000 : ℝ), (45944559335273/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-423911079/10000000000 : ℝ)|^77 ≤ (185018727463/10000000000000 : ℝ)^61
        have hw : |(-423911079/10000000000 : ℝ)|=(423911079/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5975455217/10000000000 : ℝ)|^77 ≤ (26102626690619/50000000000000 : ℝ)^61
        have hw : |(5975455217/10000000000 : ℝ)|=(5975455217/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(168759891/312500000 : ℝ)|^77 ≤ (45944559335273/100000000000000 : ℝ)^61
        have hw : |(168759891/312500000 : ℝ)|=(168759891/312500000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c316063_s2_s2_22 (p : ℝ) (hpa : (19/4 : ℝ) ≤ p) (hpb : p ≤ (77/16 : ℝ)) (x : Fin 3 → ℝ) :
    (6348830857/10000000000 : ℝ)*x 0 + (-104417467/2500000000 : ℝ)*x 1 + (2506646859/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (6348830857/10000000000 : ℝ)^77 ≤ (3522259239847/6250000000000 : ℝ)^61 := by
    have hnat : (6348830857 : ℕ)^77*6250000000000^61 ≤ 3522259239847^61*10000000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6348830857 10000000000 3522259239847 6250000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (104417467/2500000000 : ℝ)^77 ≤ (1815868779373/100000000000000 : ℝ)^61 := by
    have hnat : (104417467 : ℕ)^77*100000000000000^61 ≤ 1815868779373^61*2500000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      104417467 2500000000 1815868779373 100000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2506646859/5000000000 : ℝ)^77 ≤ (522849792159/1250000000000 : ℝ)^61 := by
    have hnat : (2506646859 : ℕ)^77*1250000000000^61 ≤ 522849792159^61*5000000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2506646859 5000000000 522849792159 1250000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (77/16 : ℝ)) 77 61 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(6348830857/10000000000 : ℝ), (-104417467/2500000000 : ℝ), (2506646859/5000000000 : ℝ)] ![(3522259239847/6250000000000 : ℝ), (1815868779373/100000000000000 : ℝ), (522849792159/1250000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(6348830857/10000000000 : ℝ)|^77 ≤ (3522259239847/6250000000000 : ℝ)^61
        have hw : |(6348830857/10000000000 : ℝ)|=(6348830857/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-104417467/2500000000 : ℝ)|^77 ≤ (1815868779373/100000000000000 : ℝ)^61
        have hw : |(-104417467/2500000000 : ℝ)|=(104417467/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2506646859/5000000000 : ℝ)|^77 ≤ (522849792159/1250000000000 : ℝ)^61
        have hw : |(2506646859/5000000000 : ℝ)|=(2506646859/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c316063_s2_s2_23 (p : ℝ) (hpa : (19/4 : ℝ) ≤ p) (hpb : p ≤ (77/16 : ℝ)) (x : Fin 3 → ℝ) :
    (284552779/625000000 : ℝ)*x 0 + (798744919/1250000000 : ℝ)*x 1 + (-219404029/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (284552779/625000000 : ℝ)^77 ≤ (37038387986967/100000000000000 : ℝ)^61 := by
    have hnat : (284552779 : ℕ)^77*100000000000000^61 ≤ 37038387986967^61*625000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      284552779 625000000 37038387986967 100000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (798744919/1250000000 : ℝ)^77 ≤ (56817379890497/100000000000000 : ℝ)^61 := by
    have hnat : (798744919 : ℕ)^77*100000000000000^61 ≤ 56817379890497^61*1250000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      798744919 1250000000 56817379890497 100000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (219404029/2000000000 : ℝ)^77 ≤ (6144232105681/100000000000000 : ℝ)^61 := by
    have hnat : (219404029 : ℕ)^77*100000000000000^61 ≤ 6144232105681^61*2000000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      219404029 2000000000 6144232105681 100000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (77/16 : ℝ)) 77 61 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(284552779/625000000 : ℝ), (798744919/1250000000 : ℝ), (-219404029/2000000000 : ℝ)] ![(37038387986967/100000000000000 : ℝ), (56817379890497/100000000000000 : ℝ), (6144232105681/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(284552779/625000000 : ℝ)|^77 ≤ (37038387986967/100000000000000 : ℝ)^61
        have hw : |(284552779/625000000 : ℝ)|=(284552779/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(798744919/1250000000 : ℝ)|^77 ≤ (56817379890497/100000000000000 : ℝ)^61
        have hw : |(798744919/1250000000 : ℝ)|=(798744919/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-219404029/2000000000 : ℝ)|^77 ≤ (6144232105681/100000000000000 : ℝ)^61
        have hw : |(-219404029/2000000000 : ℝ)|=(219404029/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c316063_s2_s2_27 (p : ℝ) (hpa : (19/4 : ℝ) ≤ p) (hpb : p ≤ (77/16 : ℝ)) (x : Fin 3 → ℝ) :
    (6626196739/10000000000 : ℝ)*x 0 + (2916660961/10000000000 : ℝ)*x 1 + (1364190549/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (6626196739/10000000000 : ℝ)^77 ≤ (29740813431343/50000000000000 : ℝ)^61 := by
    have hnat : (6626196739 : ℕ)^77*50000000000000^61 ≤ 29740813431343^61*10000000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6626196739 10000000000 29740813431343 50000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2916660961/10000000000 : ℝ)^77 ≤ (21111941061169/100000000000000 : ℝ)^61 := by
    have hnat : (2916660961 : ℕ)^77*100000000000000^61 ≤ 21111941061169^61*10000000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2916660961 10000000000 21111941061169 100000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1364190549/5000000000 : ℝ)^77 ≤ (60645100201/312500000000 : ℝ)^61 := by
    have hnat : (1364190549 : ℕ)^77*312500000000^61 ≤ 60645100201^61*5000000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1364190549 5000000000 60645100201 312500000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (77/16 : ℝ)) 77 61 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(6626196739/10000000000 : ℝ), (2916660961/10000000000 : ℝ), (1364190549/5000000000 : ℝ)] ![(29740813431343/50000000000000 : ℝ), (21111941061169/100000000000000 : ℝ), (60645100201/312500000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(6626196739/10000000000 : ℝ)|^77 ≤ (29740813431343/50000000000000 : ℝ)^61
        have hw : |(6626196739/10000000000 : ℝ)|=(6626196739/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2916660961/10000000000 : ℝ)|^77 ≤ (21111941061169/100000000000000 : ℝ)^61
        have hw : |(2916660961/10000000000 : ℝ)|=(2916660961/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1364190549/5000000000 : ℝ)|^77 ≤ (60645100201/312500000000 : ℝ)^61
        have hw : |(1364190549/5000000000 : ℝ)|=(1364190549/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_c316063_s2 (p : ℝ) (hpa : (19/4 : ℝ) ≤ p) (hpb : p ≤ (77/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (177257/100000 : ℝ) (173433/100000 : ℝ) (1587/2000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, true, true]])
    (hprev1 : (0 : ℝ) ≤ ((58269/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(58269/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(11721/20000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(11721/20000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(11237/20000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(11237/20000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((1523/4000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(1523/4000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(2417/6250 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(2417/6250 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(18463/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(18463/50000 : ℝ)*X 1 2) := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : RawLinearData _ _ X N P T := raw_linear_data (by linarith : (1 : ℝ) ≤ p) X hX.raw
  have bounds := raw_linear_data_bounds f (by norm_num)
  have main0 : (1587/2000 : ℝ)*P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.main 0
    change (1587/2000 : ℝ)*P 0 ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order0 : 0 ≤ ((1 : ℝ)*(X 1 2+X 2 2)) ∧ ((1 : ℝ)*(X 1 2+X 2 2)) ≤ ((1 : ℝ)*(X 1 1+X 2 1)) ∧ ((1 : ℝ)*(X 1 1+X 2 1)) ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.ordered 0
    change 0 ≤ ((1 : ℝ)*pair X 0 2) ∧ ((1 : ℝ)*pair X 0 2) ≤ ((1 : ℝ)*pair X 0 1) ∧ ((1 : ℝ)*pair X 0 1) ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main1 : (1587/2000 : ℝ)*P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.main 1
    change (1587/2000 : ℝ)*P 1 ≤ ((1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order1 : 0 ≤ ((1 : ℝ)*(X 0 2+X 2 2)) ∧ ((1 : ℝ)*(X 0 2+X 2 2)) ≤ ((1 : ℝ)*(X 0 0+X 2 0)) ∧ ((1 : ℝ)*(X 0 0+X 2 0)) ≤ ((1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.ordered 1
    change 0 ≤ ((1 : ℝ)*pair X 1 2) ∧ ((1 : ℝ)*pair X 1 2) ≤ ((1 : ℝ)*pair X 1 0) ∧ ((1 : ℝ)*pair X 1 0) ≤ ((1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main2 : (1587/2000 : ℝ)*P 2 ≤ ((1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.main 2
    change (1587/2000 : ℝ)*P 2 ≤ ((1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order2 : 0 ≤ ((1 : ℝ)*(X 0 1+X 1 1)) ∧ ((1 : ℝ)*(X 0 1+X 1 1)) ≤ ((1 : ℝ)*(X 0 0+X 1 0)) ∧ ((1 : ℝ)*(X 0 0+X 1 0)) ≤ ((1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.ordered 2
    change 0 ≤ ((1 : ℝ)*pair X 2 1) ∧ ((1 : ℝ)*pair X 2 1) ≤ ((1 : ℝ)*pair X 2 0) ∧ ((1 : ℝ)*pair X 2 0) ≤ ((1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have base15 : ((1 : ℝ)*X 1 0+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    linarith only [(f.coord 1 0).2]
  have base21 : ((1 : ℝ)*X 2 0+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    linarith only [(f.coord 2 0).2]
  have base40 : ((-1 : ℝ)*X 1 1+(1 : ℝ)*X 1 2+(-1 : ℝ)*X 2 1+(1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order0.2.1]
  have base50 : ((-1 : ℝ)*X 0 0+(1 : ℝ)*X 0 2+(-1 : ℝ)*X 2 0+(1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order1.2.1]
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
  rcases hprev1 with ⟨ratio_s1_0,ratio_s1_1,ratio_s1_2⟩
  have s2_pow0 : (58269/100000 : ℝ) ^ (19/4 : ℝ) ≤ (961033321895439503/12500000000000000000 : ℝ) := by
    have hpowers : (58269/100000 : ℝ)^19 ≤ (961033321895439503/12500000000000000000 : ℝ)^4 := by
      have hnat : (58269 : ℕ)^19*12500000000000000000^4 ≤ 961033321895439503^4*100000^19 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        58269 100000 961033321895439503 12500000000000000000 19 4 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (58269/100000 : ℝ)) (X := (961033321895439503/12500000000000000000 : ℝ)) (by norm_num) (by norm_num) 19 4 (by norm_num) hpowers
    exact h
  have s2_corner0a : (13461033321895439503/12500000000000000000 : ℝ) ≤ (634822497301719/625000000000000 : ℝ) ^ (19/4 : ℝ) := by
    have hpowers : (13461033321895439503/12500000000000000000 : ℝ)^4 ≤ (634822497301719/625000000000000 : ℝ)^19 := by
      have hnat : (13461033321895439503 : ℕ)^4*625000000000000^19 ≤ 634822497301719^19*12500000000000000000^4 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        13461033321895439503 12500000000000000000 634822497301719 625000000000000 4 19 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (634822497301719/625000000000000 : ℝ)) (X := (13461033321895439503/12500000000000000000 : ℝ)) (by norm_num) 19 4 (by norm_num) hpowers
    exact h
  have s2_corner0b : (7211033321895439503/6250000000000000000 : ℝ) ≤ (10305696899193081/10000000000000000 : ℝ) ^ (19/4 : ℝ) := by
    have hpowers : (7211033321895439503/6250000000000000000 : ℝ)^4 ≤ (10305696899193081/10000000000000000 : ℝ)^19 := by
      have hnat : (7211033321895439503 : ℕ)^4*10000000000000000^19 ≤ 10305696899193081^19*6250000000000000000^4 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        7211033321895439503 6250000000000000000 10305696899193081 10000000000000000 4 19 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10305696899193081/10000000000000000 : ℝ)) (X := (7211033321895439503/6250000000000000000 : ℝ)) (by norm_num) 19 4 (by norm_num) hpowers
    exact h
  have major_s2_0 : P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0))+(9822497301719/364181250000000 : ℝ)*((1 : ℝ)*(X 1 1+X 2 1))+(49512314121859/1942300000000000 : ℝ)*((1 : ℝ)*(X 1 2+X 2 2)) := by
    have hh := chart_majorant (a := (19/4 : ℝ)) (rho := (58269/100000 : ℝ)) (alpha := (9822497301719/364181250000000 : ℝ)) (beta := (49512314121859/1942300000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s2_pow0,s2_corner0a]) (by linarith only [s2_pow0,s2_corner0b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, true, true]] hX 0 (by
        change ((1 : ℝ)*pair X 0 1) ≤ (58269/100000 : ℝ)*((1 : ℝ)*pair X 0 0)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s1_0])
    change lpNorm p (pair X 0) ≤ ((1 : ℝ)*pair X 0 0)+(9822497301719/364181250000000 : ℝ)*((1 : ℝ)*pair X 0 1)+(49512314121859/1942300000000000 : ℝ)*((1 : ℝ)*pair X 0 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s2_pow1 : (11721/20000 : ℝ) ^ (19/4 : ℝ) ≤ (790113866681655711/10000000000000000000 : ℝ) := by
    have hpowers : (11721/20000 : ℝ)^19 ≤ (790113866681655711/10000000000000000000 : ℝ)^4 := by
      have hnat : (11721 : ℕ)^19*10000000000000000000^4 ≤ 790113866681655711^4*20000^19 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        11721 20000 790113866681655711 10000000000000000000 19 4 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (11721/20000 : ℝ)) (X := (790113866681655711/10000000000000000000 : ℝ)) (by norm_num) (by norm_num) 19 4 (by norm_num) hpowers
    exact h
  have s2_corner1a : (10790113866681655711/10000000000000000000 : ℝ) ≤ (5080691815525881/5000000000000000 : ℝ) ^ (19/4 : ℝ) := by
    have hpowers : (10790113866681655711/10000000000000000000 : ℝ)^4 ≤ (5080691815525881/5000000000000000 : ℝ)^19 := by
      have hnat : (10790113866681655711 : ℕ)^4*5000000000000000^19 ≤ 5080691815525881^19*10000000000000000000^4 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        10790113866681655711 10000000000000000000 5080691815525881 5000000000000000 4 19 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5080691815525881/5000000000000000 : ℝ)) (X := (10790113866681655711/10000000000000000000 : ℝ)) (by norm_num) 19 4 (by norm_num) hpowers
    exact h
  have s2_corner1b : (5790113866681655711/5000000000000000000 : ℝ) ≤ (10313691252395313/10000000000000000 : ℝ) ^ (19/4 : ℝ) := by
    have hpowers : (5790113866681655711/5000000000000000000 : ℝ)^4 ≤ (10313691252395313/10000000000000000 : ℝ)^19 := by
      have hnat : (5790113866681655711 : ℕ)^4*10000000000000000^19 ≤ 10313691252395313^19*5000000000000000000^4 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        5790113866681655711 5000000000000000000 10313691252395313 10000000000000000 4 19 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10313691252395313/10000000000000000 : ℝ)) (X := (5790113866681655711/5000000000000000000 : ℝ)) (by norm_num) 19 4 (by norm_num) hpowers
    exact h
  have major_s2_1 : P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1))+(80691815525881/2930250000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 2 0))+(50769207114517/1953500000000000 : ℝ)*((1 : ℝ)*(X 0 2+X 2 2)) := by
    have hh := chart_majorant (a := (19/4 : ℝ)) (rho := (11721/20000 : ℝ)) (alpha := (80691815525881/2930250000000000 : ℝ)) (beta := (50769207114517/1953500000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s2_pow1,s2_corner1a]) (by linarith only [s2_pow1,s2_corner1b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, true, true]] hX 1 (by
        change ((1 : ℝ)*pair X 1 0) ≤ (11721/20000 : ℝ)*((1 : ℝ)*pair X 1 1)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s1_1])
    change lpNorm p (pair X 1) ≤ ((1 : ℝ)*pair X 1 1)+(80691815525881/2930250000000000 : ℝ)*((1 : ℝ)*pair X 1 0)+(50769207114517/1953500000000000 : ℝ)*((1 : ℝ)*pair X 1 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s2_pow2 : (11237/20000 : ℝ) ^ (19/4 : ℝ) ≤ (646691019041697313/10000000000000000000 : ℝ) := by
    have hpowers : (11237/20000 : ℝ)^19 ≤ (646691019041697313/10000000000000000000 : ℝ)^4 := by
      have hnat : (11237 : ℕ)^19*10000000000000000000^4 ≤ 646691019041697313^4*20000^19 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        11237 20000 646691019041697313 10000000000000000000 19 4 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (11237/20000 : ℝ)) (X := (646691019041697313/10000000000000000000 : ℝ)) (by norm_num) (by norm_num) 19 4 (by norm_num) hpowers
    exact h
  have s2_corner2a : (10646691019041697313/10000000000000000000 : ℝ) ≤ (2533199588268407/2500000000000000 : ℝ) ^ (19/4 : ℝ) := by
    have hpowers : (10646691019041697313/10000000000000000000 : ℝ)^4 ≤ (2533199588268407/2500000000000000 : ℝ)^19 := by
      have hnat : (10646691019041697313 : ℕ)^4*2500000000000000^19 ≤ 2533199588268407^19*10000000000000000000^4 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        10646691019041697313 10000000000000000000 2533199588268407 2500000000000000 4 19 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2533199588268407/2500000000000000 : ℝ)) (X := (10646691019041697313/10000000000000000000 : ℝ)) (by norm_num) 19 4 (by norm_num) hpowers
    exact h
  have s2_corner2b : (5646691019041697313/5000000000000000000 : ℝ) ≤ (10259373627233527/10000000000000000 : ℝ) ^ (19/4 : ℝ) := by
    have hpowers : (5646691019041697313/5000000000000000000 : ℝ)^4 ≤ (10259373627233527/10000000000000000 : ℝ)^19 := by
      have hnat : (5646691019041697313 : ℕ)^4*10000000000000000^19 ≤ 10259373627233527^19*5000000000000000000^4 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        5646691019041697313 5000000000000000000 10259373627233527 10000000000000000 4 19 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10259373627233527/10000000000000000 : ℝ)) (X := (5646691019041697313/5000000000000000000 : ℝ)) (by norm_num) 19 4 (by norm_num) hpowers
    exact h
  have major_s2_2 : P 2 ≤ ((1 : ℝ)*(X 0 2+X 1 2))+(33199588268407/1404625000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 1 0))+(7445604362347/330500000000000 : ℝ)*((1 : ℝ)*(X 0 1+X 1 1)) := by
    have hh := chart_majorant (a := (19/4 : ℝ)) (rho := (11237/20000 : ℝ)) (alpha := (33199588268407/1404625000000000 : ℝ)) (beta := (7445604362347/330500000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s2_pow2,s2_corner2a]) (by linarith only [s2_pow2,s2_corner2b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, true, true]] hX 2 (by
        change ((1 : ℝ)*pair X 2 0) ≤ (11237/20000 : ℝ)*((1 : ℝ)*pair X 2 2)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s1_2])
    change lpNorm p (pair X 2) ≤ ((1 : ℝ)*pair X 2 2)+(33199588268407/1404625000000000 : ℝ)*((1 : ℝ)*pair X 2 0)+(7445604362347/330500000000000 : ℝ)*((1 : ℝ)*pair X 2 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have sp_s2_0 : ((-642161543/5000000000 : ℝ)*X 0 0+(2704366467/5000000000 : ℝ)*X 0 1+(2724504411/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c316063_s2_s2_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_1 : ((1081836211/2000000000 : ℝ)*X 1 0+(-1288666923/10000000000 : ℝ)*X 1 1+(272279331/500000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c316063_s2_s2_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_2 : ((679504463/1250000000 : ℝ)*X 2 0+(5439315449/10000000000 : ℝ)*X 2 1+(-1258576981/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c316063_s2_s2_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_6 : ((4214563297/10000000000 : ℝ)*X 0 0+(262255173/625000000 : ℝ)*X 0 1+(4153702313/10000000000 : ℝ)*X 0 2+(4214563297/10000000000 : ℝ)*X 1 0+(262255173/625000000 : ℝ)*X 1 1+(4153702313/10000000000 : ℝ)*X 1 2+(4214563297/10000000000 : ℝ)*X 2 0+(262255173/625000000 : ℝ)*X 2 1+(4153702313/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c316063_s2_s2_6 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_7 : ((-568114159/5000000000 : ℝ)*X 0 0+(4574622659/10000000000 : ℝ)*X 0 1+(3172584141/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c316063_s2_s2_7 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_8 : ((622962749/1250000000 : ℝ)*X 1 0+(-121872459/2500000000 : ℝ)*X 1 1+(1268340973/2000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c316063_s2_s2_8 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_9 : ((4743432499/10000000000 : ℝ)*X 2 0+(658758179/1000000000 : ℝ)*X 2 1+(-441823329/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c316063_s2_s2_9 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_13 : ((4479623221/10000000000 : ℝ)*X 0 0+(5801296301/10000000000 : ℝ)*X 0 1+(2037029103/10000000000 : ℝ)*X 0 2+(4479623221/10000000000 : ℝ)*X 1 0+(5801296301/10000000000 : ℝ)*X 1 1+(2037029103/10000000000 : ℝ)*X 1 2+(4479623221/10000000000 : ℝ)*X 2 0+(5801296301/10000000000 : ℝ)*X 2 1+(2037029103/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c316063_s2_s2_13 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_14 : ((-481939303/10000000000 : ℝ)*X 0 0+(999200399/2000000000 : ℝ)*X 0 1+(6332980571/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c316063_s2_s2_14 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_15 : ((4598559503/10000000000 : ℝ)*X 1 0+(-563133009/5000000000 : ℝ)*X 1 1+(1265903493/2000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c316063_s2_s2_15 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_16 : ((394873519/625000000 : ℝ)*X 2 0+(5026945977/10000000000 : ℝ)*X 2 1+(-56751351/1250000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c316063_s2_s2_16 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_20 : ((6440685867/10000000000 : ℝ)*X 0 0+(1871961299/5000000000 : ℝ)*X 0 1+(206804767/1000000000 : ℝ)*X 0 2+(6440685867/10000000000 : ℝ)*X 1 0+(1871961299/5000000000 : ℝ)*X 1 1+(206804767/1000000000 : ℝ)*X 1 2+(6440685867/10000000000 : ℝ)*X 2 0+(1871961299/5000000000 : ℝ)*X 2 1+(206804767/1000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c316063_s2_s2_20 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_21 : ((-423911079/10000000000 : ℝ)*X 0 0+(5975455217/10000000000 : ℝ)*X 0 1+(168759891/312500000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c316063_s2_s2_21 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_22 : ((6348830857/10000000000 : ℝ)*X 1 0+(-104417467/2500000000 : ℝ)*X 1 1+(2506646859/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c316063_s2_s2_22 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_23 : ((284552779/625000000 : ℝ)*X 2 0+(798744919/1250000000 : ℝ)*X 2 1+(-219404029/2000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c316063_s2_s2_23 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_27 : ((6626196739/10000000000 : ℝ)*X 0 0+(2916660961/10000000000 : ℝ)*X 0 1+(1364190549/5000000000 : ℝ)*X 0 2+(6626196739/10000000000 : ℝ)*X 1 0+(2916660961/10000000000 : ℝ)*X 1 1+(1364190549/5000000000 : ℝ)*X 1 2+(6626196739/10000000000 : ℝ)*X 2 0+(2916660961/10000000000 : ℝ)*X 2 1+(1364190549/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c316063_s2_s2_27 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have ratio_s2_0 : (0 : ℝ) ≤ ((1523/4000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(1523/4000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (30459345779533984570175163159/3135026370062500000000000000000000 : ℝ) := by norm_num
    linear_combination (1556457/1000000000000 : ℝ)*(base50) + (31196609667/200000000000 : ℝ)*(base60) + (4061983130861/1000000000000 : ℝ)*(major_s2_0) + (4061983130861/1000000000000 : ℝ)*(major_s2_1) + (4061983130861/1000000000000 : ℝ)*(major_s2_2) + (19528831/1000000000000 : ℝ)*(sp_s2_0) + (10533979/1000000000000 : ℝ)*(sp_s2_6) + (2916166897507/500000000000 : ℝ)*(sp_s2_7) + (5832323688173/1000000000000 : ℝ)*(sp_s2_8) + (1458081027991/250000000000 : ℝ)*(sp_s2_9) + (143222991851/62500000000 : ℝ)*(sp_s2_13) + (3129567/100000000000 : ℝ)*(sp_s2_14) + (30465671/500000000000 : ℝ)*(sp_s2_15) + (60507551/1000000000000 : ℝ)*(sp_s2_23) + (458315680719/200000000000 : ℝ)*(f.failure) + (1166476923903/200000000000 : ℝ)*(f.sum) + (303775316519827097/4115902406250000000000000000000 : ℝ)*base63 + (234910799180867/330500000000000000000000000 : ℝ)*base65 + (56410080782113/1953500000000000000000000000 : ℝ)*base66 + (195381638088571/2809250000000000000000000000 : ℝ)*base68 + (8940640925963535443/19257904500000000000000000000000 : ℝ)*base71 + (679066174054099/1942300000000000000000000000 : ℝ)*base73 + (1074487299558283/1465125000000000000000000000 : ℝ)*base75 + (99327743269309/364181250000000000000000000 : ℝ)*base77 + (1079306029718026723/4742853812500000000000000000000 : ℝ)*base78 + (12217/20000000000000000 : ℝ)*base86 + (12217/20000000000000000 : ℝ)*base88 + (12217/20000000000000000 : ℝ)*base90 + hcertificate_margin
  have ratio_s2_1 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(2417/6250 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(2417/6250 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (87767864831326232848423595811/13323862072765625000000000000000000 : ℝ) := by norm_num
    linear_combination (2952133/1000000000000 : ℝ)*(base21) + (82603/250000000000 : ℝ)*(base60) + (514445614023/125000000000 : ℝ)*(major_s2_0) + (514445614023/125000000000 : ℝ)*(major_s2_1) + (514445614023/125000000000 : ℝ)*(major_s2_2) + (148331/1000000000000 : ℝ)*(sp_s2_1) + (21179921/1000000000000 : ℝ)*(sp_s2_2) + (28872391/1000000000000 : ℝ)*(sp_s2_7) + (5024677/250000000000 : ℝ)*(sp_s2_8) + (1477323012649/250000000000 : ℝ)*(sp_s2_14) + (1477325168987/250000000000 : ℝ)*(sp_s2_15) + (5909296790933/1000000000000 : ℝ)*(sp_s2_16) + (1160892008951/500000000000 : ℝ)*(sp_s2_20) + (567193/25000000000 : ℝ)*(sp_s2_27) + (1160903352811/500000000000 : ℝ)*(f.failure) + (5909320922987/1000000000000 : ℝ)*(f.sum) + (1441774180906655313/2743934937500000000000000000000 : ℝ)*base62 + (73733080610299/165250000000000000000000000 : ℝ)*base65 + (38679276561957/488375000000000000000000000 : ℝ)*base67 + (1076830954664799/2809250000000000000000000000 : ℝ)*base68 + (909550853180696107/3209650750000000000000000000000 : ℝ)*base71 + (12035028380907/242787500000000000000000000 : ℝ)*base73 + (76025404505691/488375000000000000000000000 : ℝ)*base74 + (113315989077533/485575000000000000000000000 : ℝ)*base77 + (1726286922581838323/18971415250000000000000000000000 : ℝ)*base78 + (19427/50000000000000000 : ℝ)*base87 + (19427/50000000000000000 : ℝ)*base89 + (19427/50000000000000000 : ℝ)*base91 + hcertificate_margin
  have ratio_s2_2 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(18463/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(18463/50000 : ℝ)*X 1 2) := by
    have hcertificate_margin : (0 : ℝ) ≤ (1269314834588011394797689/322815875000000000000000000000 : ℝ) := by norm_num
    linear_combination (184337/62500000000 : ℝ)*(base15) + (210382990233/1000000000000 : ℝ)*(base40) + (477504688071/125000000000 : ℝ)*(major_s2_0) + (477504688071/125000000000 : ℝ)*(major_s2_1) + (477504688071/125000000000 : ℝ)*(major_s2_2) + (18570909/1000000000000 : ℝ)*(sp_s2_0) + (14922999/1000000000000 : ℝ)*(sp_s2_1) + (2165489/500000000000 : ℝ)*(sp_s2_2) + (13148703/1000000000000 : ℝ)*(sp_s2_9) + (483117/25000000000 : ℝ)*(sp_s2_20) + (5484970981611/1000000000000 : ℝ)*(sp_s2_21) + (5484971680129/1000000000000 : ℝ)*(sp_s2_22) + (5484972072839/1000000000000 : ℝ)*(sp_s2_23) + (107753241063/50000000000 : ℝ)*(sp_s2_27) + (2155084145939/1000000000000 : ℝ)*(f.failure) + (137124738813/25000000000 : ℝ)*(f.sum) + (268380832535380887/645631750000000000000000000000 : ℝ)*base62 + (19605792288723/165250000000000000000000000 : ℝ)*base65 + (89689279868789/488375000000000000000000000 : ℝ)*base67 + (16307626955347/82625000000000000000000000 : ℝ)*base68 + (659446839507856861/3209650750000000000000000000000 : ℝ)*base70 + (141955378391263/485575000000000000000000000 : ℝ)*base73 + (113185525707739/976750000000000000000000000 : ℝ)*base74 + (25925562594739/121393750000000000000000000 : ℝ)*base77 + (358359032450906537/2371426906250000000000000000000 : ℝ)*base78 + (90677/100000000000000000 : ℝ)*base86 + (90677/100000000000000000 : ℝ)*base88 + (90677/100000000000000000 : ℝ)*base90 + (1/1000000000000 : ℝ)*base93 + hcertificate_margin
  exact ⟨ratio_s2_0,ratio_s2_1,ratio_s2_2⟩

end HlawkaSchatten.DiagonalCutoff4

theorem solution (p : ℝ) (hpa : (19/4 : ℝ) ≤ p) (hpb : p ≤ (77/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (177257/100000 : ℝ) (173433/100000 : ℝ) (1587/2000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, true, true]])
    (hprev1 : (0 : ℝ) ≤ ((58269/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(58269/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(11721/20000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(11721/20000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(11237/20000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(11237/20000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((1523/4000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(1523/4000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(2417/6250 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(2417/6250 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(18463/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(18463/50000 : ℝ)*X 1 2) := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c316063_s2 p hpa hpb X hX hprev1

#print axioms solution
