-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c304048_s2
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T16:40:24.297399+00:00
-- url     : https://prove2.me/submissions/3f9c0b92-1909-4de7-9712-dcfeb84a57f1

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
theorem collision_support_c304048_s2_s2_0 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ)) (x : Fin 3 → ℝ) :
    (-596396647/2000000000 : ℝ)*x 0 + (2981635423/10000000000 : ℝ)*x 1 + (-208483691/312500000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (596396647/2000000000 : ℝ)^17 ≤ (5137531499743/25000000000000 : ℝ)^13 := by
    have hnat : (596396647 : ℕ)^17*25000000000000^13 ≤ 5137531499743^13*2000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      596396647 2000000000 5137531499743 25000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2981635423/10000000000 : ℝ)^17 ≤ (20546991619107/100000000000000 : ℝ)^13 := by
    have hnat : (2981635423 : ℕ)^17*100000000000000^13 ≤ 20546991619107^13*10000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2981635423 10000000000 20546991619107 100000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (208483691/312500000 : ℝ)^17 ≤ (29451441186301/50000000000000 : ℝ)^13 := by
    have hnat : (208483691 : ℕ)^17*50000000000000^13 ≤ 29451441186301^13*312500000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      208483691 312500000 29451441186301 50000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (17/4 : ℝ)) 17 13 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-596396647/2000000000 : ℝ), (2981635423/10000000000 : ℝ), (-208483691/312500000 : ℝ)] ![(5137531499743/25000000000000 : ℝ), (20546991619107/100000000000000 : ℝ), (29451441186301/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-596396647/2000000000 : ℝ)|^17 ≤ (5137531499743/25000000000000 : ℝ)^13
        have hw : |(-596396647/2000000000 : ℝ)|=(596396647/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2981635423/10000000000 : ℝ)|^17 ≤ (20546991619107/100000000000000 : ℝ)^13
        have hw : |(2981635423/10000000000 : ℝ)|=(2981635423/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-208483691/312500000 : ℝ)|^17 ≤ (29451441186301/50000000000000 : ℝ)^13
        have hw : |(-208483691/312500000 : ℝ)|=(208483691/312500000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304048_s2_s2_2 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ)) (x : Fin 3 → ℝ) :
    (1365589111/2500000000 : ℝ)*x 0 + (43703193/80000000 : ℝ)*x 1 + (1625577687/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1365589111/2500000000 : ℝ)^17 ≤ (5668705652357/12500000000000 : ℝ)^13 := by
    have hnat : (1365589111 : ℕ)^17*12500000000000^13 ≤ 5668705652357^13*2500000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1365589111 2500000000 5668705652357 12500000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (43703193/80000000 : ℝ)^17 ≤ (22677768527639/50000000000000 : ℝ)^13 := by
    have hnat : (43703193 : ℕ)^17*50000000000000^13 ≤ 22677768527639^13*80000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      43703193 80000000 22677768527639 50000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1625577687/10000000000 : ℝ)^17 ≤ (2323704428273/25000000000000 : ℝ)^13 := by
    have hnat : (1625577687 : ℕ)^17*25000000000000^13 ≤ 2323704428273^13*10000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1625577687 10000000000 2323704428273 25000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (17/4 : ℝ)) 17 13 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1365589111/2500000000 : ℝ), (43703193/80000000 : ℝ), (1625577687/10000000000 : ℝ)] ![(5668705652357/12500000000000 : ℝ), (22677768527639/50000000000000 : ℝ), (2323704428273/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1365589111/2500000000 : ℝ)|^17 ≤ (5668705652357/12500000000000 : ℝ)^13
        have hw : |(1365589111/2500000000 : ℝ)|=(1365589111/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(43703193/80000000 : ℝ)|^17 ≤ (22677768527639/50000000000000 : ℝ)^13
        have hw : |(43703193/80000000 : ℝ)|=(43703193/80000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1625577687/10000000000 : ℝ)|^17 ≤ (2323704428273/25000000000000 : ℝ)^13
        have hw : |(1625577687/10000000000 : ℝ)|=(1625577687/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304048_s2_s2_6 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ)) (x : Fin 3 → ℝ) :
    (1028277991/2000000000 : ℝ)*x 0 + (1285475187/2500000000 : ℝ)*x 1 + (-2486139929/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1028277991/2000000000 : ℝ)^17 ≤ (52371168481/125000000000 : ℝ)^13 := by
    have hnat : (1028277991 : ℕ)^17*125000000000^13 ≤ 52371168481^13*2000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1028277991 2000000000 52371168481 125000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1285475187/2500000000 : ℝ)^17 ≤ (41902378041927/100000000000000 : ℝ)^13 := by
    have hnat : (1285475187 : ℕ)^17*100000000000000^13 ≤ 41902378041927^13*2500000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1285475187 2500000000 41902378041927 100000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2486139929/10000000000 : ℝ)^17 ≤ (16200687167641/100000000000000 : ℝ)^13 := by
    have hnat : (2486139929 : ℕ)^17*100000000000000^13 ≤ 16200687167641^13*10000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2486139929 10000000000 16200687167641 100000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (17/4 : ℝ)) 17 13 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1028277991/2000000000 : ℝ), (1285475187/2500000000 : ℝ), (-2486139929/10000000000 : ℝ)] ![(52371168481/125000000000 : ℝ), (41902378041927/100000000000000 : ℝ), (16200687167641/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1028277991/2000000000 : ℝ)|^17 ≤ (52371168481/125000000000 : ℝ)^13
        have hw : |(1028277991/2000000000 : ℝ)|=(1028277991/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1285475187/2500000000 : ℝ)|^17 ≤ (41902378041927/100000000000000 : ℝ)^13
        have hw : |(1285475187/2500000000 : ℝ)|=(1285475187/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2486139929/10000000000 : ℝ)|^17 ≤ (16200687167641/100000000000000 : ℝ)^13
        have hw : |(-2486139929/10000000000 : ℝ)|=(2486139929/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304048_s2_s2_7 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ)) (x : Fin 3 → ℝ) :
    (-2667836339/10000000000 : ℝ)*x 0 + (2284461031/10000000000 : ℝ)*x 1 + (-371164893/500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2667836339/10000000000 : ℝ)^17 ≤ (1776612767771/10000000000000 : ℝ)^13 := by
    have hnat : (2667836339 : ℕ)^17*10000000000000^13 ≤ 1776612767771^13*10000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2667836339 10000000000 1776612767771 10000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2284461031/10000000000 : ℝ)^17 ≤ (3625988783951/25000000000000 : ℝ)^13 := by
    have hnat : (2284461031 : ℕ)^17*25000000000000^13 ≤ 3625988783951^13*10000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2284461031 10000000000 3625988783951 25000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (371164893/500000000 : ℝ)^17 ≤ (67729917173463/100000000000000 : ℝ)^13 := by
    have hnat : (371164893 : ℕ)^17*100000000000000^13 ≤ 67729917173463^13*500000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      371164893 500000000 67729917173463 100000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (17/4 : ℝ)) 17 13 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-2667836339/10000000000 : ℝ), (2284461031/10000000000 : ℝ), (-371164893/500000000 : ℝ)] ![(1776612767771/10000000000000 : ℝ), (3625988783951/25000000000000 : ℝ), (67729917173463/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-2667836339/10000000000 : ℝ)|^17 ≤ (1776612767771/10000000000000 : ℝ)^13
        have hw : |(-2667836339/10000000000 : ℝ)|=(2667836339/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2284461031/10000000000 : ℝ)|^17 ≤ (3625988783951/25000000000000 : ℝ)^13
        have hw : |(2284461031/10000000000 : ℝ)|=(2284461031/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-371164893/500000000 : ℝ)|^17 ≤ (67729917173463/100000000000000 : ℝ)^13
        have hw : |(-371164893/500000000 : ℝ)|=(371164893/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304048_s2_s2_8 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ)) (x : Fin 3 → ℝ) :
    (1749824427/5000000000 : ℝ)*x 0 + (-1498369917/5000000000 : ℝ)*x 1 + (-3120446171/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1749824427/5000000000 : ℝ)^17 ≤ (316689978539/1250000000000 : ℝ)^13 := by
    have hnat : (1749824427 : ℕ)^17*1250000000000^13 ≤ 316689978539^13*5000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1749824427 5000000000 316689978539 1250000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1498369917/5000000000 : ℝ)^17 ≤ (10341605830841/50000000000000 : ℝ)^13 := by
    have hnat : (1498369917 : ℕ)^17*50000000000000^13 ≤ 10341605830841^13*5000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1498369917 5000000000 10341605830841 50000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3120446171/5000000000 : ℝ)^17 ≤ (26990795022689/50000000000000 : ℝ)^13 := by
    have hnat : (3120446171 : ℕ)^17*50000000000000^13 ≤ 26990795022689^13*5000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3120446171 5000000000 26990795022689 50000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (17/4 : ℝ)) 17 13 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1749824427/5000000000 : ℝ), (-1498369917/5000000000 : ℝ), (-3120446171/5000000000 : ℝ)] ![(316689978539/1250000000000 : ℝ), (10341605830841/50000000000000 : ℝ), (26990795022689/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1749824427/5000000000 : ℝ)|^17 ≤ (316689978539/1250000000000 : ℝ)^13
        have hw : |(1749824427/5000000000 : ℝ)|=(1749824427/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1498369917/5000000000 : ℝ)|^17 ≤ (10341605830841/50000000000000 : ℝ)^13
        have hw : |(-1498369917/5000000000 : ℝ)|=(1498369917/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-3120446171/5000000000 : ℝ)|^17 ≤ (26990795022689/50000000000000 : ℝ)^13
        have hw : |(-3120446171/5000000000 : ℝ)|=(3120446171/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304048_s2_s2_9 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ)) (x : Fin 3 → ℝ) :
    (2476141199/5000000000 : ℝ)*x 0 + (1299996039/2000000000 : ℝ)*x 1 + (357565113/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2476141199/5000000000 : ℝ)^17 ≤ (19946622843221/50000000000000 : ℝ)^13 := by
    have hnat : (2476141199 : ℕ)^17*50000000000000^13 ≤ 19946622843221^13*5000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2476141199 5000000000 19946622843221 50000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1299996039/2000000000 : ℝ)^17 ≤ (7116337195389/12500000000000 : ℝ)^13 := by
    have hnat : (1299996039 : ℕ)^17*12500000000000^13 ≤ 7116337195389^13*2000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1299996039 2000000000 7116337195389 12500000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (357565113/5000000000 : ℝ)^17 ≤ (794014185647/25000000000000 : ℝ)^13 := by
    have hnat : (357565113 : ℕ)^17*25000000000000^13 ≤ 794014185647^13*5000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      357565113 5000000000 794014185647 25000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (17/4 : ℝ)) 17 13 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2476141199/5000000000 : ℝ), (1299996039/2000000000 : ℝ), (357565113/5000000000 : ℝ)] ![(19946622843221/50000000000000 : ℝ), (7116337195389/12500000000000 : ℝ), (794014185647/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2476141199/5000000000 : ℝ)|^17 ≤ (19946622843221/50000000000000 : ℝ)^13
        have hw : |(2476141199/5000000000 : ℝ)|=(2476141199/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1299996039/2000000000 : ℝ)|^17 ≤ (7116337195389/12500000000000 : ℝ)^13
        have hw : |(1299996039/2000000000 : ℝ)|=(1299996039/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(357565113/5000000000 : ℝ)|^17 ≤ (794014185647/25000000000000 : ℝ)^13
        have hw : |(357565113/5000000000 : ℝ)|=(357565113/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304048_s2_s2_12 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ)) (x : Fin 3 → ℝ) :
    (1214851759/2500000000 : ℝ)*x 0 + (1594519807/2500000000 : ℝ)*x 1 + (-1094910179/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1214851759/2500000000 : ℝ)^17 ≤ (608089339467/1562500000000 : ℝ)^13 := by
    have hnat : (1214851759 : ℕ)^17*1562500000000^13 ≤ 608089339467^13*2500000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1214851759 2500000000 608089339467 1562500000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1594519807/2500000000 : ℝ)^17 ≤ (55538544924449/100000000000000 : ℝ)^13 := by
    have hnat : (1594519807 : ℕ)^17*100000000000000^13 ≤ 55538544924449^13*2500000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1594519807 2500000000 55538544924449 100000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1094910179/10000000000 : ℝ)^17 ≤ (5543737335553/100000000000000 : ℝ)^13 := by
    have hnat : (1094910179 : ℕ)^17*100000000000000^13 ≤ 5543737335553^13*10000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1094910179 10000000000 5543737335553 100000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (17/4 : ℝ)) 17 13 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1214851759/2500000000 : ℝ), (1594519807/2500000000 : ℝ), (-1094910179/10000000000 : ℝ)] ![(608089339467/1562500000000 : ℝ), (55538544924449/100000000000000 : ℝ), (5543737335553/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1214851759/2500000000 : ℝ)|^17 ≤ (608089339467/1562500000000 : ℝ)^13
        have hw : |(1214851759/2500000000 : ℝ)|=(1214851759/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1594519807/2500000000 : ℝ)|^17 ≤ (55538544924449/100000000000000 : ℝ)^13
        have hw : |(1594519807/2500000000 : ℝ)|=(1594519807/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1094910179/10000000000 : ℝ)|^17 ≤ (5543737335553/100000000000000 : ℝ)^13
        have hw : |(-1094910179/10000000000 : ℝ)|=(1094910179/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304048_s2_s2_13 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ)) (x : Fin 3 → ℝ) :
    (-228479913/1000000000 : ℝ)*x 0 + (2667512467/10000000000 : ℝ)*x 1 + (-7423298969/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (228479913/1000000000 : ℝ)^17 ≤ (2901352452529/20000000000000 : ℝ)^13 := by
    have hnat : (228479913 : ℕ)^17*20000000000000^13 ≤ 2901352452529^13*1000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      228479913 1000000000 2901352452529 20000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2667512467/10000000000 : ℝ)^17 ≤ (177633073183/1000000000000 : ℝ)^13 := by
    have hnat : (2667512467 : ℕ)^17*1000000000000^13 ≤ 177633073183^13*10000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2667512467 10000000000 177633073183 1000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (7423298969/10000000000 : ℝ)^17 ≤ (1693248260133/2500000000000 : ℝ)^13 := by
    have hnat : (7423298969 : ℕ)^17*2500000000000^13 ≤ 1693248260133^13*10000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      7423298969 10000000000 1693248260133 2500000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (17/4 : ℝ)) 17 13 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-228479913/1000000000 : ℝ), (2667512467/10000000000 : ℝ), (-7423298969/10000000000 : ℝ)] ![(2901352452529/20000000000000 : ℝ), (177633073183/1000000000000 : ℝ), (1693248260133/2500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-228479913/1000000000 : ℝ)|^17 ≤ (2901352452529/20000000000000 : ℝ)^13
        have hw : |(-228479913/1000000000 : ℝ)|=(228479913/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2667512467/10000000000 : ℝ)|^17 ≤ (177633073183/1000000000000 : ℝ)^13
        have hw : |(2667512467/10000000000 : ℝ)|=(2667512467/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-7423298969/10000000000 : ℝ)|^17 ≤ (1693248260133/2500000000000 : ℝ)^13
        have hw : |(-7423298969/10000000000 : ℝ)|=(7423298969/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304048_s2_s2_14 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ)) (x : Fin 3 → ℝ) :
    (187323871/625000000 : ℝ)*x 0 + (-3499222349/10000000000 : ℝ)*x 1 + (-156022413/250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (187323871/625000000 : ℝ)^17 ≤ (10343600986779/50000000000000 : ℝ)^13 := by
    have hnat : (187323871 : ℕ)^17*50000000000000^13 ≤ 10343600986779^13*625000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      187323871 625000000 10343600986779 50000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3499222349/10000000000 : ℝ)^17 ≤ (25331160700801/100000000000000 : ℝ)^13 := by
    have hnat : (3499222349 : ℕ)^17*100000000000000^13 ≤ 25331160700801^13*10000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3499222349 10000000000 25331160700801 100000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (156022413/250000000 : ℝ)^17 ≤ (53981637303127/100000000000000 : ℝ)^13 := by
    have hnat : (156022413 : ℕ)^17*100000000000000^13 ≤ 53981637303127^13*250000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      156022413 250000000 53981637303127 100000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (17/4 : ℝ)) 17 13 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(187323871/625000000 : ℝ), (-3499222349/10000000000 : ℝ), (-156022413/250000000 : ℝ)] ![(10343600986779/50000000000000 : ℝ), (25331160700801/100000000000000 : ℝ), (53981637303127/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(187323871/625000000 : ℝ)|^17 ≤ (10343600986779/50000000000000 : ℝ)^13
        have hw : |(187323871/625000000 : ℝ)|=(187323871/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-3499222349/10000000000 : ℝ)|^17 ≤ (25331160700801/100000000000000 : ℝ)^13
        have hw : |(-3499222349/10000000000 : ℝ)|=(3499222349/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-156022413/250000000 : ℝ)|^17 ≤ (53981637303127/100000000000000 : ℝ)^13
        have hw : |(-156022413/250000000 : ℝ)|=(156022413/250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304048_s2_s2_15 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ)) (x : Fin 3 → ℝ) :
    (3249726169/5000000000 : ℝ)*x 0 + (309553571/625000000 : ℝ)*x 1 + (715128723/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (3249726169/5000000000 : ℝ)^17 ≤ (56924651803153/100000000000000 : ℝ)^13 := by
    have hnat : (3249726169 : ℕ)^17*100000000000000^13 ≤ 56924651803153^13*5000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3249726169 5000000000 56924651803153 100000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (309553571/625000000 : ℝ)^17 ≤ (2493706260713/6250000000000 : ℝ)^13 := by
    have hnat : (309553571 : ℕ)^17*6250000000000^13 ≤ 2493706260713^13*625000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      309553571 625000000 2493706260713 6250000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (715128723/10000000000 : ℝ)^17 ≤ (3176048013527/100000000000000 : ℝ)^13 := by
    have hnat : (715128723 : ℕ)^17*100000000000000^13 ≤ 3176048013527^13*10000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      715128723 10000000000 3176048013527 100000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (17/4 : ℝ)) 17 13 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(3249726169/5000000000 : ℝ), (309553571/625000000 : ℝ), (715128723/10000000000 : ℝ)] ![(56924651803153/100000000000000 : ℝ), (2493706260713/6250000000000 : ℝ), (3176048013527/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(3249726169/5000000000 : ℝ)|^17 ≤ (56924651803153/100000000000000 : ℝ)^13
        have hw : |(3249726169/5000000000 : ℝ)|=(3249726169/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(309553571/625000000 : ℝ)|^17 ≤ (2493706260713/6250000000000 : ℝ)^13
        have hw : |(309553571/625000000 : ℝ)|=(309553571/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(715128723/10000000000 : ℝ)|^17 ≤ (3176048013527/100000000000000 : ℝ)^13
        have hw : |(715128723/10000000000 : ℝ)|=(715128723/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304048_s2_s2_18 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ)) (x : Fin 3 → ℝ) :
    (6377561949/10000000000 : ℝ)*x 0 + (607496439/1250000000 : ℝ)*x 1 + (-1094906909/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (6377561949/10000000000 : ℝ)^17 ≤ (55532654730633/100000000000000 : ℝ)^13 := by
    have hnat : (6377561949 : ℕ)^17*100000000000000^13 ≤ 55532654730633^13*10000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6377561949 10000000000 55532654730633 100000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (607496439/1250000000 : ℝ)^17 ≤ (38923629568959/100000000000000 : ℝ)^13 := by
    have hnat : (607496439 : ℕ)^17*100000000000000^13 ≤ 38923629568959^13*1250000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      607496439 1250000000 38923629568959 100000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1094906909/10000000000 : ℝ)^17 ≤ (5543715684587/100000000000000 : ℝ)^13 := by
    have hnat : (1094906909 : ℕ)^17*100000000000000^13 ≤ 5543715684587^13*10000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1094906909 10000000000 5543715684587 100000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (17/4 : ℝ)) 17 13 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(6377561949/10000000000 : ℝ), (607496439/1250000000 : ℝ), (-1094906909/10000000000 : ℝ)] ![(55532654730633/100000000000000 : ℝ), (38923629568959/100000000000000 : ℝ), (5543715684587/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(6377561949/10000000000 : ℝ)|^17 ≤ (55532654730633/100000000000000 : ℝ)^13
        have hw : |(6377561949/10000000000 : ℝ)|=(6377561949/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(607496439/1250000000 : ℝ)|^17 ≤ (38923629568959/100000000000000 : ℝ)^13
        have hw : |(607496439/1250000000 : ℝ)|=(607496439/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1094906909/10000000000 : ℝ)|^17 ≤ (5543715684587/100000000000000 : ℝ)^13
        have hw : |(-1094906909/10000000000 : ℝ)|=(1094906909/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304048_s2_s2_19 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ)) (x : Fin 3 → ℝ) :
    (-685393633/2000000000 : ℝ)*x 0 + (70313801/312500000 : ℝ)*x 1 + (-6863683343/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (685393633/2000000000 : ℝ)^17 ≤ (12324675134451/50000000000000 : ℝ)^13 := by
    have hnat : (685393633 : ℕ)^17*50000000000000^13 ≤ 12324675134451^13*2000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      685393633 2000000000 12324675134451 50000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (70313801/312500000 : ℝ)^17 ≤ (3554713299643/25000000000000 : ℝ)^13 := by
    have hnat : (70313801 : ℕ)^17*25000000000000^13 ≤ 3554713299643^13*312500000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      70313801 312500000 3554713299643 25000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (6863683343/10000000000 : ℝ)^17 ≤ (61131796506683/100000000000000 : ℝ)^13 := by
    have hnat : (6863683343 : ℕ)^17*100000000000000^13 ≤ 61131796506683^13*10000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6863683343 10000000000 61131796506683 100000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (17/4 : ℝ)) 17 13 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-685393633/2000000000 : ℝ), (70313801/312500000 : ℝ), (-6863683343/10000000000 : ℝ)] ![(12324675134451/50000000000000 : ℝ), (3554713299643/25000000000000 : ℝ), (61131796506683/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-685393633/2000000000 : ℝ)|^17 ≤ (12324675134451/50000000000000 : ℝ)^13
        have hw : |(-685393633/2000000000 : ℝ)|=(685393633/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(70313801/312500000 : ℝ)|^17 ≤ (3554713299643/25000000000000 : ℝ)^13
        have hw : |(70313801/312500000 : ℝ)|=(70313801/312500000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-6863683343/10000000000 : ℝ)|^17 ≤ (61131796506683/100000000000000 : ℝ)^13
        have hw : |(-6863683343/10000000000 : ℝ)|=(6863683343/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304048_s2_s2_20 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ)) (x : Fin 3 → ℝ) :
    (2691131/7812500 : ℝ)*x 0 + (-1155193007/2500000000 : ℝ)*x 1 + (-4843061869/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2691131/7812500 : ℝ)^17 ≤ (4963154816397/20000000000000 : ℝ)^13 := by
    have hnat : (2691131 : ℕ)^17*20000000000000^13 ≤ 4963154816397^13*7812500^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2691131 7812500 4963154816397 20000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1155193007/2500000000 : ℝ)^17 ≤ (36437601880627/100000000000000 : ℝ)^13 := by
    have hnat : (1155193007 : ℕ)^17*100000000000000^13 ≤ 36437601880627^13*2500000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1155193007 2500000000 36437601880627 100000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4843061869/10000000000 : ℝ)^17 ≤ (38746624015123/100000000000000 : ℝ)^13 := by
    have hnat : (4843061869 : ℕ)^17*100000000000000^13 ≤ 38746624015123^13*10000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4843061869 10000000000 38746624015123 100000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (17/4 : ℝ)) 17 13 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2691131/7812500 : ℝ), (-1155193007/2500000000 : ℝ), (-4843061869/10000000000 : ℝ)] ![(4963154816397/20000000000000 : ℝ), (36437601880627/100000000000000 : ℝ), (38746624015123/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2691131/7812500 : ℝ)|^17 ≤ (4963154816397/20000000000000 : ℝ)^13
        have hw : |(2691131/7812500 : ℝ)|=(2691131/7812500 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1155193007/2500000000 : ℝ)|^17 ≤ (36437601880627/100000000000000 : ℝ)^13
        have hw : |(-1155193007/2500000000 : ℝ)|=(1155193007/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-4843061869/10000000000 : ℝ)|^17 ≤ (38746624015123/100000000000000 : ℝ)^13
        have hw : |(-4843061869/10000000000 : ℝ)|=(4843061869/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304048_s2_s2_21 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ)) (x : Fin 3 → ℝ) :
    (2843792917/5000000000 : ℝ)*x 0 + (1078841797/2000000000 : ℝ)*x 1 + (695315097/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2843792917/5000000000 : ℝ)^17 ≤ (47810268590699/100000000000000 : ℝ)^13 := by
    have hnat : (2843792917 : ℕ)^17*100000000000000^13 ≤ 47810268590699^13*5000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2843792917 5000000000 47810268590699 100000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1078841797/2000000000 : ℝ)^17 ≤ (4461121015921/10000000000000 : ℝ)^13 := by
    have hnat : (1078841797 : ℕ)^17*10000000000000^13 ≤ 4461121015921^13*2000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1078841797 2000000000 4461121015921 10000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (695315097/5000000000 : ℝ)^17 ≤ (3789260615391/50000000000000 : ℝ)^13 := by
    have hnat : (695315097 : ℕ)^17*50000000000000^13 ≤ 3789260615391^13*5000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      695315097 5000000000 3789260615391 50000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (17/4 : ℝ)) 17 13 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2843792917/5000000000 : ℝ), (1078841797/2000000000 : ℝ), (695315097/5000000000 : ℝ)] ![(47810268590699/100000000000000 : ℝ), (4461121015921/10000000000000 : ℝ), (3789260615391/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2843792917/5000000000 : ℝ)|^17 ≤ (47810268590699/100000000000000 : ℝ)^13
        have hw : |(2843792917/5000000000 : ℝ)|=(2843792917/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1078841797/2000000000 : ℝ)|^17 ≤ (4461121015921/10000000000000 : ℝ)^13
        have hw : |(1078841797/2000000000 : ℝ)|=(1078841797/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(695315097/5000000000 : ℝ)|^17 ≤ (3789260615391/50000000000000 : ℝ)^13
        have hw : |(695315097/5000000000 : ℝ)|=(695315097/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304048_s2_s2_25 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ)) (x : Fin 3 → ℝ) :
    (3437428643/10000000000 : ℝ)*x 0 + (1078841797/2000000000 : ℝ)*x 1 + (-1264803/3125000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (3437428643/10000000000 : ℝ)^17 ≤ (24747786790551/100000000000000 : ℝ)^13 := by
    have hnat : (3437428643 : ℕ)^17*100000000000000^13 ≤ 24747786790551^13*10000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3437428643 10000000000 24747786790551 100000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1078841797/2000000000 : ℝ)^17 ≤ (4461121015921/10000000000000 : ℝ)^13 := by
    have hnat : (1078841797 : ℕ)^17*10000000000000^13 ≤ 4461121015921^13*2000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1078841797 2000000000 4461121015921 10000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1264803/3125000 : ℝ)^17 ≤ (15320501514723/50000000000000 : ℝ)^13 := by
    have hnat : (1264803 : ℕ)^17*50000000000000^13 ≤ 15320501514723^13*3125000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1264803 3125000 15320501514723 50000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (17/4 : ℝ)) 17 13 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(3437428643/10000000000 : ℝ), (1078841797/2000000000 : ℝ), (-1264803/3125000 : ℝ)] ![(24747786790551/100000000000000 : ℝ), (4461121015921/10000000000000 : ℝ), (15320501514723/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(3437428643/10000000000 : ℝ)|^17 ≤ (24747786790551/100000000000000 : ℝ)^13
        have hw : |(3437428643/10000000000 : ℝ)|=(3437428643/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1078841797/2000000000 : ℝ)|^17 ≤ (4461121015921/10000000000000 : ℝ)^13
        have hw : |(1078841797/2000000000 : ℝ)|=(1078841797/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1264803/3125000 : ℝ)|^17 ≤ (15320501514723/50000000000000 : ℝ)^13
        have hw : |(-1264803/3125000 : ℝ)|=(1264803/3125000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_c304048_s2 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (18959/12500 : ℝ) (187821/100000 : ℝ) (76617/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![false, false, false]])
    (hprev1 : (0 : ℝ) ≤ ((35901/50000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(35901/50000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(71767/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(71767/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(-15581/100000 : ℝ)*X 0 2+(1 : ℝ)*X 1 0+(-15581/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((5537/12500 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(5537/12500 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(44293/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(44293/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(-2317/25000 : ℝ)*X 0 2+(1 : ℝ)*X 1 0+(-2317/25000 : ℝ)*X 1 2) := by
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
  have main2 : (76617/100000 : ℝ)*P 2 ≤ ((-1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.main 2
    change (76617/100000 : ℝ)*P 2 ≤ ((-1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order2 : 0 ≤ ((-1 : ℝ)*(X 0 1+X 1 1)) ∧ ((-1 : ℝ)*(X 0 1+X 1 1)) ≤ ((-1 : ℝ)*(X 0 0+X 1 0)) ∧ ((-1 : ℝ)*(X 0 0+X 1 0)) ≤ ((-1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.ordered 2
    change 0 ≤ ((-1 : ℝ)*pair X 2 1) ∧ ((-1 : ℝ)*pair X 2 1) ≤ ((-1 : ℝ)*pair X 2 0) ∧ ((-1 : ℝ)*pair X 2 0) ≤ ((-1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have base5 : ((1 : ℝ)*N 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 2]
  have base21 : ((1 : ℝ)*X 2 0+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    linarith only [(f.coord 2 0).2]
  have base39 : ((-1 : ℝ)*X 1 2+(-1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order0.1]
  have base49 : ((1 : ℝ)*X 0 2+(1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order1.1]
  have base50 : ((-1 : ℝ)*X 0 0+(-1 : ℝ)*X 0 2+(-1 : ℝ)*X 2 0+(-1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order1.2.1]
  have base59 : ((1 : ℝ)*X 0 1+(1 : ℝ)*X 1 1) ≤ (0 : ℝ) := by
    linarith only [order2.1]
  have base60 : ((1 : ℝ)*X 0 0+(-1 : ℝ)*X 0 1+(1 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1) ≤ (0 : ℝ) := by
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
  have s2_pow0 : (35901/50000 : ℝ) ^ (33/8 : ℝ) ≤ (25501353607876792359/100000000000000000000 : ℝ) := by
    have hpowers : (35901/50000 : ℝ)^33 ≤ (25501353607876792359/100000000000000000000 : ℝ)^8 := by
      have hnat : (35901 : ℕ)^33*100000000000000000000^8 ≤ 25501353607876792359^8*50000^33 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        35901 50000 25501353607876792359 100000000000000000000 33 8 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (35901/50000 : ℝ)) (X := (25501353607876792359/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have s2_corner0a : (125501353607876792359/100000000000000000000 : ℝ) ≤ (13207626502953/12500000000000 : ℝ) ^ (33/8 : ℝ) := by
    have hpowers : (125501353607876792359/100000000000000000000 : ℝ)^8 ≤ (13207626502953/12500000000000 : ℝ)^33 := by
      have hnat : (125501353607876792359 : ℕ)^8*12500000000000^33 ≤ 13207626502953^33*100000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        125501353607876792359 100000000000000000000 13207626502953 12500000000000 8 33 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (13207626502953/12500000000000 : ℝ)) (X := (125501353607876792359/100000000000000000000 : ℝ)) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have s2_corner0b : (75501353607876792359/50000000000000000000 : ℝ) ≤ (2210142287057539/2000000000000000 : ℝ) ^ (33/8 : ℝ) := by
    have hpowers : (75501353607876792359/50000000000000000000 : ℝ)^8 ≤ (2210142287057539/2000000000000000 : ℝ)^33 := by
      have hnat : (75501353607876792359 : ℕ)^8*2000000000000000^33 ≤ 2210142287057539^33*50000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        75501353607876792359 50000000000000000000 2210142287057539 2000000000000000 8 33 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2210142287057539/2000000000000000 : ℝ)) (X := (75501353607876792359/50000000000000000000 : ℝ)) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have major_s2_0 : P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0))+(707626502953/8975250000000 : ℝ)*((1 : ℝ)*(X 1 1+X 2 1))+(96922046585059/1436040000000000 : ℝ)*((1 : ℝ)*(X 1 2+X 2 2)) := by
    have hh := chart_majorant (a := (33/8 : ℝ)) (rho := (35901/50000 : ℝ)) (alpha := (707626502953/8975250000000 : ℝ)) (beta := (96922046585059/1436040000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s2_pow0,s2_corner0a]) (by linarith only [s2_pow0,s2_corner0b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![false, false, false]] hX 0 (by
        change ((1 : ℝ)*pair X 0 1) ≤ (35901/50000 : ℝ)*((1 : ℝ)*pair X 0 0)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s1_0])
    change lpNorm p (pair X 0) ≤ ((1 : ℝ)*pair X 0 0)+(707626502953/8975250000000 : ℝ)*((1 : ℝ)*pair X 0 1)+(96922046585059/1436040000000000 : ℝ)*((1 : ℝ)*pair X 0 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s2_pow1 : (71767/100000 : ℝ) ^ (33/8 : ℝ) ≤ (25450116111573093221/100000000000000000000 : ℝ) := by
    have hpowers : (71767/100000 : ℝ)^33 ≤ (25450116111573093221/100000000000000000000 : ℝ)^8 := by
      have hnat : (71767 : ℕ)^33*100000000000000000000^8 ≤ 25450116111573093221^8*100000^33 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        71767 100000 25450116111573093221 100000000000000000000 33 8 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (71767/100000 : ℝ)) (X := (25450116111573093221/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have s2_corner1a : (125450116111573093221/100000000000000000000 : ℝ) ≤ (10565055284751779/10000000000000000 : ℝ) ^ (33/8 : ℝ) := by
    have hpowers : (125450116111573093221/100000000000000000000 : ℝ)^8 ≤ (10565055284751779/10000000000000000 : ℝ)^33 := by
      have hnat : (125450116111573093221 : ℕ)^8*10000000000000000^33 ≤ 10565055284751779^33*100000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        125450116111573093221 100000000000000000000 10565055284751779 10000000000000000 8 33 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10565055284751779/10000000000000000 : ℝ)) (X := (125450116111573093221/100000000000000000000 : ℝ)) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have s2_corner1b : (75450116111573093221/50000000000000000000 : ℝ) ≤ (5524446472227339/5000000000000000 : ℝ) ^ (33/8 : ℝ) := by
    have hpowers : (75450116111573093221/50000000000000000000 : ℝ)^8 ≤ (5524446472227339/5000000000000000 : ℝ)^33 := by
      have hnat : (75450116111573093221 : ℕ)^8*5000000000000000^33 ≤ 5524446472227339^33*50000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        75450116111573093221 50000000000000000000 5524446472227339 5000000000000000 8 33 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5524446472227339/5000000000000000 : ℝ)) (X := (75450116111573093221/50000000000000000000 : ℝ)) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have major_s2_1 : P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1))+(565055284751779/7176700000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 2 0))+(483837659702899/7176700000000000 : ℝ)*((-1 : ℝ)*(X 0 2+X 2 2)) := by
    have hh := chart_majorant (a := (33/8 : ℝ)) (rho := (71767/100000 : ℝ)) (alpha := (565055284751779/7176700000000000 : ℝ)) (beta := (483837659702899/7176700000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s2_pow1,s2_corner1a]) (by linarith only [s2_pow1,s2_corner1b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![false, false, false]] hX 1 (by
        change ((1 : ℝ)*pair X 1 0) ≤ (71767/100000 : ℝ)*((1 : ℝ)*pair X 1 1)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s1_1])
    change lpNorm p (pair X 1) ≤ ((1 : ℝ)*pair X 1 1)+(565055284751779/7176700000000000 : ℝ)*((1 : ℝ)*pair X 1 0)+(483837659702899/7176700000000000 : ℝ)*((-1 : ℝ)*pair X 1 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s2_pow2 : (15581/100000 : ℝ) ^ (33/8 : ℝ) ≤ (9342986512171889/20000000000000000000 : ℝ) := by
    have hpowers : (15581/100000 : ℝ)^33 ≤ (9342986512171889/20000000000000000000 : ℝ)^8 := by
      have hnat : (15581 : ℕ)^33*20000000000000000000^8 ≤ 9342986512171889^8*100000^33 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        15581 100000 9342986512171889 20000000000000000000 33 8 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (15581/100000 : ℝ)) (X := (9342986512171889/20000000000000000000 : ℝ)) (by norm_num) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have s2_corner2a : (20009342986512171889/20000000000000000000 : ℝ) ≤ (10001132282874951/10000000000000000 : ℝ) ^ (33/8 : ℝ) := by
    have hpowers : (20009342986512171889/20000000000000000000 : ℝ)^8 ≤ (10001132282874951/10000000000000000 : ℝ)^33 := by
      have hnat : (20009342986512171889 : ℕ)^8*10000000000000000^33 ≤ 10001132282874951^33*20000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        20009342986512171889 20000000000000000000 10001132282874951 10000000000000000 8 33 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10001132282874951/10000000000000000 : ℝ)) (X := (20009342986512171889/20000000000000000000 : ℝ)) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have s2_corner2b : (10009342986512171889/10000000000000000000 : ℝ) ≤ (10002264165291773/10000000000000000 : ℝ) ^ (33/8 : ℝ) := by
    have hpowers : (10009342986512171889/10000000000000000000 : ℝ)^8 ≤ (10002264165291773/10000000000000000 : ℝ)^33 := by
      have hnat : (10009342986512171889 : ℕ)^8*10000000000000000^33 ≤ 10002264165291773^33*10000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        10009342986512171889 10000000000000000000 10002264165291773 10000000000000000 8 33 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10002264165291773/10000000000000000 : ℝ)) (X := (10009342986512171889/10000000000000000000 : ℝ)) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have major_s2_2 : P 2 ≤ ((-1 : ℝ)*(X 0 2+X 1 2))+(1132282874951/1558100000000000 : ℝ)*((-1 : ℝ)*(X 0 0+X 1 0))+(565941208411/779050000000000 : ℝ)*((-1 : ℝ)*(X 0 1+X 1 1)) := by
    have hh := chart_majorant (a := (33/8 : ℝ)) (rho := (15581/100000 : ℝ)) (alpha := (1132282874951/1558100000000000 : ℝ)) (beta := (565941208411/779050000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s2_pow2,s2_corner2a]) (by linarith only [s2_pow2,s2_corner2b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![false, false, false]] hX 2 (by
        change ((-1 : ℝ)*pair X 2 0) ≤ (15581/100000 : ℝ)*((-1 : ℝ)*pair X 2 2)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s1_2])
    change lpNorm p (pair X 2) ≤ ((-1 : ℝ)*pair X 2 2)+(1132282874951/1558100000000000 : ℝ)*((-1 : ℝ)*pair X 2 0)+(565941208411/779050000000000 : ℝ)*((-1 : ℝ)*pair X 2 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have sp_s2_0 : ((-596396647/2000000000 : ℝ)*X 0 0+(2981635423/10000000000 : ℝ)*X 0 1+(-208483691/312500000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c304048_s2_s2_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_2 : ((1365589111/2500000000 : ℝ)*X 2 0+(43703193/80000000 : ℝ)*X 2 1+(1625577687/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c304048_s2_s2_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_6 : ((1028277991/2000000000 : ℝ)*X 0 0+(1285475187/2500000000 : ℝ)*X 0 1+(-2486139929/10000000000 : ℝ)*X 0 2+(1028277991/2000000000 : ℝ)*X 1 0+(1285475187/2500000000 : ℝ)*X 1 1+(-2486139929/10000000000 : ℝ)*X 1 2+(1028277991/2000000000 : ℝ)*X 2 0+(1285475187/2500000000 : ℝ)*X 2 1+(-2486139929/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c304048_s2_s2_6 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_7 : ((-2667836339/10000000000 : ℝ)*X 0 0+(2284461031/10000000000 : ℝ)*X 0 1+(-371164893/500000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c304048_s2_s2_7 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_8 : ((1749824427/5000000000 : ℝ)*X 1 0+(-1498369917/5000000000 : ℝ)*X 1 1+(-3120446171/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c304048_s2_s2_8 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_9 : ((2476141199/5000000000 : ℝ)*X 2 0+(1299996039/2000000000 : ℝ)*X 2 1+(357565113/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c304048_s2_s2_9 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_12 : ((1214851759/2500000000 : ℝ)*X 0 0+(1594519807/2500000000 : ℝ)*X 0 1+(-1094910179/10000000000 : ℝ)*X 0 2+(1214851759/2500000000 : ℝ)*X 1 0+(1594519807/2500000000 : ℝ)*X 1 1+(-1094910179/10000000000 : ℝ)*X 1 2+(1214851759/2500000000 : ℝ)*X 2 0+(1594519807/2500000000 : ℝ)*X 2 1+(-1094910179/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c304048_s2_s2_12 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_13 : ((-228479913/1000000000 : ℝ)*X 0 0+(2667512467/10000000000 : ℝ)*X 0 1+(-7423298969/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c304048_s2_s2_13 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_14 : ((187323871/625000000 : ℝ)*X 1 0+(-3499222349/10000000000 : ℝ)*X 1 1+(-156022413/250000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c304048_s2_s2_14 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_15 : ((3249726169/5000000000 : ℝ)*X 2 0+(309553571/625000000 : ℝ)*X 2 1+(715128723/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c304048_s2_s2_15 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_18 : ((6377561949/10000000000 : ℝ)*X 0 0+(607496439/1250000000 : ℝ)*X 0 1+(-1094906909/10000000000 : ℝ)*X 0 2+(6377561949/10000000000 : ℝ)*X 1 0+(607496439/1250000000 : ℝ)*X 1 1+(-1094906909/10000000000 : ℝ)*X 1 2+(6377561949/10000000000 : ℝ)*X 2 0+(607496439/1250000000 : ℝ)*X 2 1+(-1094906909/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c304048_s2_s2_18 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_19 : ((-685393633/2000000000 : ℝ)*X 0 0+(70313801/312500000 : ℝ)*X 0 1+(-6863683343/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c304048_s2_s2_19 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_20 : ((2691131/7812500 : ℝ)*X 1 0+(-1155193007/2500000000 : ℝ)*X 1 1+(-4843061869/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c304048_s2_s2_20 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_21 : ((2843792917/5000000000 : ℝ)*X 2 0+(1078841797/2000000000 : ℝ)*X 2 1+(695315097/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c304048_s2_s2_21 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_25 : ((3437428643/10000000000 : ℝ)*X 0 0+(1078841797/2000000000 : ℝ)*X 0 1+(-1264803/3125000 : ℝ)*X 0 2+(3437428643/10000000000 : ℝ)*X 1 0+(1078841797/2000000000 : ℝ)*X 1 1+(-1264803/3125000 : ℝ)*X 1 2+(3437428643/10000000000 : ℝ)*X 2 0+(1078841797/2000000000 : ℝ)*X 2 1+(-1264803/3125000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c304048_s2_s2_25 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have ratio_s2_0 : (0 : ℝ) ≤ ((5537/12500 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(5537/12500 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (5949404112903400394207317325413/1338151887030900000000000000000000000 : ℝ) := by norm_num
    linear_combination (3462331677/31250000000 : ℝ)*(base39) + (254537/125000000000 : ℝ)*(base49) + (363906793517/200000000000 : ℝ)*(base59) + (540975306101/1000000000000 : ℝ)*(base60) + (4692272827207/1000000000000 : ℝ)*(major_s2_0) + (4692272827207/1000000000000 : ℝ)*(major_s2_1) + (4692272827207/1000000000000 : ℝ)*(major_s2_2) + (383377/50000000000 : ℝ)*(sp_s2_2) + (1258157692517/200000000000 : ℝ)*(sp_s2_7) + (251633868083/40000000000 : ℝ)*(sp_s2_8) + (1258167806907/200000000000 : ℝ)*(sp_s2_9) + (3093687912337/1000000000000 : ℝ)*(sp_s2_12) + (58239489/1000000000000 : ℝ)*(sp_s2_13) + (9557999/1000000000000 : ℝ)*(sp_s2_25) + (618739494067/200000000000 : ℝ)*(f.failure) + (251633868083/40000000000 : ℝ)*(f.sum) + (53754556284595972703/55910081350000000000000000000000 : ℝ)*base62 + (249185757209039/389525000000000000000000000 : ℝ)*base65 + (4624401995230213/7176700000000000000000000000 : ℝ)*base66 + (1096841772973447/1558100000000000000000000000 : ℝ)*base68 + (5022546339412446959/13984337025000000000000000000000 : ℝ)*base71 + (19773154612699/287208000000000000000000000 : ℝ)*base72 + (1906389151981677/7176700000000000000000000000 : ℝ)*base74 + (41903667567809/89752500000000000000000000 : ℝ)*base76 + (89116339874420535511/515301413400000000000000000000000 : ℝ)*base78 + (1/1000000000000 : ℝ)*base80 + (1247/2500000000000000 : ℝ)*base86 + (1247/2500000000000000 : ℝ)*base88 + (1247/2500000000000000 : ℝ)*base90 + (1/1000000000000 : ℝ)*base93 + hcertificate_margin
  have ratio_s2_1 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(44293/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(44293/100000 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (56242950254716004511539861321/4181724646971562500000000000000000 : ℝ) := by norm_num
    linear_combination (8386827/500000000000 : ℝ)*(base21) + (110788898873/1000000000000 : ℝ)*(base39) + (4338837/1000000000000 : ℝ)*(base49) + (94732433799/50000000000 : ℝ)*(base59) + (33213999667/40000000000 : ℝ)*(base60) + (938445021493/200000000000 : ℝ)*(major_s2_0) + (938445021493/200000000000 : ℝ)*(major_s2_1) + (938445021493/200000000000 : ℝ)*(major_s2_2) + (55105079/1000000000000 : ℝ)*(sp_s2_6) + (124508909/1000000000000 : ℝ)*(sp_s2_8) + (1572694930953/250000000000 : ℝ)*(sp_s2_13) + (786331901863/125000000000 : ℝ)*(sp_s2_14) + (3145381475079/500000000000 : ℝ)*(sp_s2_15) + (3093610902797/1000000000000 : ℝ)*(sp_s2_18) + (24749328063/8000000000 : ℝ)*(f.failure) + (1572694930953/250000000000 : ℝ)*(f.sum) + (4345547602939304363/11182016270000000000000000000000 : ℝ)*base62 + (40423282871217/155810000000000000000000000 : ℝ)*base65 + (1019618165700679/1435340000000000000000000000 : ℝ)*base66 + (126271201880779/311620000000000000000000000 : ℝ)*base68 + (1550059907275471003/5593734810000000000000000000000 : ℝ)*base71 + (634397971335923/1436040000000000000000000000 : ℝ)*base73 + (27425861244179/1435340000000000000000000000 : ℝ)*base75 + (6054595675139/89752500000000000000000000 : ℝ)*base77 + (29716924837385916529/103060282680000000000000000000000 : ℝ)*base78 + (1/1000000000000 : ℝ)*base83 + (83/100000000000000 : ℝ)*base86 + (83/100000000000000 : ℝ)*base88 + (83/100000000000000 : ℝ)*base90 + (1/1000000000000 : ℝ)*base93 + hcertificate_margin
  have ratio_s2_2 : (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(-2317/25000 : ℝ)*X 0 2+(1 : ℝ)*X 1 0+(-2317/25000 : ℝ)*X 1 2) := by
    have hcertificate_margin : (0 : ℝ) ≤ (75568241075145498869723367711/4460506290103000000000000000000000 : ℝ) := by norm_num
    linear_combination (889275554993/1000000000000 : ℝ)*(base5) + (303782765107/1000000000000 : ℝ)*(base39) + (5791313/1000000000000 : ℝ)*(base50) + (1243579565001/1000000000000 : ℝ)*(base59) + (223382199717/100000000000 : ℝ)*(major_s2_0) + (223382199717/100000000000 : ℝ)*(major_s2_1) + (223382199717/100000000000 : ℝ)*(major_s2_2) + (54153619/1000000000000 : ℝ)*(sp_s2_0) + (1440799/25000000000 : ℝ)*(sp_s2_9) + (65985779/1000000000000 : ℝ)*(sp_s2_15) + (598957263147/200000000000 : ℝ)*(sp_s2_19) + (1497420234677/500000000000 : ℝ)*(sp_s2_20) + (3883992406607/1000000000000 : ℝ)*(sp_s2_21) + (583522322777/1000000000000 : ℝ)*(sp_s2_25) + (1472797877769/1000000000000 : ℝ)*(f.failure) + (1497420234677/500000000000 : ℝ)*(f.sum) + (6123931268805417623/11182016270000000000000000000000 : ℝ)*base62 + (32508844933309/38952500000000000000000000 : ℝ)*base64 + (1545842712577/11213593750000000000000000 : ℝ)*base67 + (43632128023089/77905000000000000000000000 : ℝ)*base68 + (229769664724147983/621526090000000000000000000000 : ℝ)*base70 + (22144972214663/79780000000000000000000000 : ℝ)*base73 + (267622955973817/358835000000000000000000000 : ℝ)*base74 + (761965920011/2493125000000000000000000 : ℝ)*base76 + (3811671849936823339/5725571260000000000000000000000 : ℝ)*base78 + (1/1000000000000 : ℝ)*base84 + (2529/12500000000000000 : ℝ)*base86 + (2529/12500000000000000 : ℝ)*base88 + (2529/12500000000000000 : ℝ)*base90 + (1/1000000000000 : ℝ)*base93 + hcertificate_margin
  exact ⟨ratio_s2_0,ratio_s2_1,ratio_s2_2⟩

end HlawkaSchatten.DiagonalCutoff4

theorem solution (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (18959/12500 : ℝ) (187821/100000 : ℝ) (76617/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![false, false, false]])
    (hprev1 : (0 : ℝ) ≤ ((35901/50000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(35901/50000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(71767/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(71767/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(-15581/100000 : ℝ)*X 0 2+(1 : ℝ)*X 1 0+(-15581/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((5537/12500 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(5537/12500 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(44293/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(44293/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(-2317/25000 : ℝ)*X 0 2+(1 : ℝ)*X 1 0+(-2317/25000 : ℝ)*X 1 2) := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c304048_s2 p hpa hpb X hX hprev1

#print axioms solution
