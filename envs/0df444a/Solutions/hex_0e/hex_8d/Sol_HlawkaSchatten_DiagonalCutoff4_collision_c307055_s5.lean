-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c307055_s5
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T21:13:34.941799+00:00
-- url     : https://prove2.me/submissions/4fbc087e-b249-4343-bec1-8a86b9040887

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
theorem collision_support_c307055_s5_s5_0 (p : ℝ) (hpa : (135/32 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ)) (x : Fin 3 → ℝ) :
    (-602735211/2500000000 : ℝ)*x 0 + (1114090183/2000000000 : ℝ)*x 1 + (4762924427/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (602735211/2500000000 : ℝ)^17 ≤ (7781442524499/50000000000000 : ℝ)^13 := by
    have hnat : (602735211 : ℕ)^17*50000000000000^13 ≤ 7781442524499^13*2500000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      602735211 2500000000 7781442524499 50000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1114090183/2000000000 : ℝ)^17 ≤ (2907922213179/6250000000000 : ℝ)^13 := by
    have hnat : (1114090183 : ℕ)^17*6250000000000^13 ≤ 2907922213179^13*2000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1114090183 2000000000 2907922213179 6250000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4762924427/10000000000 : ℝ)^17 ≤ (9477589882329/25000000000000 : ℝ)^13 := by
    have hnat : (4762924427 : ℕ)^17*25000000000000^13 ≤ 9477589882329^13*10000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4762924427 10000000000 9477589882329 25000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (17/4 : ℝ)) 17 13 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-602735211/2500000000 : ℝ), (1114090183/2000000000 : ℝ), (4762924427/10000000000 : ℝ)] ![(7781442524499/50000000000000 : ℝ), (2907922213179/6250000000000 : ℝ), (9477589882329/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-602735211/2500000000 : ℝ)|^17 ≤ (7781442524499/50000000000000 : ℝ)^13
        have hw : |(-602735211/2500000000 : ℝ)|=(602735211/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1114090183/2000000000 : ℝ)|^17 ≤ (2907922213179/6250000000000 : ℝ)^13
        have hw : |(1114090183/2000000000 : ℝ)|=(1114090183/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4762924427/10000000000 : ℝ)|^17 ≤ (9477589882329/25000000000000 : ℝ)^13
        have hw : |(4762924427/10000000000 : ℝ)|=(4762924427/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c307055_s5_s5_1 (p : ℝ) (hpa : (135/32 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ)) (x : Fin 3 → ℝ) :
    (4764773443/10000000000 : ℝ)*x 0 + (-807451559/5000000000 : ℝ)*x 1 + (6141072847/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4764773443/10000000000 : ℝ)^17 ≤ (18964803117069/50000000000000 : ℝ)^13 := by
    have hnat : (4764773443 : ℕ)^17*50000000000000^13 ≤ 18964803117069^13*10000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4764773443 10000000000 18964803117069 50000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (807451559/5000000000 : ℝ)^17 ≤ (921508263391/10000000000000 : ℝ)^13 := by
    have hnat : (807451559 : ℕ)^17*10000000000000^13 ≤ 921508263391^13*5000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      807451559 5000000000 921508263391 10000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (6141072847/10000000000 : ℝ)^17 ≤ (52855311111911/100000000000000 : ℝ)^13 := by
    have hnat : (6141072847 : ℕ)^17*100000000000000^13 ≤ 52855311111911^13*10000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6141072847 10000000000 52855311111911 100000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (17/4 : ℝ)) 17 13 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4764773443/10000000000 : ℝ), (-807451559/5000000000 : ℝ), (6141072847/10000000000 : ℝ)] ![(18964803117069/50000000000000 : ℝ), (921508263391/10000000000000 : ℝ), (52855311111911/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4764773443/10000000000 : ℝ)|^17 ≤ (18964803117069/50000000000000 : ℝ)^13
        have hw : |(4764773443/10000000000 : ℝ)|=(4764773443/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-807451559/5000000000 : ℝ)|^17 ≤ (921508263391/10000000000000 : ℝ)^13
        have hw : |(-807451559/5000000000 : ℝ)|=(807451559/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(6141072847/10000000000 : ℝ)|^17 ≤ (52855311111911/100000000000000 : ℝ)^13
        have hw : |(6141072847/10000000000 : ℝ)|=(6141072847/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c307055_s5_s5_2 (p : ℝ) (hpa : (135/32 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ)) (x : Fin 3 → ℝ) :
    (4759180259/10000000000 : ℝ)*x 0 + (278065407/500000000 : ℝ)*x 1 + (-2427366911/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4759180259/10000000000 : ℝ)^17 ≤ (37871392923997/100000000000000 : ℝ)^13 := by
    have hnat : (4759180259 : ℕ)^17*100000000000000^13 ≤ 37871392923997^13*10000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4759180259 10000000000 37871392923997 100000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (278065407/500000000 : ℝ)^17 ≤ (46426919611629/100000000000000 : ℝ)^13 := by
    have hnat : (278065407 : ℕ)^17*100000000000000^13 ≤ 46426919611629^13*500000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      278065407 500000000 46426919611629 100000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2427366911/10000000000 : ℝ)^17 ≤ (62806749801/400000000000 : ℝ)^13 := by
    have hnat : (2427366911 : ℕ)^17*400000000000^13 ≤ 62806749801^13*10000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2427366911 10000000000 62806749801 400000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (17/4 : ℝ)) 17 13 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4759180259/10000000000 : ℝ), (278065407/500000000 : ℝ), (-2427366911/10000000000 : ℝ)] ![(37871392923997/100000000000000 : ℝ), (46426919611629/100000000000000 : ℝ), (62806749801/400000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4759180259/10000000000 : ℝ)|^17 ≤ (37871392923997/100000000000000 : ℝ)^13
        have hw : |(4759180259/10000000000 : ℝ)|=(4759180259/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(278065407/500000000 : ℝ)|^17 ≤ (46426919611629/100000000000000 : ℝ)^13
        have hw : |(278065407/500000000 : ℝ)|=(278065407/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2427366911/10000000000 : ℝ)|^17 ≤ (62806749801/400000000000 : ℝ)^13
        have hw : |(-2427366911/10000000000 : ℝ)|=(2427366911/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c307055_s5_s5_6 (p : ℝ) (hpa : (135/32 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ)) (x : Fin 3 → ℝ) :
    (582210013/1000000000 : ℝ)*x 0 + (2051751619/5000000000 : ℝ)*x 1 + (2865618481/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (582210013/1000000000 : ℝ)^17 ≤ (49294275945387/100000000000000 : ℝ)^13 := by
    have hnat : (582210013 : ℕ)^17*100000000000000^13 ≤ 49294275945387^13*1000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      582210013 1000000000 49294275945387 100000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2051751619/5000000000 : ℝ)^17 ≤ (31197908653053/100000000000000 : ℝ)^13 := by
    have hnat : (2051751619 : ℕ)^17*100000000000000^13 ≤ 31197908653053^13*5000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2051751619 5000000000 31197908653053 100000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2865618481/10000000000 : ℝ)^17 ≤ (9753907691213/50000000000000 : ℝ)^13 := by
    have hnat : (2865618481 : ℕ)^17*50000000000000^13 ≤ 9753907691213^13*10000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2865618481 10000000000 9753907691213 50000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (17/4 : ℝ)) 17 13 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(582210013/1000000000 : ℝ), (2051751619/5000000000 : ℝ), (2865618481/10000000000 : ℝ)] ![(49294275945387/100000000000000 : ℝ), (31197908653053/100000000000000 : ℝ), (9753907691213/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(582210013/1000000000 : ℝ)|^17 ≤ (49294275945387/100000000000000 : ℝ)^13
        have hw : |(582210013/1000000000 : ℝ)|=(582210013/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2051751619/5000000000 : ℝ)|^17 ≤ (31197908653053/100000000000000 : ℝ)^13
        have hw : |(2051751619/5000000000 : ℝ)|=(2051751619/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2865618481/10000000000 : ℝ)|^17 ≤ (9753907691213/50000000000000 : ℝ)^13
        have hw : |(2865618481/10000000000 : ℝ)|=(2865618481/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c307055_s5_s5_7 (p : ℝ) (hpa : (135/32 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ)) (x : Fin 3 → ℝ) :
    (-1113499711/5000000000 : ℝ)*x 0 + (1010997173/2000000000 : ℝ)*x 1 + (5429446967/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1113499711/5000000000 : ℝ)^17 ≤ (280574755811/2000000000000 : ℝ)^13 := by
    have hnat : (1113499711 : ℕ)^17*2000000000000^13 ≤ 280574755811^13*5000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1113499711 5000000000 280574755811 2000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1010997173/2000000000 : ℝ)^17 ≤ (25611609363/62500000000 : ℝ)^13 := by
    have hnat : (1010997173 : ℕ)^17*62500000000^13 ≤ 25611609363^13*2000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1010997173 2000000000 25611609363 62500000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5429446967/10000000000 : ℝ)^17 ≤ (44992687221839/100000000000000 : ℝ)^13 := by
    have hnat : (5429446967 : ℕ)^17*100000000000000^13 ≤ 44992687221839^13*10000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5429446967 10000000000 44992687221839 100000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (17/4 : ℝ)) 17 13 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1113499711/5000000000 : ℝ), (1010997173/2000000000 : ℝ), (5429446967/10000000000 : ℝ)] ![(280574755811/2000000000000 : ℝ), (25611609363/62500000000 : ℝ), (44992687221839/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1113499711/5000000000 : ℝ)|^17 ≤ (280574755811/2000000000000 : ℝ)^13
        have hw : |(-1113499711/5000000000 : ℝ)|=(1113499711/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1010997173/2000000000 : ℝ)|^17 ≤ (25611609363/62500000000 : ℝ)^13
        have hw : |(1010997173/2000000000 : ℝ)|=(1010997173/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5429446967/10000000000 : ℝ)|^17 ≤ (44992687221839/100000000000000 : ℝ)^13
        have hw : |(5429446967/10000000000 : ℝ)|=(5429446967/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c307055_s5_s5_8 (p : ℝ) (hpa : (135/32 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ)) (x : Fin 3 → ℝ) :
    (931742513/2000000000 : ℝ)*x 0 + (-134626171/1250000000 : ℝ)*x 1 + (6570970417/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (931742513/2000000000 : ℝ)^17 ≤ (36829336100349/100000000000000 : ℝ)^13 := by
    have hnat : (931742513 : ℕ)^17*100000000000000^13 ≤ 36829336100349^13*2000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      931742513 2000000000 36829336100349 100000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (134626171/1250000000 : ℝ)^17 ≤ (1085102727883/20000000000000 : ℝ)^13 := by
    have hnat : (134626171 : ℕ)^17*20000000000000^13 ≤ 1085102727883^13*1250000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      134626171 1250000000 1085102727883 20000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (6570970417/10000000000 : ℝ)^17 ≤ (14436287560999/25000000000000 : ℝ)^13 := by
    have hnat : (6570970417 : ℕ)^17*25000000000000^13 ≤ 14436287560999^13*10000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6570970417 10000000000 14436287560999 25000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (17/4 : ℝ)) 17 13 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(931742513/2000000000 : ℝ), (-134626171/1250000000 : ℝ), (6570970417/10000000000 : ℝ)] ![(36829336100349/100000000000000 : ℝ), (1085102727883/20000000000000 : ℝ), (14436287560999/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(931742513/2000000000 : ℝ)|^17 ≤ (36829336100349/100000000000000 : ℝ)^13
        have hw : |(931742513/2000000000 : ℝ)|=(931742513/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-134626171/1250000000 : ℝ)|^17 ≤ (1085102727883/20000000000000 : ℝ)^13
        have hw : |(-134626171/1250000000 : ℝ)|=(134626171/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(6570970417/10000000000 : ℝ)|^17 ≤ (14436287560999/25000000000000 : ℝ)^13
        have hw : |(6570970417/10000000000 : ℝ)|=(6570970417/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c307055_s5_s5_9 (p : ℝ) (hpa : (135/32 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ)) (x : Fin 3 → ℝ) :
    (2326548749/5000000000 : ℝ)*x 0 + (6126936657/10000000000 : ℝ)*x 1 + (-1788636613/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2326548749/5000000000 : ℝ)^17 ≤ (9192824675847/25000000000000 : ℝ)^13 := by
    have hnat : (2326548749 : ℕ)^17*25000000000000^13 ≤ 9192824675847^13*5000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2326548749 5000000000 9192824675847 25000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (6126936657/10000000000 : ℝ)^17 ≤ (13174065759223/25000000000000 : ℝ)^13 := by
    have hnat : (6126936657 : ℕ)^17*25000000000000^13 ≤ 13174065759223^13*10000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6126936657 10000000000 13174065759223 25000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1788636613/10000000000 : ℝ)^17 ≤ (2106487649347/20000000000000 : ℝ)^13 := by
    have hnat : (1788636613 : ℕ)^17*20000000000000^13 ≤ 2106487649347^13*10000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1788636613 10000000000 2106487649347 20000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (17/4 : ℝ)) 17 13 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2326548749/5000000000 : ℝ), (6126936657/10000000000 : ℝ), (-1788636613/10000000000 : ℝ)] ![(9192824675847/25000000000000 : ℝ), (13174065759223/25000000000000 : ℝ), (2106487649347/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2326548749/5000000000 : ℝ)|^17 ≤ (9192824675847/25000000000000 : ℝ)^13
        have hw : |(2326548749/5000000000 : ℝ)|=(2326548749/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(6126936657/10000000000 : ℝ)|^17 ≤ (13174065759223/25000000000000 : ℝ)^13
        have hw : |(6126936657/10000000000 : ℝ)|=(6126936657/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1788636613/10000000000 : ℝ)|^17 ≤ (2106487649347/20000000000000 : ℝ)^13
        have hw : |(-1788636613/10000000000 : ℝ)|=(1788636613/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c307055_s5_s5_13 (p : ℝ) (hpa : (135/32 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ)) (x : Fin 3 → ℝ) :
    (2707263719/5000000000 : ℝ)*x 0 + (2618001659/5000000000 : ℝ)*x 1 + (160723/800000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2707263719/5000000000 : ℝ)^17 ≤ (44831079069661/100000000000000 : ℝ)^13 := by
    have hnat : (2707263719 : ℕ)^17*100000000000000^13 ≤ 44831079069661^13*5000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2707263719 5000000000 44831079069661 100000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2618001659/5000000000 : ℝ)^17 ≤ (21454003751023/50000000000000 : ℝ)^13 := by
    have hnat : (2618001659 : ℕ)^17*50000000000000^13 ≤ 21454003751023^13*5000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2618001659 5000000000 21454003751023 50000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (160723/800000 : ℝ)^17 ≤ (3065228355389/25000000000000 : ℝ)^13 := by
    have hnat : (160723 : ℕ)^17*25000000000000^13 ≤ 3065228355389^13*800000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      160723 800000 3065228355389 25000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (17/4 : ℝ)) 17 13 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2707263719/5000000000 : ℝ), (2618001659/5000000000 : ℝ), (160723/800000 : ℝ)] ![(44831079069661/100000000000000 : ℝ), (21454003751023/50000000000000 : ℝ), (3065228355389/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2707263719/5000000000 : ℝ)|^17 ≤ (44831079069661/100000000000000 : ℝ)^13
        have hw : |(2707263719/5000000000 : ℝ)|=(2707263719/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2618001659/5000000000 : ℝ)|^17 ≤ (21454003751023/50000000000000 : ℝ)^13
        have hw : |(2618001659/5000000000 : ℝ)|=(2618001659/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(160723/800000 : ℝ)|^17 ≤ (3065228355389/25000000000000 : ℝ)^13
        have hw : |(160723/800000 : ℝ)|=(160723/800000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c307055_s5_s5_14 (p : ℝ) (hpa : (135/32 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ)) (x : Fin 3 → ℝ) :
    (-853890221/5000000000 : ℝ)*x 0 + (671867861/1250000000 : ℝ)*x 1 + (5493020581/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (853890221/5000000000 : ℝ)^17 ≤ (2478547726203/25000000000000 : ℝ)^13 := by
    have hnat : (853890221 : ℕ)^17*25000000000000^13 ≤ 2478547726203^13*5000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      853890221 5000000000 2478547726203 25000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (671867861/1250000000 : ℝ)^17 ≤ (44402964168559/100000000000000 : ℝ)^13 := by
    have hnat : (671867861 : ℕ)^17*100000000000000^13 ≤ 44402964168559^13*1250000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      671867861 1250000000 44402964168559 100000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5493020581/10000000000 : ℝ)^17 ≤ (11420711230319/25000000000000 : ℝ)^13 := by
    have hnat : (5493020581 : ℕ)^17*25000000000000^13 ≤ 11420711230319^13*10000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5493020581 10000000000 11420711230319 25000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (17/4 : ℝ)) 17 13 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-853890221/5000000000 : ℝ), (671867861/1250000000 : ℝ), (5493020581/10000000000 : ℝ)] ![(2478547726203/25000000000000 : ℝ), (44402964168559/100000000000000 : ℝ), (11420711230319/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-853890221/5000000000 : ℝ)|^17 ≤ (2478547726203/25000000000000 : ℝ)^13
        have hw : |(-853890221/5000000000 : ℝ)|=(853890221/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(671867861/1250000000 : ℝ)|^17 ≤ (44402964168559/100000000000000 : ℝ)^13
        have hw : |(671867861/1250000000 : ℝ)|=(671867861/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5493020581/10000000000 : ℝ)|^17 ≤ (11420711230319/25000000000000 : ℝ)^13
        have hw : |(5493020581/10000000000 : ℝ)|=(5493020581/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c307055_s5_s5_15 (p : ℝ) (hpa : (135/32 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ)) (x : Fin 3 → ℝ) :
    (1094651467/2500000000 : ℝ)*x 0 + (-1500052677/10000000000 : ℝ)*x 1 + (1641142791/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1094651467/2500000000 : ℝ)^17 ≤ (33960779983543/100000000000000 : ℝ)^13 := by
    have hnat : (1094651467 : ℕ)^17*100000000000000^13 ≤ 33960779983543^13*2500000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1094651467 2500000000 33960779983543 100000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1500052677/10000000000 : ℝ)^17 ≤ (8367598265253/100000000000000 : ℝ)^13 := by
    have hnat : (1500052677 : ℕ)^17*100000000000000^13 ≤ 8367598265253^13*10000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1500052677 10000000000 8367598265253 100000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1641142791/2500000000 : ℝ)^17 ≤ (11534324346797/20000000000000 : ℝ)^13 := by
    have hnat : (1641142791 : ℕ)^17*20000000000000^13 ≤ 11534324346797^13*2500000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1641142791 2500000000 11534324346797 20000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (17/4 : ℝ)) 17 13 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1094651467/2500000000 : ℝ), (-1500052677/10000000000 : ℝ), (1641142791/2500000000 : ℝ)] ![(33960779983543/100000000000000 : ℝ), (8367598265253/100000000000000 : ℝ), (11534324346797/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1094651467/2500000000 : ℝ)|^17 ≤ (33960779983543/100000000000000 : ℝ)^13
        have hw : |(1094651467/2500000000 : ℝ)|=(1094651467/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1500052677/10000000000 : ℝ)|^17 ≤ (8367598265253/100000000000000 : ℝ)^13
        have hw : |(-1500052677/10000000000 : ℝ)|=(1500052677/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1641142791/2500000000 : ℝ)|^17 ≤ (11534324346797/20000000000000 : ℝ)^13
        have hw : |(1641142791/2500000000 : ℝ)|=(1641142791/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c307055_s5_s5_16 (p : ℝ) (hpa : (135/32 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ)) (x : Fin 3 → ℝ) :
    (171564111/312500000 : ℝ)*x 0 + (1073153103/2000000000 : ℝ)*x 1 + (-862531401/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (171564111/312500000 : ℝ)^17 ≤ (11412639515431/25000000000000 : ℝ)^13 := by
    have hnat : (171564111 : ℕ)^17*25000000000000^13 ≤ 11412639515431^13*312500000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      171564111 312500000 11412639515431 25000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1073153103/2000000000 : ℝ)^17 ≤ (44303847220809/100000000000000 : ℝ)^13 := by
    have hnat : (1073153103 : ℕ)^17*100000000000000^13 ≤ 44303847220809^13*2000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1073153103 2000000000 44303847220809 100000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (862531401/5000000000 : ℝ)^17 ≤ (251139867517/2500000000000 : ℝ)^13 := by
    have hnat : (862531401 : ℕ)^17*2500000000000^13 ≤ 251139867517^13*5000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      862531401 5000000000 251139867517 2500000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (17/4 : ℝ)) 17 13 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(171564111/312500000 : ℝ), (1073153103/2000000000 : ℝ), (-862531401/5000000000 : ℝ)] ![(11412639515431/25000000000000 : ℝ), (44303847220809/100000000000000 : ℝ), (251139867517/2500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(171564111/312500000 : ℝ)|^17 ≤ (11412639515431/25000000000000 : ℝ)^13
        have hw : |(171564111/312500000 : ℝ)|=(171564111/312500000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1073153103/2000000000 : ℝ)|^17 ≤ (44303847220809/100000000000000 : ℝ)^13
        have hw : |(1073153103/2000000000 : ℝ)|=(1073153103/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-862531401/5000000000 : ℝ)|^17 ≤ (251139867517/2500000000000 : ℝ)^13
        have hw : |(-862531401/5000000000 : ℝ)|=(862531401/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c307055_s5_s5_20 (p : ℝ) (hpa : (135/32 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ)) (x : Fin 3 → ℝ) :
    (6675353891/10000000000 : ℝ)*x 0 + (3848129481/10000000000 : ℝ)*x 1 + (1011266611/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (6675353891/10000000000 : ℝ)^17 ≤ (1473690873267/2500000000000 : ℝ)^13 := by
    have hnat : (6675353891 : ℕ)^17*2500000000000^13 ≤ 1473690873267^13*10000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6675353891 10000000000 1473690873267 2500000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3848129481/10000000000 : ℝ)^17 ≤ (5736727067273/20000000000000 : ℝ)^13 := by
    have hnat : (3848129481 : ℕ)^17*20000000000000^13 ≤ 5736727067273^13*10000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3848129481 10000000000 5736727067273 20000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1011266611/5000000000 : ℝ)^17 ≤ (309218242751/2500000000000 : ℝ)^13 := by
    have hnat : (1011266611 : ℕ)^17*2500000000000^13 ≤ 309218242751^13*5000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1011266611 5000000000 309218242751 2500000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (17/4 : ℝ)) 17 13 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(6675353891/10000000000 : ℝ), (3848129481/10000000000 : ℝ), (1011266611/5000000000 : ℝ)] ![(1473690873267/2500000000000 : ℝ), (5736727067273/20000000000000 : ℝ), (309218242751/2500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(6675353891/10000000000 : ℝ)|^17 ≤ (1473690873267/2500000000000 : ℝ)^13
        have hw : |(6675353891/10000000000 : ℝ)|=(6675353891/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3848129481/10000000000 : ℝ)|^17 ≤ (5736727067273/20000000000000 : ℝ)^13
        have hw : |(3848129481/10000000000 : ℝ)|=(3848129481/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1011266611/5000000000 : ℝ)|^17 ≤ (309218242751/2500000000000 : ℝ)^13
        have hw : |(1011266611/5000000000 : ℝ)|=(1011266611/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c307055_s5_s5_21 (p : ℝ) (hpa : (135/32 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ)) (x : Fin 3 → ℝ) :
    (-339327161/2000000000 : ℝ)*x 0 + (6045581731/10000000000 : ℝ)*x 1 + (2404334763/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (339327161/2000000000 : ℝ)^17 ≤ (4914835418039/50000000000000 : ℝ)^13 := by
    have hnat : (339327161 : ℕ)^17*50000000000000^13 ≤ 4914835418039^13*2000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      339327161 2000000000 4914835418039 50000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (6045581731/10000000000 : ℝ)^17 ≤ (10356625592383/20000000000000 : ℝ)^13 := by
    have hnat : (6045581731 : ℕ)^17*20000000000000^13 ≤ 10356625592383^13*10000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6045581731 10000000000 10356625592383 20000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2404334763/5000000000 : ℝ)^17 ≤ (2399200073549/6250000000000 : ℝ)^13 := by
    have hnat : (2404334763 : ℕ)^17*6250000000000^13 ≤ 2399200073549^13*5000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2404334763 5000000000 2399200073549 6250000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (17/4 : ℝ)) 17 13 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-339327161/2000000000 : ℝ), (6045581731/10000000000 : ℝ), (2404334763/5000000000 : ℝ)] ![(4914835418039/50000000000000 : ℝ), (10356625592383/20000000000000 : ℝ), (2399200073549/6250000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-339327161/2000000000 : ℝ)|^17 ≤ (4914835418039/50000000000000 : ℝ)^13
        have hw : |(-339327161/2000000000 : ℝ)|=(339327161/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(6045581731/10000000000 : ℝ)|^17 ≤ (10356625592383/20000000000000 : ℝ)^13
        have hw : |(6045581731/10000000000 : ℝ)|=(6045581731/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2404334763/5000000000 : ℝ)|^17 ≤ (2399200073549/6250000000000 : ℝ)^13
        have hw : |(2404334763/5000000000 : ℝ)|=(2404334763/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c307055_s5_s5_22 (p : ℝ) (hpa : (135/32 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ)) (x : Fin 3 → ℝ) :
    (2753406867/5000000000 : ℝ)*x 0 + (-527875287/5000000000 : ℝ)*x 1 + (5784754183/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2753406867/5000000000 : ℝ)^17 ≤ (22916454834497/50000000000000 : ℝ)^13 := by
    have hnat : (2753406867 : ℕ)^17*50000000000000^13 ≤ 22916454834497^13*5000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2753406867 5000000000 22916454834497 50000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (527875287/5000000000 : ℝ)^17 ≤ (1057179305223/20000000000000 : ℝ)^13 := by
    have hnat : (527875287 : ℕ)^17*20000000000000^13 ≤ 1057179305223^13*5000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      527875287 5000000000 1057179305223 20000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5784754183/10000000000 : ℝ)^17 ≤ (48881193788479/100000000000000 : ℝ)^13 := by
    have hnat : (5784754183 : ℕ)^17*100000000000000^13 ≤ 48881193788479^13*10000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5784754183 10000000000 48881193788479 100000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (17/4 : ℝ)) 17 13 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2753406867/5000000000 : ℝ), (-527875287/5000000000 : ℝ), (5784754183/10000000000 : ℝ)] ![(22916454834497/50000000000000 : ℝ), (1057179305223/20000000000000 : ℝ), (48881193788479/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2753406867/5000000000 : ℝ)|^17 ≤ (22916454834497/50000000000000 : ℝ)^13
        have hw : |(2753406867/5000000000 : ℝ)|=(2753406867/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-527875287/5000000000 : ℝ)|^17 ≤ (1057179305223/20000000000000 : ℝ)^13
        have hw : |(-527875287/5000000000 : ℝ)|=(527875287/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5784754183/10000000000 : ℝ)|^17 ≤ (48881193788479/100000000000000 : ℝ)^13
        have hw : |(5784754183/10000000000 : ℝ)|=(5784754183/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c307055_s5_s5_23 (p : ℝ) (hpa : (135/32 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ)) (x : Fin 3 → ℝ) :
    (2165944697/5000000000 : ℝ)*x 0 + (3074098033/5000000000 : ℝ)*x 1 + (-2171922233/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2165944697/5000000000 : ℝ)^17 ≤ (33487735248053/100000000000000 : ℝ)^13 := by
    have hnat : (2165944697 : ℕ)^17*100000000000000^13 ≤ 33487735248053^13*5000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2165944697 5000000000 33487735248053 100000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3074098033/5000000000 : ℝ)^17 ≤ (52935498067047/100000000000000 : ℝ)^13 := by
    have hnat : (3074098033 : ℕ)^17*100000000000000^13 ≤ 52935498067047^13*5000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3074098033 5000000000 52935498067047 100000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2171922233/10000000000 : ℝ)^17 ≤ (6788383336797/50000000000000 : ℝ)^13 := by
    have hnat : (2171922233 : ℕ)^17*50000000000000^13 ≤ 6788383336797^13*10000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2171922233 10000000000 6788383336797 50000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (17/4 : ℝ)) 17 13 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2165944697/5000000000 : ℝ), (3074098033/5000000000 : ℝ), (-2171922233/10000000000 : ℝ)] ![(33487735248053/100000000000000 : ℝ), (52935498067047/100000000000000 : ℝ), (6788383336797/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2165944697/5000000000 : ℝ)|^17 ≤ (33487735248053/100000000000000 : ℝ)^13
        have hw : |(2165944697/5000000000 : ℝ)|=(2165944697/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3074098033/5000000000 : ℝ)|^17 ≤ (52935498067047/100000000000000 : ℝ)^13
        have hw : |(3074098033/5000000000 : ℝ)|=(3074098033/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2171922233/10000000000 : ℝ)|^17 ≤ (6788383336797/50000000000000 : ℝ)^13
        have hw : |(-2171922233/10000000000 : ℝ)|=(2171922233/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c307055_s5_s5_27 (p : ℝ) (hpa : (135/32 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ)) (x : Fin 3 → ℝ) :
    (3381016247/5000000000 : ℝ)*x 0 + (3146875173/10000000000 : ℝ)*x 1 + (673686577/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (3381016247/5000000000 : ℝ)^17 ≤ (59950572027011/100000000000000 : ℝ)^13 := by
    have hnat : (3381016247 : ℕ)^17*100000000000000^13 ≤ 59950572027011^13*5000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3381016247 5000000000 59950572027011 100000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3146875173/10000000000 : ℝ)^17 ≤ (2204859426341/10000000000000 : ℝ)^13 := by
    have hnat : (3146875173 : ℕ)^17*10000000000000^13 ≤ 2204859426341^13*10000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3146875173 10000000000 2204859426341 10000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (673686577/2500000000 : ℝ)^17 ≤ (18000833695703/100000000000000 : ℝ)^13 := by
    have hnat : (673686577 : ℕ)^17*100000000000000^13 ≤ 18000833695703^13*2500000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      673686577 2500000000 18000833695703 100000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (17/4 : ℝ)) 17 13 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(3381016247/5000000000 : ℝ), (3146875173/10000000000 : ℝ), (673686577/2500000000 : ℝ)] ![(59950572027011/100000000000000 : ℝ), (2204859426341/10000000000000 : ℝ), (18000833695703/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(3381016247/5000000000 : ℝ)|^17 ≤ (59950572027011/100000000000000 : ℝ)^13
        have hw : |(3381016247/5000000000 : ℝ)|=(3381016247/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3146875173/10000000000 : ℝ)|^17 ≤ (2204859426341/10000000000000 : ℝ)^13
        have hw : |(3146875173/10000000000 : ℝ)|=(3146875173/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(673686577/2500000000 : ℝ)|^17 ≤ (18000833695703/100000000000000 : ℝ)^13
        have hw : |(673686577/2500000000 : ℝ)|=(673686577/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_c307055_s5 (p : ℝ) (hpa : (135/32 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (19431/12500 : ℝ) (92559/50000 : ℝ) (4817/6250 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, true]])
    (hprev4 : (0 : ℝ) ≤ ((11903/25000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(11903/25000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(48521/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(48521/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(49033/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(49033/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((2939/10000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(2939/10000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(3027/10000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(3027/10000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(1867/6250 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(1867/6250 : ℝ)*X 1 2) := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : RawLinearData _ _ X N P T := raw_linear_data (by linarith : (1 : ℝ) ≤ p) X hX.raw
  have bounds := raw_linear_data_bounds f (by norm_num)
  have main0 : (4817/6250 : ℝ)*P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.main 0
    change (4817/6250 : ℝ)*P 0 ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order0 : 0 ≤ ((1 : ℝ)*(X 1 2+X 2 2)) ∧ ((1 : ℝ)*(X 1 2+X 2 2)) ≤ ((1 : ℝ)*(X 1 1+X 2 1)) ∧ ((1 : ℝ)*(X 1 1+X 2 1)) ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.ordered 0
    change 0 ≤ ((1 : ℝ)*pair X 0 2) ∧ ((1 : ℝ)*pair X 0 2) ≤ ((1 : ℝ)*pair X 0 1) ∧ ((1 : ℝ)*pair X 0 1) ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main1 : (4817/6250 : ℝ)*P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.main 1
    change (4817/6250 : ℝ)*P 1 ≤ ((1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order1 : 0 ≤ ((-1 : ℝ)*(X 0 2+X 2 2)) ∧ ((-1 : ℝ)*(X 0 2+X 2 2)) ≤ ((1 : ℝ)*(X 0 0+X 2 0)) ∧ ((1 : ℝ)*(X 0 0+X 2 0)) ≤ ((1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.ordered 1
    change 0 ≤ ((-1 : ℝ)*pair X 1 2) ∧ ((-1 : ℝ)*pair X 1 2) ≤ ((1 : ℝ)*pair X 1 0) ∧ ((1 : ℝ)*pair X 1 0) ≤ ((1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main2 : (4817/6250 : ℝ)*P 2 ≤ ((1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.main 2
    change (4817/6250 : ℝ)*P 2 ≤ ((1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order2 : 0 ≤ ((1 : ℝ)*(X 0 1+X 1 1)) ∧ ((1 : ℝ)*(X 0 1+X 1 1)) ≤ ((1 : ℝ)*(X 0 0+X 1 0)) ∧ ((1 : ℝ)*(X 0 0+X 1 0)) ≤ ((1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.ordered 2
    change 0 ≤ ((1 : ℝ)*pair X 2 1) ∧ ((1 : ℝ)*pair X 2 1) ≤ ((1 : ℝ)*pair X 2 0) ∧ ((1 : ℝ)*pair X 2 0) ≤ ((1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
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
  rcases hprev4 with ⟨ratio_s4_0,ratio_s4_1,ratio_s4_2⟩
  have s5_pow0 : (11903/25000 : ℝ) ^ (135/32 : ℝ) ≤ (1092210069963221887/25000000000000000000 : ℝ) := by
    have hpowers : (11903/25000 : ℝ)^135 ≤ (1092210069963221887/25000000000000000000 : ℝ)^32 := by
      have hnat : (11903 : ℕ)^135*25000000000000000000^32 ≤ 1092210069963221887^32*25000^135 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        11903 25000 1092210069963221887 25000000000000000000 135 32 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (11903/25000 : ℝ)) (X := (1092210069963221887/25000000000000000000 : ℝ)) (by norm_num) (by norm_num) 135 32 (by norm_num) hpowers
    exact h
  have s5_corner0a : (26092210069963221887/25000000000000000000 : ℝ) ≤ (505093739317119/500000000000000 : ℝ) ^ (135/32 : ℝ) := by
    have hpowers : (26092210069963221887/25000000000000000000 : ℝ)^32 ≤ (505093739317119/500000000000000 : ℝ)^135 := by
      have hnat : (26092210069963221887 : ℕ)^32*500000000000000^135 ≤ 505093739317119^135*25000000000000000000^32 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        26092210069963221887 25000000000000000000 505093739317119 500000000000000 32 135 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (505093739317119/500000000000000 : ℝ)) (X := (26092210069963221887/25000000000000000000 : ℝ)) (by norm_num) 135 32 (by norm_num) hpowers
    exact h
  have s5_corner0b : (13592210069963221887/12500000000000000000 : ℝ) ≤ (159383532772017/156250000000000 : ℝ) ^ (135/32 : ℝ) := by
    have hpowers : (13592210069963221887/12500000000000000000 : ℝ)^32 ≤ (159383532772017/156250000000000 : ℝ)^135 := by
      have hnat : (13592210069963221887 : ℕ)^32*156250000000000^135 ≤ 159383532772017^135*12500000000000000000^32 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        13592210069963221887 12500000000000000000 159383532772017 156250000000000 32 135 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (159383532772017/156250000000000 : ℝ)) (X := (13592210069963221887/12500000000000000000 : ℝ)) (by norm_num) 135 32 (by norm_num) hpowers
    exact h
  have major_s5_0 : P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0))+(5093739317119/238060000000000 : ℝ)*((1 : ℝ)*(X 1 1+X 2 1))+(24667827766677/1190300000000000 : ℝ)*((1 : ℝ)*(X 1 2+X 2 2)) := by
    have hh := chart_majorant (a := (135/32 : ℝ)) (rho := (11903/25000 : ℝ)) (alpha := (5093739317119/238060000000000 : ℝ)) (beta := (24667827766677/1190300000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s5_pow0,s5_corner0a]) (by linarith only [s5_pow0,s5_corner0b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, true]] hX 0 (by
        change ((1 : ℝ)*pair X 0 1) ≤ (11903/25000 : ℝ)*((1 : ℝ)*pair X 0 0)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s4_0])
    change lpNorm p (pair X 0) ≤ ((1 : ℝ)*pair X 0 0)+(5093739317119/238060000000000 : ℝ)*((1 : ℝ)*pair X 0 1)+(24667827766677/1190300000000000 : ℝ)*((1 : ℝ)*pair X 0 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s5_pow1 : (48521/100000 : ℝ) ^ (135/32 : ℝ) ≤ (4731688030539829709/100000000000000000000 : ℝ) := by
    have hpowers : (48521/100000 : ℝ)^135 ≤ (4731688030539829709/100000000000000000000 : ℝ)^32 := by
      have hnat : (48521 : ℕ)^135*100000000000000000000^32 ≤ 4731688030539829709^32*100000^135 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        48521 100000 4731688030539829709 100000000000000000000 135 32 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (48521/100000 : ℝ)) (X := (4731688030539829709/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 135 32 (by norm_num) hpowers
    exact h
  have s5_corner1a : (104731688030539829709/100000000000000000000 : ℝ) ≤ (5055094264491243/5000000000000000 : ℝ) ^ (135/32 : ℝ) := by
    have hpowers : (104731688030539829709/100000000000000000000 : ℝ)^32 ≤ (5055094264491243/5000000000000000 : ℝ)^135 := by
      have hnat : (104731688030539829709 : ℕ)^32*5000000000000000^135 ≤ 5055094264491243^135*100000000000000000000^32 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        104731688030539829709 100000000000000000000 5055094264491243 5000000000000000 32 135 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5055094264491243/5000000000000000 : ℝ)) (X := (104731688030539829709/100000000000000000000 : ℝ)) (by norm_num) 135 32 (by norm_num) hpowers
    exact h
  have s5_corner1b : (54731688030539829709/50000000000000000000 : ℝ) ≤ (255416046195729/250000000000000 : ℝ) ^ (135/32 : ℝ) := by
    have hpowers : (54731688030539829709/50000000000000000000 : ℝ)^32 ≤ (255416046195729/250000000000000 : ℝ)^135 := by
      have hnat : (54731688030539829709 : ℕ)^32*250000000000000^135 ≤ 255416046195729^135*50000000000000000000^32 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        54731688030539829709 50000000000000000000 255416046195729 250000000000000 32 135 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (255416046195729/250000000000000 : ℝ)) (X := (54731688030539829709/50000000000000000000 : ℝ)) (by norm_num) 135 32 (by norm_num) hpowers
    exact h
  have major_s5_1 : P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1))+(55094264491243/2426050000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 2 0))+(53226659423337/2426050000000000 : ℝ)*((-1 : ℝ)*(X 0 2+X 2 2)) := by
    have hh := chart_majorant (a := (135/32 : ℝ)) (rho := (48521/100000 : ℝ)) (alpha := (55094264491243/2426050000000000 : ℝ)) (beta := (53226659423337/2426050000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s5_pow1,s5_corner1a]) (by linarith only [s5_pow1,s5_corner1b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, true]] hX 1 (by
        change ((1 : ℝ)*pair X 1 0) ≤ (48521/100000 : ℝ)*((1 : ℝ)*pair X 1 1)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s4_1])
    change lpNorm p (pair X 1) ≤ ((1 : ℝ)*pair X 1 1)+(55094264491243/2426050000000000 : ℝ)*((1 : ℝ)*pair X 1 0)+(53226659423337/2426050000000000 : ℝ)*((-1 : ℝ)*pair X 1 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s5_pow2 : (49033/100000 : ℝ) ^ (135/32 : ℝ) ≤ (1236483208548462109/25000000000000000000 : ℝ) := by
    have hpowers : (49033/100000 : ℝ)^135 ≤ (1236483208548462109/25000000000000000000 : ℝ)^32 := by
      have hnat : (49033 : ℕ)^135*25000000000000000000^32 ≤ 1236483208548462109^32*100000^135 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        49033 100000 1236483208548462109 25000000000000000000 135 32 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (49033/100000 : ℝ)) (X := (1236483208548462109/25000000000000000000 : ℝ)) (by norm_num) (by norm_num) 135 32 (by norm_num) hpowers
    exact h
  have s5_corner2a : (26236483208548462109/25000000000000000000 : ℝ) ≤ (2023017419119397/2000000000000000 : ℝ) ^ (135/32 : ℝ) := by
    have hpowers : (26236483208548462109/25000000000000000000 : ℝ)^32 ≤ (2023017419119397/2000000000000000 : ℝ)^135 := by
      have hnat : (26236483208548462109 : ℕ)^32*2000000000000000^135 ≤ 2023017419119397^135*25000000000000000000^32 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        26236483208548462109 25000000000000000000 2023017419119397 2000000000000000 32 135 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2023017419119397/2000000000000000 : ℝ)) (X := (26236483208548462109/25000000000000000000 : ℝ)) (by norm_num) 135 32 (by norm_num) hpowers
    exact h
  have s5_corner2b : (13736483208548462109/12500000000000000000 : ℝ) ≤ (5113053725679767/5000000000000000 : ℝ) ^ (135/32 : ℝ) := by
    have hpowers : (13736483208548462109/12500000000000000000 : ℝ)^32 ≤ (5113053725679767/5000000000000000 : ℝ)^135 := by
      have hnat : (13736483208548462109 : ℕ)^32*5000000000000000^135 ≤ 5113053725679767^135*12500000000000000000^32 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        13736483208548462109 12500000000000000000 5113053725679767 5000000000000000 32 135 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5113053725679767/5000000000000000 : ℝ)) (X := (13736483208548462109/12500000000000000000 : ℝ)) (by norm_num) 135 32 (by norm_num) hpowers
    exact h
  have major_s5_2 : P 2 ≤ ((1 : ℝ)*(X 0 2+X 1 2))+(23017419119397/980660000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 1 0))+(111020355762549/4903300000000000 : ℝ)*((1 : ℝ)*(X 0 1+X 1 1)) := by
    have hh := chart_majorant (a := (135/32 : ℝ)) (rho := (49033/100000 : ℝ)) (alpha := (23017419119397/980660000000000 : ℝ)) (beta := (111020355762549/4903300000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s5_pow2,s5_corner2a]) (by linarith only [s5_pow2,s5_corner2b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, true]] hX 2 (by
        change ((1 : ℝ)*pair X 2 0) ≤ (49033/100000 : ℝ)*((1 : ℝ)*pair X 2 2)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s4_2])
    change lpNorm p (pair X 2) ≤ ((1 : ℝ)*pair X 2 2)+(23017419119397/980660000000000 : ℝ)*((1 : ℝ)*pair X 2 0)+(111020355762549/4903300000000000 : ℝ)*((1 : ℝ)*pair X 2 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have sp_s5_0 : ((-602735211/2500000000 : ℝ)*X 0 0+(1114090183/2000000000 : ℝ)*X 0 1+(4762924427/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c307055_s5_s5_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s5_1 : ((4764773443/10000000000 : ℝ)*X 1 0+(-807451559/5000000000 : ℝ)*X 1 1+(6141072847/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c307055_s5_s5_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s5_2 : ((4759180259/10000000000 : ℝ)*X 2 0+(278065407/500000000 : ℝ)*X 2 1+(-2427366911/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c307055_s5_s5_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s5_6 : ((582210013/1000000000 : ℝ)*X 0 0+(2051751619/5000000000 : ℝ)*X 0 1+(2865618481/10000000000 : ℝ)*X 0 2+(582210013/1000000000 : ℝ)*X 1 0+(2051751619/5000000000 : ℝ)*X 1 1+(2865618481/10000000000 : ℝ)*X 1 2+(582210013/1000000000 : ℝ)*X 2 0+(2051751619/5000000000 : ℝ)*X 2 1+(2865618481/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c307055_s5_s5_6 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s5_7 : ((-1113499711/5000000000 : ℝ)*X 0 0+(1010997173/2000000000 : ℝ)*X 0 1+(5429446967/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c307055_s5_s5_7 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s5_8 : ((931742513/2000000000 : ℝ)*X 1 0+(-134626171/1250000000 : ℝ)*X 1 1+(6570970417/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c307055_s5_s5_8 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s5_9 : ((2326548749/5000000000 : ℝ)*X 2 0+(6126936657/10000000000 : ℝ)*X 2 1+(-1788636613/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c307055_s5_s5_9 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s5_13 : ((2707263719/5000000000 : ℝ)*X 0 0+(2618001659/5000000000 : ℝ)*X 0 1+(160723/800000 : ℝ)*X 0 2+(2707263719/5000000000 : ℝ)*X 1 0+(2618001659/5000000000 : ℝ)*X 1 1+(160723/800000 : ℝ)*X 1 2+(2707263719/5000000000 : ℝ)*X 2 0+(2618001659/5000000000 : ℝ)*X 2 1+(160723/800000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c307055_s5_s5_13 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s5_14 : ((-853890221/5000000000 : ℝ)*X 0 0+(671867861/1250000000 : ℝ)*X 0 1+(5493020581/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c307055_s5_s5_14 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s5_15 : ((1094651467/2500000000 : ℝ)*X 1 0+(-1500052677/10000000000 : ℝ)*X 1 1+(1641142791/2500000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c307055_s5_s5_15 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s5_16 : ((171564111/312500000 : ℝ)*X 2 0+(1073153103/2000000000 : ℝ)*X 2 1+(-862531401/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c307055_s5_s5_16 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s5_20 : ((6675353891/10000000000 : ℝ)*X 0 0+(3848129481/10000000000 : ℝ)*X 0 1+(1011266611/5000000000 : ℝ)*X 0 2+(6675353891/10000000000 : ℝ)*X 1 0+(3848129481/10000000000 : ℝ)*X 1 1+(1011266611/5000000000 : ℝ)*X 1 2+(6675353891/10000000000 : ℝ)*X 2 0+(3848129481/10000000000 : ℝ)*X 2 1+(1011266611/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c307055_s5_s5_20 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s5_21 : ((-339327161/2000000000 : ℝ)*X 0 0+(6045581731/10000000000 : ℝ)*X 0 1+(2404334763/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c307055_s5_s5_21 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s5_22 : ((2753406867/5000000000 : ℝ)*X 1 0+(-527875287/5000000000 : ℝ)*X 1 1+(5784754183/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c307055_s5_s5_22 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s5_23 : ((2165944697/5000000000 : ℝ)*X 2 0+(3074098033/5000000000 : ℝ)*X 2 1+(-2171922233/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c307055_s5_s5_23 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s5_27 : ((3381016247/5000000000 : ℝ)*X 0 0+(3146875173/10000000000 : ℝ)*X 0 1+(673686577/2500000000 : ℝ)*X 0 2+(3381016247/5000000000 : ℝ)*X 1 0+(3146875173/10000000000 : ℝ)*X 1 1+(673686577/2500000000 : ℝ)*X 1 2+(3381016247/5000000000 : ℝ)*X 2 0+(3146875173/10000000000 : ℝ)*X 2 1+(673686577/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c307055_s5_s5_27 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have ratio_s5_0 : (0 : ℝ) ≤ ((2939/10000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(2939/10000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (3452178851228227986950617844871/283187866872790000000000000000000000 : ℝ) := by norm_num
    linear_combination (765001693291/1000000000000 : ℝ)*(base49) + (487723/500000000000 : ℝ)*(base59) + (2373701/1000000000000 : ℝ)*(base60) + (1704440213537/250000000000 : ℝ)*(major_s5_0) + (1704440213537/250000000000 : ℝ)*(major_s5_1) + (1704440213537/250000000000 : ℝ)*(major_s5_2) + (34256691/500000000000 : ℝ)*(sp_s5_0) + (7764297/250000000000 : ℝ)*(sp_s5_6) + (9249570346151/1000000000000 : ℝ)*(sp_s5_7) + (9249534195751/1000000000000 : ℝ)*(sp_s5_8) + (9249450544301/1000000000000 : ℝ)*(sp_s5_9) + (877169545619/200000000000 : ℝ)*(sp_s5_13) + (104663781/1000000000000 : ℝ)*(sp_s5_15) + (5884851/31250000000 : ℝ)*(sp_s5_23) + (1096469696321/250000000000 : ℝ)*(f.failure) + (2312409714883/250000000000 : ℝ)*(f.sum) + (64169136732009677351/59478254825000000000000000000000 : ℝ)*base63 + (962869270429709/2451650000000000000000000000 : ℝ)*base64 + (1654241737315571/2426050000000000000000000000 : ℝ)*base66 + (415980250929369/490330000000000000000000000 : ℝ)*base69 + (4624661788668625513/29181989950000000000000000000000 : ℝ)*base71 + (121831149214913/595150000000000000000000000 : ℝ)*base73 + (1103877905849/151628125000000000000000000 : ℝ)*base75 + (25008213532963/119030000000000000000000000 : ℝ)*base76 + (170530780858404389/5775454630000000000000000000000 : ℝ)*base79 + (1/1000000000000 : ℝ)*base81 + (1/1000000000000 : ℝ)*base85 + (851/3125000000000000 : ℝ)*base87 + (851/3125000000000000 : ℝ)*base89 + (851/3125000000000000 : ℝ)*base91 + (1/1000000000000 : ℝ)*base92 + hcertificate_margin
  have ratio_s5_1 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(3027/10000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(3027/10000 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (1131058181719923109474402113/118956509650000000000000000000000 : ℝ) := by norm_num
    linear_combination (135549049229/200000000000 : ℝ)*(base49) + (2801181/1000000000000 : ℝ)*(base60) + (6598438473823/1000000000000 : ℝ)*(major_s5_0) + (6598438473823/1000000000000 : ℝ)*(major_s5_1) + (6598438473823/1000000000000 : ℝ)*(major_s5_2) + (64916053/1000000000000 : ℝ)*(sp_s5_1) + (37023971/1000000000000 : ℝ)*(sp_s5_2) + (12862687/200000000000 : ℝ)*(sp_s5_7) + (22964657/1000000000000 : ℝ)*(sp_s5_8) + (8952021192321/1000000000000 : ℝ)*(sp_s5_14) + (4475998812523/500000000000 : ℝ)*(sp_s5_15) + (1790409696357/200000000000 : ℝ)*(sp_s5_16) + (4244717453619/1000000000000 : ℝ)*(sp_s5_20) + (8852359/125000000000 : ℝ)*(sp_s5_27) + (4244788272491/1000000000000 : ℝ)*(f.failure) + (2238021376439/250000000000 : ℝ)*(f.sum) + (132083353017238156679/237913019300000000000000000000000 : ℝ)*base63 + (2186915466681887/4903300000000000000000000000 : ℝ)*base65 + (1117583514152949/2426050000000000000000000000 : ℝ)*base67 + (981178522084737/980660000000000000000000000 : ℝ)*base69 + (88832696228633673/7295497487500000000000000000000 : ℝ)*base70 + (721786130032231/1190300000000000000000000000 : ℝ)*base73 + (1931911901930859/2426050000000000000000000000 : ℝ)*base75 + (156005596149077/238060000000000000000000000 : ℝ)*base77 + (161208132265421581/11550909260000000000000000000000 : ℝ)*base78 + (14879/12500000000000000 : ℝ)*base86 + (14879/12500000000000000 : ℝ)*base88 + (14879/12500000000000000 : ℝ)*base90 + hcertificate_margin
  have ratio_s5_2 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(1867/6250 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(1867/6250 : ℝ)*X 1 2) := by
    have hcertificate_margin : (0 : ℝ) ≤ (89956651483815635929597773/5836397990000000000000000000000 : ℝ) := by norm_num
    linear_combination (95611234227/1000000000000 : ℝ)*(base40) + (661432984323/1000000000000 : ℝ)*(base49) + (3630867/500000000000 : ℝ)*(base59) + (630361361419/100000000000 : ℝ)*(major_s5_0) + (630361361419/100000000000 : ℝ)*(major_s5_1) + (630361361419/100000000000 : ℝ)*(major_s5_2) + (47159547/1000000000000 : ℝ)*(sp_s5_0) + (60410987/1000000000000 : ℝ)*(sp_s5_2) + (35966231/1000000000000 : ℝ)*(sp_s5_9) + (88814939/500000000000 : ℝ)*(sp_s5_20) + (4276024031439/500000000000 : ℝ)*(sp_s5_21) + (342083808897/40000000000 : ℝ)*(sp_s5_22) + (8551998845207/1000000000000 : ℝ)*(sp_s5_23) + (4054949238393/1000000000000 : ℝ)*(sp_s5_27) + (4055126868271/1000000000000 : ℝ)*(f.failure) + (342083808897/40000000000 : ℝ)*(f.sum) + (2760874367023285911/23791301930000000000000000000000 : ℝ)*base63 + (286433551904759/490330000000000000000000000 : ℝ)*base64 + (186509842212403/485210000000000000000000000 : ℝ)*base66 + (10254721741431/98066000000000000000000000 : ℝ)*base68 + (701726727159583637/1167279598000000000000000000000 : ℝ)*base70 + (4618860248479/59515000000000000000000000 : ℝ)*base73 + (12536329923983/97042000000000000000000000 : ℝ)*base74 + (53086223650843/119030000000000000000000000 : ℝ)*base76 + (503738651869161079/2887727315000000000000000000000 : ℝ)*base79 + (1199/12500000000000000 : ℝ)*base86 + (1199/12500000000000000 : ℝ)*base88 + (1199/12500000000000000 : ℝ)*base90 + hcertificate_margin
  exact ⟨ratio_s5_0,ratio_s5_1,ratio_s5_2⟩

end HlawkaSchatten.DiagonalCutoff4

theorem solution (p : ℝ) (hpa : (135/32 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (19431/12500 : ℝ) (92559/50000 : ℝ) (4817/6250 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, true]])
    (hprev4 : (0 : ℝ) ≤ ((11903/25000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(11903/25000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(48521/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(48521/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(49033/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(49033/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((2939/10000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(2939/10000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(3027/10000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(3027/10000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(1867/6250 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(1867/6250 : ℝ)*X 1 2) := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c307055_s5 p hpa hpb X hX hprev4

#print axioms solution
