-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c301061_s8
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T14:38:30.191448+00:00
-- url     : https://prove2.me/submissions/fdc68407-3881-4b31-aaf6-0b0f5492bd0b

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
theorem collision_support_c301061_s8_s8_0 (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-1303258797/5000000000 : ℝ)*x 0 + (573116147/1250000000 : ℝ)*x 1 + (571926577/1000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1303258797/5000000000 : ℝ)^65 ≤ (4200747711641/25000000000000 : ℝ)^49 := by
    have hnat : (1303258797 : ℕ)^65*25000000000000^49 ≤ 4200747711641^49*5000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1303258797 5000000000 4200747711641 25000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (573116147/1250000000 : ℝ)^65 ≤ (8885612645591/25000000000000 : ℝ)^49 := by
    have hnat : (573116147 : ℕ)^65*25000000000000^49 ≤ 8885612645591^49*1250000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      573116147 1250000000 8885612645591 25000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (571926577/1000000000 : ℝ)^65 ≤ (47654558559101/100000000000000 : ℝ)^49 := by
    have hnat : (571926577 : ℕ)^65*100000000000000^49 ≤ 47654558559101^49*1000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      571926577 1000000000 47654558559101 100000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (65/16 : ℝ)) 65 49 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1303258797/5000000000 : ℝ), (573116147/1250000000 : ℝ), (571926577/1000000000 : ℝ)] ![(4200747711641/25000000000000 : ℝ), (8885612645591/25000000000000 : ℝ), (47654558559101/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1303258797/5000000000 : ℝ)|^65 ≤ (4200747711641/25000000000000 : ℝ)^49
        have hw : |(-1303258797/5000000000 : ℝ)|=(1303258797/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(573116147/1250000000 : ℝ)|^65 ≤ (8885612645591/25000000000000 : ℝ)^49
        have hw : |(573116147/1250000000 : ℝ)|=(573116147/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(571926577/1000000000 : ℝ)|^65 ≤ (47654558559101/100000000000000 : ℝ)^49
        have hw : |(571926577/1000000000 : ℝ)|=(571926577/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c301061_s8_s8_2 (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ)) (x : Fin 3 → ℝ) :
    (2389071257/5000000000 : ℝ)*x 0 + (1221380303/2000000000 : ℝ)*x 1 + (-36497391/200000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2389071257/5000000000 : ℝ)^65 ≤ (18771430962489/50000000000000 : ℝ)^49 := by
    have hnat : (2389071257 : ℕ)^65*50000000000000^49 ≤ 18771430962489^49*5000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2389071257 5000000000 18771430962489 50000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1221380303/2000000000 : ℝ)^65 ≤ (51985818825903/100000000000000 : ℝ)^49 := by
    have hnat : (1221380303 : ℕ)^65*100000000000000^49 ≤ 51985818825903^49*2000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1221380303 2000000000 51985818825903 100000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (36497391/200000000 : ℝ)^65 ≤ (10471319233953/100000000000000 : ℝ)^49 := by
    have hnat : (36497391 : ℕ)^65*100000000000000^49 ≤ 10471319233953^49*200000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      36497391 200000000 10471319233953 100000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (65/16 : ℝ)) 65 49 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2389071257/5000000000 : ℝ), (1221380303/2000000000 : ℝ), (-36497391/200000000 : ℝ)] ![(18771430962489/50000000000000 : ℝ), (51985818825903/100000000000000 : ℝ), (10471319233953/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2389071257/5000000000 : ℝ)|^65 ≤ (18771430962489/50000000000000 : ℝ)^49
        have hw : |(2389071257/5000000000 : ℝ)|=(2389071257/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1221380303/2000000000 : ℝ)|^65 ≤ (51985818825903/100000000000000 : ℝ)^49
        have hw : |(1221380303/2000000000 : ℝ)|=(1221380303/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-36497391/200000000 : ℝ)|^65 ≤ (10471319233953/100000000000000 : ℝ)^49
        have hw : |(-36497391/200000000 : ℝ)|=(36497391/200000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c301061_s8_s8_6 (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ)) (x : Fin 3 → ℝ) :
    (1441760541/2500000000 : ℝ)*x 0 + (3311988921/10000000000 : ℝ)*x 1 + (781060859/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1441760541/2500000000 : ℝ)^65 ≤ (3011459466613/6250000000000 : ℝ)^49 := by
    have hnat : (1441760541 : ℕ)^65*6250000000000^49 ≤ 3011459466613^49*2500000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1441760541 2500000000 3011459466613 6250000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3311988921/10000000000 : ℝ)^65 ≤ (23087834573107/100000000000000 : ℝ)^49 := by
    have hnat : (3311988921 : ℕ)^65*100000000000000^49 ≤ 23087834573107^49*10000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3311988921 10000000000 23087834573107 100000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (781060859/2000000000 : ℝ)^65 ≤ (5745762788731/20000000000000 : ℝ)^49 := by
    have hnat : (781060859 : ℕ)^65*20000000000000^49 ≤ 5745762788731^49*2000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      781060859 2000000000 5745762788731 20000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (65/16 : ℝ)) 65 49 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1441760541/2500000000 : ℝ), (3311988921/10000000000 : ℝ), (781060859/2000000000 : ℝ)] ![(3011459466613/6250000000000 : ℝ), (23087834573107/100000000000000 : ℝ), (5745762788731/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1441760541/2500000000 : ℝ)|^65 ≤ (3011459466613/6250000000000 : ℝ)^49
        have hw : |(1441760541/2500000000 : ℝ)|=(1441760541/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3311988921/10000000000 : ℝ)|^65 ≤ (23087834573107/100000000000000 : ℝ)^49
        have hw : |(3311988921/10000000000 : ℝ)|=(3311988921/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(781060859/2000000000 : ℝ)|^65 ≤ (5745762788731/20000000000000 : ℝ)^49
        have hw : |(781060859/2000000000 : ℝ)|=(781060859/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c301061_s8_s8_7 (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-652008271/2500000000 : ℝ)*x 0 + (4134063293/10000000000 : ℝ)*x 1 + (6126020867/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (652008271/2500000000 : ℝ)^65 ≤ (4203987954103/25000000000000 : ℝ)^49 := by
    have hnat : (652008271 : ℕ)^65*25000000000000^49 ≤ 4203987954103^49*2500000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      652008271 2500000000 4203987954103 25000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4134063293/10000000000 : ℝ)^65 ≤ (15491109092587/50000000000000 : ℝ)^49 := by
    have hnat : (4134063293 : ℕ)^65*50000000000000^49 ≤ 15491109092587^49*10000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4134063293 10000000000 15491109092587 50000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (6126020867/10000000000 : ℝ)^65 ≤ (1044036599769/2000000000000 : ℝ)^49 := by
    have hnat : (6126020867 : ℕ)^65*2000000000000^49 ≤ 1044036599769^49*10000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6126020867 10000000000 1044036599769 2000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (65/16 : ℝ)) 65 49 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-652008271/2500000000 : ℝ), (4134063293/10000000000 : ℝ), (6126020867/10000000000 : ℝ)] ![(4203987954103/25000000000000 : ℝ), (15491109092587/50000000000000 : ℝ), (1044036599769/2000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-652008271/2500000000 : ℝ)|^65 ≤ (4203987954103/25000000000000 : ℝ)^49
        have hw : |(-652008271/2500000000 : ℝ)|=(652008271/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4134063293/10000000000 : ℝ)|^65 ≤ (15491109092587/50000000000000 : ℝ)^49
        have hw : |(4134063293/10000000000 : ℝ)|=(4134063293/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(6126020867/10000000000 : ℝ)|^65 ≤ (1044036599769/2000000000000 : ℝ)^49
        have hw : |(6126020867/10000000000 : ℝ)|=(6126020867/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c301061_s8_s8_8 (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ)) (x : Fin 3 → ℝ) :
    (281248567/625000000 : ℝ)*x 0 + (-2242999687/10000000000 : ℝ)*x 1 + (3034620853/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (281248567/625000000 : ℝ)^65 ≤ (34671517341729/100000000000000 : ℝ)^49 := by
    have hnat : (281248567 : ℕ)^65*100000000000000^49 ≤ 34671517341729^49*625000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      281248567 625000000 34671517341729 100000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2242999687/10000000000 : ℝ)^65 ≤ (13767499787241/100000000000000 : ℝ)^49 := by
    have hnat : (2242999687 : ℕ)^65*100000000000000^49 ≤ 13767499787241^49*10000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2242999687 10000000000 13767499787241 100000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3034620853/5000000000 : ℝ)^65 ≤ (51560982857403/100000000000000 : ℝ)^49 := by
    have hnat : (3034620853 : ℕ)^65*100000000000000^49 ≤ 51560982857403^49*5000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3034620853 5000000000 51560982857403 100000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (65/16 : ℝ)) 65 49 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(281248567/625000000 : ℝ), (-2242999687/10000000000 : ℝ), (3034620853/5000000000 : ℝ)] ![(34671517341729/100000000000000 : ℝ), (13767499787241/100000000000000 : ℝ), (51560982857403/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(281248567/625000000 : ℝ)|^65 ≤ (34671517341729/100000000000000 : ℝ)^49
        have hw : |(281248567/625000000 : ℝ)|=(281248567/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2242999687/10000000000 : ℝ)|^65 ≤ (13767499787241/100000000000000 : ℝ)^49
        have hw : |(-2242999687/10000000000 : ℝ)|=(2242999687/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(3034620853/5000000000 : ℝ)|^65 ≤ (51560982857403/100000000000000 : ℝ)^49
        have hw : |(3034620853/5000000000 : ℝ)|=(3034620853/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c301061_s8_s8_9 (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ)) (x : Fin 3 → ℝ) :
    (2271615993/5000000000 : ℝ)*x 0 + (6647963561/10000000000 : ℝ)*x 1 + (-130378469/1000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2271615993/5000000000 : ℝ)^65 ≤ (35114304318407/100000000000000 : ℝ)^49 := by
    have hnat : (2271615993 : ℕ)^65*100000000000000^49 ≤ 35114304318407^49*5000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2271615993 5000000000 35114304318407 100000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (6647963561/10000000000 : ℝ)^65 ≤ (58182320752291/100000000000000 : ℝ)^49 := by
    have hnat : (6647963561 : ℕ)^65*100000000000000^49 ≤ 58182320752291^49*10000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6647963561 10000000000 58182320752291 100000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (130378469/1000000000 : ℝ)^65 ≤ (3351687460249/50000000000000 : ℝ)^49 := by
    have hnat : (130378469 : ℕ)^65*50000000000000^49 ≤ 3351687460249^49*1000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      130378469 1000000000 3351687460249 50000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (65/16 : ℝ)) 65 49 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2271615993/5000000000 : ℝ), (6647963561/10000000000 : ℝ), (-130378469/1000000000 : ℝ)] ![(35114304318407/100000000000000 : ℝ), (58182320752291/100000000000000 : ℝ), (3351687460249/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2271615993/5000000000 : ℝ)|^65 ≤ (35114304318407/100000000000000 : ℝ)^49
        have hw : |(2271615993/5000000000 : ℝ)|=(2271615993/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(6647963561/10000000000 : ℝ)|^65 ≤ (58182320752291/100000000000000 : ℝ)^49
        have hw : |(6647963561/10000000000 : ℝ)|=(6647963561/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-130378469/1000000000 : ℝ)|^65 ≤ (3351687460249/50000000000000 : ℝ)^49
        have hw : |(-130378469/1000000000 : ℝ)|=(130378469/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c301061_s8_s8_13 (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ)) (x : Fin 3 → ℝ) :
    (5752464381/10000000000 : ℝ)*x 0 + (407554543/1000000000 : ℝ)*x 1 + (629436143/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5752464381/10000000000 : ℝ)^65 ≤ (48021851191393/100000000000000 : ℝ)^49 := by
    have hnat : (5752464381 : ℕ)^65*100000000000000^49 ≤ 48021851191393^49*10000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5752464381 10000000000 48021851191393 100000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (407554543/1000000000 : ℝ)^65 ≤ (237514145339/781250000000 : ℝ)^49 := by
    have hnat : (407554543 : ℕ)^65*781250000000^49 ≤ 237514145339^49*1000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      407554543 1000000000 237514145339 781250000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (629436143/2000000000 : ℝ)^65 ≤ (2697042273081/12500000000000 : ℝ)^49 := by
    have hnat : (629436143 : ℕ)^65*12500000000000^49 ≤ 2697042273081^49*2000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      629436143 2000000000 2697042273081 12500000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (65/16 : ℝ)) 65 49 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5752464381/10000000000 : ℝ), (407554543/1000000000 : ℝ), (629436143/2000000000 : ℝ)] ![(48021851191393/100000000000000 : ℝ), (237514145339/781250000000 : ℝ), (2697042273081/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5752464381/10000000000 : ℝ)|^65 ≤ (48021851191393/100000000000000 : ℝ)^49
        have hw : |(5752464381/10000000000 : ℝ)|=(5752464381/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(407554543/1000000000 : ℝ)|^65 ≤ (237514145339/781250000000 : ℝ)^49
        have hw : |(407554543/1000000000 : ℝ)|=(407554543/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(629436143/2000000000 : ℝ)|^65 ≤ (2697042273081/12500000000000 : ℝ)^49
        have hw : |(629436143/2000000000 : ℝ)|=(629436143/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c301061_s8_s8_14 (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-1947509351/10000000000 : ℝ)*x 0 + (2332392761/5000000000 : ℝ)*x 1 + (6127550153/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1947509351/10000000000 : ℝ)^65 ≤ (11414920064683/100000000000000 : ℝ)^49 := by
    have hnat : (1947509351 : ℕ)^65*100000000000000^49 ≤ 11414920064683^49*10000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1947509351 10000000000 11414920064683 100000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2332392761/5000000000 : ℝ)^65 ≤ (36365962485487/100000000000000 : ℝ)^49 := by
    have hnat : (2332392761 : ℕ)^65*100000000000000^49 ≤ 36365962485487^49*5000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2332392761 5000000000 36365962485487 100000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (6127550153/10000000000 : ℝ)^65 ≤ (52219117438757/100000000000000 : ℝ)^49 := by
    have hnat : (6127550153 : ℕ)^65*100000000000000^49 ≤ 52219117438757^49*10000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6127550153 10000000000 52219117438757 100000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (65/16 : ℝ)) 65 49 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1947509351/10000000000 : ℝ), (2332392761/5000000000 : ℝ), (6127550153/10000000000 : ℝ)] ![(11414920064683/100000000000000 : ℝ), (36365962485487/100000000000000 : ℝ), (52219117438757/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1947509351/10000000000 : ℝ)|^65 ≤ (11414920064683/100000000000000 : ℝ)^49
        have hw : |(-1947509351/10000000000 : ℝ)|=(1947509351/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2332392761/5000000000 : ℝ)|^65 ≤ (36365962485487/100000000000000 : ℝ)^49
        have hw : |(2332392761/5000000000 : ℝ)|=(2332392761/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(6127550153/10000000000 : ℝ)|^65 ≤ (52219117438757/100000000000000 : ℝ)^49
        have hw : |(6127550153/10000000000 : ℝ)|=(6127550153/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c301061_s8_s8_15 (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ)) (x : Fin 3 → ℝ) :
    (1082862287/2500000000 : ℝ)*x 0 + (-1224061189/5000000000 : ℝ)*x 1 + (3035386151/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1082862287/2500000000 : ℝ)^65 ≤ (32959669101473/100000000000000 : ℝ)^49 := by
    have hnat : (1082862287 : ℕ)^65*100000000000000^49 ≤ 32959669101473^49*2500000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1082862287 2500000000 32959669101473 100000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1224061189/5000000000 : ℝ)^65 ≤ (7731049141181/50000000000000 : ℝ)^49 := by
    have hnat : (1224061189 : ℕ)^65*50000000000000^49 ≤ 7731049141181^49*5000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1224061189 5000000000 7731049141181 50000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3035386151/5000000000 : ℝ)^65 ≤ (51578232594667/100000000000000 : ℝ)^49 := by
    have hnat : (3035386151 : ℕ)^65*100000000000000^49 ≤ 51578232594667^49*5000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3035386151 5000000000 51578232594667 100000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (65/16 : ℝ)) 65 49 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1082862287/2500000000 : ℝ), (-1224061189/5000000000 : ℝ), (3035386151/5000000000 : ℝ)] ![(32959669101473/100000000000000 : ℝ), (7731049141181/50000000000000 : ℝ), (51578232594667/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1082862287/2500000000 : ℝ)|^65 ≤ (32959669101473/100000000000000 : ℝ)^49
        have hw : |(1082862287/2500000000 : ℝ)|=(1082862287/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1224061189/5000000000 : ℝ)|^65 ≤ (7731049141181/50000000000000 : ℝ)^49
        have hw : |(-1224061189/5000000000 : ℝ)|=(1224061189/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(3035386151/5000000000 : ℝ)|^65 ≤ (51578232594667/100000000000000 : ℝ)^49
        have hw : |(3035386151/5000000000 : ℝ)|=(3035386151/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c301061_s8_s8_16 (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ)) (x : Fin 3 → ℝ) :
    (5462532733/10000000000 : ℝ)*x 0 + (5792810977/10000000000 : ℝ)*x 1 + (-1302256133/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5462532733/10000000000 : ℝ)^65 ≤ (5604736306199/12500000000000 : ℝ)^49 := by
    have hnat : (5462532733 : ℕ)^65*12500000000000^49 ≤ 5604736306199^49*10000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5462532733 10000000000 5604736306199 12500000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5792810977/10000000000 : ℝ)^65 ≤ (48469157873409/100000000000000 : ℝ)^49 := by
    have hnat : (5792810977 : ℕ)^65*100000000000000^49 ≤ 48469157873409^49*10000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5792810977 10000000000 48469157873409 100000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1302256133/10000000000 : ℝ)^65 ≤ (6692951664867/100000000000000 : ℝ)^49 := by
    have hnat : (1302256133 : ℕ)^65*100000000000000^49 ≤ 6692951664867^49*10000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1302256133 10000000000 6692951664867 100000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (65/16 : ℝ)) 65 49 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5462532733/10000000000 : ℝ), (5792810977/10000000000 : ℝ), (-1302256133/10000000000 : ℝ)] ![(5604736306199/12500000000000 : ℝ), (48469157873409/100000000000000 : ℝ), (6692951664867/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5462532733/10000000000 : ℝ)|^65 ≤ (5604736306199/12500000000000 : ℝ)^49
        have hw : |(5462532733/10000000000 : ℝ)|=(5462532733/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5792810977/10000000000 : ℝ)|^65 ≤ (48469157873409/100000000000000 : ℝ)^49
        have hw : |(5792810977/10000000000 : ℝ)|=(5792810977/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1302256133/10000000000 : ℝ)|^65 ≤ (6692951664867/100000000000000 : ℝ)^49
        have hw : |(-1302256133/10000000000 : ℝ)|=(1302256133/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c301061_s8_s8_20 (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ)) (x : Fin 3 → ℝ) :
    (6589325343/10000000000 : ℝ)*x 0 + (3077879591/10000000000 : ℝ)*x 1 + (3144185499/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (6589325343/10000000000 : ℝ)^65 ≤ (28751266499141/50000000000000 : ℝ)^49 := by
    have hnat : (6589325343 : ℕ)^65*50000000000000^49 ≤ 28751266499141^49*10000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6589325343 10000000000 28751266499141 50000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3077879591/10000000000 : ℝ)^65 ≤ (20948364210457/100000000000000 : ℝ)^49 := by
    have hnat : (3077879591 : ℕ)^65*100000000000000^49 ≤ 20948364210457^49*10000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3077879591 10000000000 20948364210457 100000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3144185499/10000000000 : ℝ)^65 ≤ (21549102770623/100000000000000 : ℝ)^49 := by
    have hnat : (3144185499 : ℕ)^65*100000000000000^49 ≤ 21549102770623^49*10000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3144185499 10000000000 21549102770623 100000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (65/16 : ℝ)) 65 49 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(6589325343/10000000000 : ℝ), (3077879591/10000000000 : ℝ), (3144185499/10000000000 : ℝ)] ![(28751266499141/50000000000000 : ℝ), (20948364210457/100000000000000 : ℝ), (21549102770623/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(6589325343/10000000000 : ℝ)|^65 ≤ (28751266499141/50000000000000 : ℝ)^49
        have hw : |(6589325343/10000000000 : ℝ)|=(6589325343/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3077879591/10000000000 : ℝ)|^65 ≤ (20948364210457/100000000000000 : ℝ)^49
        have hw : |(3077879591/10000000000 : ℝ)|=(3077879591/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(3144185499/10000000000 : ℝ)|^65 ≤ (21549102770623/100000000000000 : ℝ)^49
        have hw : |(3144185499/10000000000 : ℝ)|=(3144185499/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c301061_s8_s8_21 (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-1938729827/10000000000 : ℝ)*x 0 + (5023201629/10000000000 : ℝ)*x 1 + (5798748841/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1938729827/10000000000 : ℝ)^65 ≤ (11346707955007/100000000000000 : ℝ)^49 := by
    have hnat : (1938729827 : ℕ)^65*100000000000000^49 ≤ 11346707955007^49*10000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1938729827 10000000000 11346707955007 100000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5023201629/10000000000 : ℝ)^65 ≤ (40118217327511/100000000000000 : ℝ)^49 := by
    have hnat : (5023201629 : ℕ)^65*100000000000000^49 ≤ 40118217327511^49*10000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5023201629 10000000000 40118217327511 100000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5798748841/10000000000 : ℝ)^65 ≤ (24267537350491/50000000000000 : ℝ)^49 := by
    have hnat : (5798748841 : ℕ)^65*50000000000000^49 ≤ 24267537350491^49*10000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5798748841 10000000000 24267537350491 50000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (65/16 : ℝ)) 65 49 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1938729827/10000000000 : ℝ), (5023201629/10000000000 : ℝ), (5798748841/10000000000 : ℝ)] ![(11346707955007/100000000000000 : ℝ), (40118217327511/100000000000000 : ℝ), (24267537350491/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1938729827/10000000000 : ℝ)|^65 ≤ (11346707955007/100000000000000 : ℝ)^49
        have hw : |(-1938729827/10000000000 : ℝ)|=(1938729827/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5023201629/10000000000 : ℝ)|^65 ≤ (40118217327511/100000000000000 : ℝ)^49
        have hw : |(5023201629/10000000000 : ℝ)|=(5023201629/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5798748841/10000000000 : ℝ)|^65 ≤ (24267537350491/50000000000000 : ℝ)^49
        have hw : |(5798748841/10000000000 : ℝ)|=(5798748841/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c301061_s8_s8_22 (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ)) (x : Fin 3 → ℝ) :
    (5428054239/10000000000 : ℝ)*x 0 + (-2012129217/10000000000 : ℝ)*x 1 + (5350034313/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5428054239/10000000000 : ℝ)^65 ≤ (44462858492921/100000000000000 : ℝ)^49 := by
    have hnat : (5428054239 : ℕ)^65*100000000000000^49 ≤ 44462858492921^49*10000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5428054239 10000000000 44462858492921 100000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2012129217/10000000000 : ℝ)^65 ≤ (5960026566509/50000000000000 : ℝ)^49 := by
    have hnat : (2012129217 : ℕ)^65*50000000000000^49 ≤ 5960026566509^49*10000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2012129217 10000000000 5960026566509 50000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5350034313/10000000000 : ℝ)^65 ≤ (43617088360249/100000000000000 : ℝ)^49 := by
    have hnat : (5350034313 : ℕ)^65*100000000000000^49 ≤ 43617088360249^49*10000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5350034313 10000000000 43617088360249 100000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (65/16 : ℝ)) 65 49 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5428054239/10000000000 : ℝ), (-2012129217/10000000000 : ℝ), (5350034313/10000000000 : ℝ)] ![(44462858492921/100000000000000 : ℝ), (5960026566509/50000000000000 : ℝ), (43617088360249/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5428054239/10000000000 : ℝ)|^65 ≤ (44462858492921/100000000000000 : ℝ)^49
        have hw : |(5428054239/10000000000 : ℝ)|=(5428054239/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2012129217/10000000000 : ℝ)|^65 ≤ (5960026566509/50000000000000 : ℝ)^49
        have hw : |(-2012129217/10000000000 : ℝ)|=(2012129217/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5350034313/10000000000 : ℝ)|^65 ≤ (43617088360249/100000000000000 : ℝ)^49
        have hw : |(5350034313/10000000000 : ℝ)|=(5350034313/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c301061_s8_s8_23 (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ)) (x : Fin 3 → ℝ) :
    (4308506073/10000000000 : ℝ)*x 0 + (330130097/500000000 : ℝ)*x 1 + (-855628761/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4308506073/10000000000 : ℝ)^65 ≤ (8182070074691/25000000000000 : ℝ)^49 := by
    have hnat : (4308506073 : ℕ)^65*25000000000000^49 ≤ 8182070074691^49*10000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4308506073 10000000000 8182070074691 25000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (330130097/500000000 : ℝ)^65 ≤ (1153125502261/2000000000000 : ℝ)^49 := by
    have hnat : (330130097 : ℕ)^65*2000000000000^49 ≤ 1153125502261^49*500000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      330130097 500000000 1153125502261 2000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (855628761/5000000000 : ℝ)^65 ≤ (300482642743/3125000000000 : ℝ)^49 := by
    have hnat : (855628761 : ℕ)^65*3125000000000^49 ≤ 300482642743^49*5000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      855628761 5000000000 300482642743 3125000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (65/16 : ℝ)) 65 49 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4308506073/10000000000 : ℝ), (330130097/500000000 : ℝ), (-855628761/5000000000 : ℝ)] ![(8182070074691/25000000000000 : ℝ), (1153125502261/2000000000000 : ℝ), (300482642743/3125000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4308506073/10000000000 : ℝ)|^65 ≤ (8182070074691/25000000000000 : ℝ)^49
        have hw : |(4308506073/10000000000 : ℝ)|=(4308506073/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(330130097/500000000 : ℝ)|^65 ≤ (1153125502261/2000000000000 : ℝ)^49
        have hw : |(330130097/500000000 : ℝ)|=(330130097/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-855628761/5000000000 : ℝ)|^65 ≤ (300482642743/3125000000000 : ℝ)^49
        have hw : |(-855628761/5000000000 : ℝ)|=(855628761/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c301061_s8_s8_27 (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ)) (x : Fin 3 → ℝ) :
    (6718981707/10000000000 : ℝ)*x 0 + (718794219/2500000000 : ℝ)*x 1 + (3177609883/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (6718981707/10000000000 : ℝ)^65 ≤ (59008252215431/100000000000000 : ℝ)^49 := by
    have hnat : (6718981707 : ℕ)^65*100000000000000^49 ≤ 59008252215431^49*10000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6718981707 10000000000 59008252215431 100000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (718794219/2500000000 : ℝ)^65 ≤ (1913823911993/10000000000000 : ℝ)^49 := by
    have hnat : (718794219 : ℕ)^65*10000000000000^49 ≤ 1913823911993^49*2500000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      718794219 2500000000 1913823911993 10000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3177609883/10000000000 : ℝ)^65 ≤ (2731688581599/12500000000000 : ℝ)^49 := by
    have hnat : (3177609883 : ℕ)^65*12500000000000^49 ≤ 2731688581599^49*10000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3177609883 10000000000 2731688581599 12500000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (65/16 : ℝ)) 65 49 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(6718981707/10000000000 : ℝ), (718794219/2500000000 : ℝ), (3177609883/10000000000 : ℝ)] ![(59008252215431/100000000000000 : ℝ), (1913823911993/10000000000000 : ℝ), (2731688581599/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(6718981707/10000000000 : ℝ)|^65 ≤ (59008252215431/100000000000000 : ℝ)^49
        have hw : |(6718981707/10000000000 : ℝ)|=(6718981707/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(718794219/2500000000 : ℝ)|^65 ≤ (1913823911993/10000000000000 : ℝ)^49
        have hw : |(718794219/2500000000 : ℝ)|=(718794219/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(3177609883/10000000000 : ℝ)|^65 ≤ (2731688581599/12500000000000 : ℝ)^49
        have hw : |(3177609883/10000000000 : ℝ)|=(3177609883/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_c301061_s8 (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (36981/25000 : ℝ) (92391/50000 : ℝ) (4759/6250 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, false, true]])
    (hprev7 : (0 : ℝ) ≤ ((41157/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(41157/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(46961/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(46961/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(8593/20000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(8593/20000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((24641/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(24641/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(28899/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(28899/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(2681/10000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(2681/10000 : ℝ)*X 1 2) := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : RawLinearData _ _ X N P T := raw_linear_data (by linarith : (1 : ℝ) ≤ p) X hX.raw
  have bounds := raw_linear_data_bounds f (by norm_num)
  have main0 : (4759/6250 : ℝ)*P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.main 0
    change (4759/6250 : ℝ)*P 0 ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order0 : 0 ≤ ((1 : ℝ)*(X 1 2+X 2 2)) ∧ ((1 : ℝ)*(X 1 2+X 2 2)) ≤ ((1 : ℝ)*(X 1 1+X 2 1)) ∧ ((1 : ℝ)*(X 1 1+X 2 1)) ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.ordered 0
    change 0 ≤ ((1 : ℝ)*pair X 0 2) ∧ ((1 : ℝ)*pair X 0 2) ≤ ((1 : ℝ)*pair X 0 1) ∧ ((1 : ℝ)*pair X 0 1) ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main1 : (4759/6250 : ℝ)*P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.main 1
    change (4759/6250 : ℝ)*P 1 ≤ ((1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order1 : 0 ≤ ((1 : ℝ)*(X 0 2+X 2 2)) ∧ ((1 : ℝ)*(X 0 2+X 2 2)) ≤ ((1 : ℝ)*(X 0 0+X 2 0)) ∧ ((1 : ℝ)*(X 0 0+X 2 0)) ≤ ((1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.ordered 1
    change 0 ≤ ((1 : ℝ)*pair X 1 2) ∧ ((1 : ℝ)*pair X 1 2) ≤ ((1 : ℝ)*pair X 1 0) ∧ ((1 : ℝ)*pair X 1 0) ≤ ((1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main2 : (4759/6250 : ℝ)*P 2 ≤ ((1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.main 2
    change (4759/6250 : ℝ)*P 2 ≤ ((1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order2 : 0 ≤ ((-1 : ℝ)*(X 0 1+X 1 1)) ∧ ((-1 : ℝ)*(X 0 1+X 1 1)) ≤ ((1 : ℝ)*(X 0 0+X 1 0)) ∧ ((1 : ℝ)*(X 0 0+X 1 0)) ≤ ((1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.ordered 2
    change 0 ≤ ((-1 : ℝ)*pair X 2 1) ∧ ((-1 : ℝ)*pair X 2 1) ≤ ((1 : ℝ)*pair X 2 0) ∧ ((1 : ℝ)*pair X 2 0) ≤ ((1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have base39 : ((-1 : ℝ)*X 1 2+(-1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order0.1]
  have base40 : ((-1 : ℝ)*X 1 1+(1 : ℝ)*X 1 2+(-1 : ℝ)*X 2 1+(1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order0.2.1]
  have base49 : ((-1 : ℝ)*X 0 2+(-1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order1.1]
  have base50 : ((-1 : ℝ)*X 0 0+(1 : ℝ)*X 0 2+(-1 : ℝ)*X 2 0+(1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order1.2.1]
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
  rcases hprev7 with ⟨ratio_s7_0,ratio_s7_1,ratio_s7_2⟩
  have s8_pow0 : (41157/100000 : ℝ) ^ (129/32 : ℝ) ≤ (2790783902368989727/100000000000000000000 : ℝ) := by
    have hpowers : (41157/100000 : ℝ)^129 ≤ (2790783902368989727/100000000000000000000 : ℝ)^32 := by
      have hnat : (41157 : ℕ)^129*100000000000000000000^32 ≤ 2790783902368989727^32*100000^129 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        41157 100000 2790783902368989727 100000000000000000000 129 32 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (41157/100000 : ℝ)) (X := (2790783902368989727/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 129 32 (by norm_num) hpowers
    exact h
  have s8_corner0a : (102790783902368989727/100000000000000000000 : ℝ) ≤ (5034256991100309/5000000000000000 : ℝ) ^ (129/32 : ℝ) := by
    have hpowers : (102790783902368989727/100000000000000000000 : ℝ)^32 ≤ (5034256991100309/5000000000000000 : ℝ)^129 := by
      have hnat : (102790783902368989727 : ℕ)^32*5000000000000000^129 ≤ 5034256991100309^129*100000000000000000000^32 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        102790783902368989727 100000000000000000000 5034256991100309 5000000000000000 32 129 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5034256991100309/5000000000000000 : ℝ)) (X := (102790783902368989727/100000000000000000000 : ℝ)) (by norm_num) 129 32 (by norm_num) hpowers
    exact h
  have s8_corner0b : (52790783902368989727/50000000000000000000 : ℝ) ≤ (2027128637131873/2000000000000000 : ℝ) ^ (129/32 : ℝ) := by
    have hpowers : (52790783902368989727/50000000000000000000 : ℝ)^32 ≤ (2027128637131873/2000000000000000 : ℝ)^129 := by
      have hnat : (52790783902368989727 : ℕ)^32*2000000000000000^129 ≤ 2027128637131873^129*50000000000000000000^32 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        52790783902368989727 50000000000000000000 2027128637131873 2000000000000000 32 129 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2027128637131873/2000000000000000 : ℝ)) (X := (52790783902368989727/50000000000000000000 : ℝ)) (by norm_num) 129 32 (by norm_num) hpowers
    exact h
  have major_s8_0 : P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0))+(34256991100309/2057850000000000 : ℝ)*((1 : ℝ)*(X 1 1+X 2 1))+(67129203458747/4115700000000000 : ℝ)*((1 : ℝ)*(X 1 2+X 2 2)) := by
    have hh := chart_majorant (a := (129/32 : ℝ)) (rho := (41157/100000 : ℝ)) (alpha := (34256991100309/2057850000000000 : ℝ)) (beta := (67129203458747/4115700000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s8_pow0,s8_corner0a]) (by linarith only [s8_pow0,s8_corner0b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, false, true]] hX 0 (by
        change ((1 : ℝ)*pair X 0 1) ≤ (41157/100000 : ℝ)*((1 : ℝ)*pair X 0 0)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s7_0])
    change lpNorm p (pair X 0) ≤ ((1 : ℝ)*pair X 0 0)+(34256991100309/2057850000000000 : ℝ)*((1 : ℝ)*pair X 0 1)+(67129203458747/4115700000000000 : ℝ)*((1 : ℝ)*pair X 0 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s8_pow1 : (46961/100000 : ℝ) ^ (129/32 : ℝ) ≤ (1187493239181569623/25000000000000000000 : ℝ) := by
    have hpowers : (46961/100000 : ℝ)^129 ≤ (1187493239181569623/25000000000000000000 : ℝ)^32 := by
      have hnat : (46961 : ℕ)^129*25000000000000000000^32 ≤ 1187493239181569623^32*100000^129 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        46961 100000 1187493239181569623 25000000000000000000 129 32 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (46961/100000 : ℝ)) (X := (1187493239181569623/25000000000000000000 : ℝ)) (by norm_num) (by norm_num) 129 32 (by norm_num) hpowers
    exact h
  have s8_corner1a : (26187493239181569623/25000000000000000000 : ℝ) ≤ (10115781077124177/10000000000000000 : ℝ) ^ (129/32 : ℝ) := by
    have hpowers : (26187493239181569623/25000000000000000000 : ℝ)^32 ≤ (10115781077124177/10000000000000000 : ℝ)^129 := by
      have hnat : (26187493239181569623 : ℕ)^32*10000000000000000^129 ≤ 10115781077124177^129*25000000000000000000^32 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        26187493239181569623 25000000000000000000 10115781077124177 10000000000000000 32 129 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10115781077124177/10000000000000000 : ℝ)) (X := (26187493239181569623/25000000000000000000 : ℝ)) (by norm_num) 129 32 (by norm_num) hpowers
    exact h
  have s8_corner1b : (13687493239181569623/12500000000000000000 : ℝ) ≤ (5113839542100143/5000000000000000 : ℝ) ^ (129/32 : ℝ) := by
    have hpowers : (13687493239181569623/12500000000000000000 : ℝ)^32 ≤ (5113839542100143/5000000000000000 : ℝ)^129 := by
      have hnat : (13687493239181569623 : ℕ)^32*5000000000000000^129 ≤ 5113839542100143^129*12500000000000000000^32 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        13687493239181569623 12500000000000000000 5113839542100143 5000000000000000 32 129 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5113839542100143/5000000000000000 : ℝ)) (X := (13687493239181569623/12500000000000000000 : ℝ)) (by norm_num) 129 32 (by norm_num) hpowers
    exact h
  have major_s8_1 : P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1))+(115781077124177/4696100000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 2 0))+(111898007076109/4696100000000000 : ℝ)*((1 : ℝ)*(X 0 2+X 2 2)) := by
    have hh := chart_majorant (a := (129/32 : ℝ)) (rho := (46961/100000 : ℝ)) (alpha := (115781077124177/4696100000000000 : ℝ)) (beta := (111898007076109/4696100000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s8_pow1,s8_corner1a]) (by linarith only [s8_pow1,s8_corner1b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, false, true]] hX 1 (by
        change ((1 : ℝ)*pair X 1 0) ≤ (46961/100000 : ℝ)*((1 : ℝ)*pair X 1 1)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s7_1])
    change lpNorm p (pair X 1) ≤ ((1 : ℝ)*pair X 1 1)+(115781077124177/4696100000000000 : ℝ)*((1 : ℝ)*pair X 1 0)+(111898007076109/4696100000000000 : ℝ)*((1 : ℝ)*pair X 1 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s8_pow2 : (8593/20000 : ℝ) ^ (129/32 : ℝ) ≤ (829724876594111887/25000000000000000000 : ℝ) := by
    have hpowers : (8593/20000 : ℝ)^129 ≤ (829724876594111887/25000000000000000000 : ℝ)^32 := by
      have hnat : (8593 : ℕ)^129*25000000000000000000^32 ≤ 829724876594111887^32*20000^129 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        8593 20000 829724876594111887 25000000000000000000 129 32 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (8593/20000 : ℝ)) (X := (829724876594111887/25000000000000000000 : ℝ)) (by norm_num) (by norm_num) 129 32 (by norm_num) hpowers
    exact h
  have s8_corner2a : (25829724876594111887/25000000000000000000 : ℝ) ≤ (5040660724915031/5000000000000000 : ℝ) ^ (129/32 : ℝ) := by
    have hpowers : (25829724876594111887/25000000000000000000 : ℝ)^32 ≤ (5040660724915031/5000000000000000 : ℝ)^129 := by
      have hnat : (25829724876594111887 : ℕ)^32*5000000000000000^129 ≤ 5040660724915031^129*25000000000000000000^32 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        25829724876594111887 25000000000000000000 5040660724915031 5000000000000000 32 129 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5040660724915031/5000000000000000 : ℝ)) (X := (25829724876594111887/25000000000000000000 : ℝ)) (by norm_num) 129 32 (by norm_num) hpowers
    exact h
  have s8_corner2b : (13329724876594111887/12500000000000000000 : ℝ) ≤ (5080350853729387/5000000000000000 : ℝ) ^ (129/32 : ℝ) := by
    have hpowers : (13329724876594111887/12500000000000000000 : ℝ)^32 ≤ (5080350853729387/5000000000000000 : ℝ)^129 := by
      have hnat : (13329724876594111887 : ℕ)^32*5000000000000000^129 ≤ 5080350853729387^129*12500000000000000000^32 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        13329724876594111887 12500000000000000000 5080350853729387 5000000000000000 32 129 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5080350853729387/5000000000000000 : ℝ)) (X := (13329724876594111887/12500000000000000000 : ℝ)) (by norm_num) 129 32 (by norm_num) hpowers
    exact h
  have major_s8_2 : P 2 ≤ ((1 : ℝ)*(X 0 2+X 1 2))+(3127748070387/165250000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 1 0))+(9922532203589/537062500000000 : ℝ)*((-1 : ℝ)*(X 0 1+X 1 1)) := by
    have hh := chart_majorant (a := (129/32 : ℝ)) (rho := (8593/20000 : ℝ)) (alpha := (3127748070387/165250000000000 : ℝ)) (beta := (9922532203589/537062500000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s8_pow2,s8_corner2a]) (by linarith only [s8_pow2,s8_corner2b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, false, true]] hX 2 (by
        change ((1 : ℝ)*pair X 2 0) ≤ (8593/20000 : ℝ)*((1 : ℝ)*pair X 2 2)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s7_2])
    change lpNorm p (pair X 2) ≤ ((1 : ℝ)*pair X 2 2)+(3127748070387/165250000000000 : ℝ)*((1 : ℝ)*pair X 2 0)+(9922532203589/537062500000000 : ℝ)*((-1 : ℝ)*pair X 2 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have sp_s8_0 : ((-1303258797/5000000000 : ℝ)*X 0 0+(573116147/1250000000 : ℝ)*X 0 1+(571926577/1000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c301061_s8_s8_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s8_2 : ((2389071257/5000000000 : ℝ)*X 2 0+(1221380303/2000000000 : ℝ)*X 2 1+(-36497391/200000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c301061_s8_s8_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s8_6 : ((1441760541/2500000000 : ℝ)*X 0 0+(3311988921/10000000000 : ℝ)*X 0 1+(781060859/2000000000 : ℝ)*X 0 2+(1441760541/2500000000 : ℝ)*X 1 0+(3311988921/10000000000 : ℝ)*X 1 1+(781060859/2000000000 : ℝ)*X 1 2+(1441760541/2500000000 : ℝ)*X 2 0+(3311988921/10000000000 : ℝ)*X 2 1+(781060859/2000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c301061_s8_s8_6 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s8_7 : ((-652008271/2500000000 : ℝ)*X 0 0+(4134063293/10000000000 : ℝ)*X 0 1+(6126020867/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c301061_s8_s8_7 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s8_8 : ((281248567/625000000 : ℝ)*X 1 0+(-2242999687/10000000000 : ℝ)*X 1 1+(3034620853/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c301061_s8_s8_8 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s8_9 : ((2271615993/5000000000 : ℝ)*X 2 0+(6647963561/10000000000 : ℝ)*X 2 1+(-130378469/1000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c301061_s8_s8_9 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s8_13 : ((5752464381/10000000000 : ℝ)*X 0 0+(407554543/1000000000 : ℝ)*X 0 1+(629436143/2000000000 : ℝ)*X 0 2+(5752464381/10000000000 : ℝ)*X 1 0+(407554543/1000000000 : ℝ)*X 1 1+(629436143/2000000000 : ℝ)*X 1 2+(5752464381/10000000000 : ℝ)*X 2 0+(407554543/1000000000 : ℝ)*X 2 1+(629436143/2000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c301061_s8_s8_13 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s8_14 : ((-1947509351/10000000000 : ℝ)*X 0 0+(2332392761/5000000000 : ℝ)*X 0 1+(6127550153/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c301061_s8_s8_14 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s8_15 : ((1082862287/2500000000 : ℝ)*X 1 0+(-1224061189/5000000000 : ℝ)*X 1 1+(3035386151/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c301061_s8_s8_15 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s8_16 : ((5462532733/10000000000 : ℝ)*X 2 0+(5792810977/10000000000 : ℝ)*X 2 1+(-1302256133/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c301061_s8_s8_16 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s8_20 : ((6589325343/10000000000 : ℝ)*X 0 0+(3077879591/10000000000 : ℝ)*X 0 1+(3144185499/10000000000 : ℝ)*X 0 2+(6589325343/10000000000 : ℝ)*X 1 0+(3077879591/10000000000 : ℝ)*X 1 1+(3144185499/10000000000 : ℝ)*X 1 2+(6589325343/10000000000 : ℝ)*X 2 0+(3077879591/10000000000 : ℝ)*X 2 1+(3144185499/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c301061_s8_s8_20 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s8_21 : ((-1938729827/10000000000 : ℝ)*X 0 0+(5023201629/10000000000 : ℝ)*X 0 1+(5798748841/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c301061_s8_s8_21 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s8_22 : ((5428054239/10000000000 : ℝ)*X 1 0+(-2012129217/10000000000 : ℝ)*X 1 1+(5350034313/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c301061_s8_s8_22 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s8_23 : ((4308506073/10000000000 : ℝ)*X 2 0+(330130097/500000000 : ℝ)*X 2 1+(-855628761/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c301061_s8_s8_23 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s8_27 : ((6718981707/10000000000 : ℝ)*X 0 0+(718794219/2500000000 : ℝ)*X 0 1+(3177609883/10000000000 : ℝ)*X 0 2+(6718981707/10000000000 : ℝ)*X 1 0+(718794219/2500000000 : ℝ)*X 1 1+(3177609883/10000000000 : ℝ)*X 1 2+(6718981707/10000000000 : ℝ)*X 2 0+(718794219/2500000000 : ℝ)*X 2 1+(3177609883/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c301061_s8_s8_27 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have ratio_s8_0 : (0 : ℝ) ≤ ((24641/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(24641/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (2548178133981971900289/429650000000000000000000000 : ℝ) := by norm_num
    linear_combination (570569120777/500000000000 : ℝ)*(base59) + (10067/20000000000 : ℝ)*(base60) + (1438396169471/200000000000 : ℝ)*(major_s8_0) + (1438396169471/200000000000 : ℝ)*(major_s8_1) + (1438396169471/200000000000 : ℝ)*(major_s8_2) + (7471019/500000000000 : ℝ)*(sp_s8_0) + (5494251/500000000000 : ℝ)*(sp_s8_2) + (31391757/1000000000000 : ℝ)*(sp_s8_6) + (9522001583709/1000000000000 : ℝ)*(sp_s8_7) + (2380437187903/250000000000 : ℝ)*(sp_s8_8) + (4760968264781/500000000000 : ℝ)*(sp_s8_9) + (4861911800257/1000000000000 : ℝ)*(sp_s8_13) + (53554827/200000000000 : ℝ)*(sp_s8_15) + (69007683/1000000000000 : ℝ)*(sp_s8_23) + (2430971596007/500000000000 : ℝ)*(f.failure) + (2380504131437/250000000000 : ℝ)*(f.sum) + (734887522897121441/3104122100000000000000000000000 : ℝ)*base62 + (5137532944191/26853125000000000000000000 : ℝ)*base64 + (414887831298913/939220000000000000000000000 : ℝ)*base67 + (100781119063/516406250000000000000000 : ℝ)*base69 + (5323289760949975831/8841552525000000000000000000000 : ℝ)*base70 + (363661192950469/823140000000000000000000000 : ℝ)*base73 + (354780389408919/939220000000000000000000000 : ℝ)*base75 + (42726371776979/102892500000000000000000000 : ℝ)*base77 + (194460174622438519/9663869385000000000000000000000 : ℝ)*base78 + (1/1000000000000 : ℝ)*base80 + (1/1000000000000 : ℝ)*base82 + (1/1000000000000 : ℝ)*base84 + (2633/12500000000000000 : ℝ)*base86 + (2633/12500000000000000 : ℝ)*base88 + (2633/12500000000000000 : ℝ)*base90 + hcertificate_margin
  have ratio_s8_1 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(28899/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(28899/100000 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (2329791017627377337281957795763/138402716042175000000000000000000000 : ℝ) := by norm_num
    linear_combination (425963/250000000000 : ℝ)*(base39) + (1086461/1000000000000 : ℝ)*(base49) + (3098058693/3906250000 : ℝ)*(base59) + (6943246019621/1000000000000 : ℝ)*(major_s8_0) + (6943246019621/1000000000000 : ℝ)*(major_s8_1) + (6943246019621/1000000000000 : ℝ)*(major_s8_2) + (58859003/1000000000000 : ℝ)*(sp_s8_2) + (23634531/500000000000 : ℝ)*(sp_s8_6) + (60316307/500000000000 : ℝ)*(sp_s8_7) + (9192573023773/1000000000000 : ℝ)*(sp_s8_14) + (9192693656387/1000000000000 : ℝ)*(sp_s8_15) + (1149079349673/125000000000 : ℝ)*(sp_s8_16) + (1173320237003/250000000000 : ℝ)*(sp_s8_20) + (92910927/200000000000 : ℝ)*(sp_s8_27) + (1173448192927/250000000000 : ℝ)*(f.failure) + (9192693656387/1000000000000 : ℝ)*(f.sum) + (10689833939688987321/15520610500000000000000000000000 : ℝ)*base62 + (457216862591613/1074125000000000000000000000 : ℝ)*base64 + (3451430877735211/4696100000000000000000000000 : ℝ)*base66 + (74753879240899/82625000000000000000000000 : ℝ)*base68 + (21177600581495554247/88415525250000000000000000000000 : ℝ)*base70 + (2674863926570603/4115700000000000000000000000 : ℝ)*base72 + (4226412960878313/4696100000000000000000000000 : ℝ)*base74 + (538112397109103/1028925000000000000000000000 : ℝ)*base76 + (12860351959748759539/19327738770000000000000000000000 : ℝ)*base78 + (2137/6250000000000000 : ℝ)*base87 + (2137/6250000000000000 : ℝ)*base89 + (2137/6250000000000000 : ℝ)*base91 + (1/1000000000000 : ℝ)*base93 + hcertificate_margin
  have ratio_s8_2 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(2681/10000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(2681/10000 : ℝ)*X 1 2) := by
    have hcertificate_margin : (0 : ℝ) ≤ (288865514155940724029899/19738295312500000000000000000 : ℝ) := by norm_num
    linear_combination (168535040857/500000000000 : ℝ)*(base40) + (2645961/1000000000000 : ℝ)*(base50) + (396529210267/500000000000 : ℝ)*(base59) + (1623907863541/250000000000 : ℝ)*(major_s8_0) + (1623907863541/250000000000 : ℝ)*(major_s8_1) + (1623907863541/250000000000 : ℝ)*(major_s8_2) + (450461/250000000000 : ℝ)*(sp_s8_0) + (116368341/250000000000 : ℝ)*(sp_s8_2) + (5497919/62500000000 : ℝ)*(sp_s8_9) + (1548661747/1000000000000 : ℝ)*(sp_s8_20) + (8600061118461/1000000000000 : ℝ)*(sp_s8_21) + (537503932519/62500000000 : ℝ)*(sp_s8_22) + (2149877370059/250000000000 : ℝ)*(sp_s8_23) + (877929289603/200000000000 : ℝ)*(sp_s8_27) + (2195597554881/500000000000 : ℝ)*(f.failure) + (537503932519/62500000000 : ℝ)*(f.sum) + (971457795821064943/7760305250000000000000000000000 : ℝ)*base63 + (513886250302817/1074125000000000000000000000 : ℝ)*base64 + (1518037188428157/2348050000000000000000000000 : ℝ)*base66 + (6149648661791/82625000000000000000000000 : ℝ)*base68 + (659353415884814431/5200913250000000000000000000000 : ℝ)*base71 + (3274990398761/15131250000000000000000000 : ℝ)*base72 + (39354193642789/587012500000000000000000000 : ℝ)*base74 + (25996900141223/121050000000000000000000000 : ℝ)*base77 + (36295890592820311/113692581000000000000000000000 : ℝ)*base78 + (1/1000000000000 : ℝ)*base81 + (4261/12500000000000000 : ℝ)*base87 + (4261/12500000000000000 : ℝ)*base89 + (4261/12500000000000000 : ℝ)*base91 + hcertificate_margin
  exact ⟨ratio_s8_0,ratio_s8_1,ratio_s8_2⟩

end HlawkaSchatten.DiagonalCutoff4

theorem solution (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (36981/25000 : ℝ) (92391/50000 : ℝ) (4759/6250 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, false, true]])
    (hprev7 : (0 : ℝ) ≤ ((41157/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(41157/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(46961/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(46961/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(8593/20000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(8593/20000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((24641/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(24641/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(28899/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(28899/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(2681/10000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(2681/10000 : ℝ)*X 1 2) := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c301061_s8 p hpa hpb X hX hprev7

#print axioms solution
