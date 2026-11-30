-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c305062_s4
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T20:32:15.85945+00:00
-- url     : https://prove2.me/submissions/0db412a4-aea5-41b3-a6f5-64d72f0969b5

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
theorem collision_support_c305062_s4_s4_0 (p : ℝ) (hpa : (133/32 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-51303499/250000000 : ℝ)*x 0 + (4878672067/10000000000 : ℝ)*x 1 + (-577057959/1000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (51303499/250000000 : ℝ)^67 ≤ (1560769562259/12500000000000 : ℝ)^51 := by
    have hnat : (51303499 : ℕ)^67*12500000000000^51 ≤ 1560769562259^51*250000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      51303499 250000000 1560769562259 12500000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4878672067/10000000000 : ℝ)^67 ≤ (76075346819/195312500000 : ℝ)^51 := by
    have hnat : (4878672067 : ℕ)^67*195312500000^51 ≤ 76075346819^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4878672067 10000000000 76075346819 195312500000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (577057959/1000000000 : ℝ)^67 ≤ (24281632957203/50000000000000 : ℝ)^51 := by
    have hnat : (577057959 : ℕ)^67*50000000000000^51 ≤ 24281632957203^51*1000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      577057959 1000000000 24281632957203 50000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-51303499/250000000 : ℝ), (4878672067/10000000000 : ℝ), (-577057959/1000000000 : ℝ)] ![(1560769562259/12500000000000 : ℝ), (76075346819/195312500000 : ℝ), (24281632957203/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-51303499/250000000 : ℝ)|^67 ≤ (1560769562259/12500000000000 : ℝ)^51
        have hw : |(-51303499/250000000 : ℝ)|=(51303499/250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4878672067/10000000000 : ℝ)|^67 ≤ (76075346819/195312500000 : ℝ)^51
        have hw : |(4878672067/10000000000 : ℝ)|=(4878672067/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-577057959/1000000000 : ℝ)|^67 ≤ (24281632957203/50000000000000 : ℝ)^51
        have hw : |(-577057959/1000000000 : ℝ)|=(577057959/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c305062_s4_s4_1 (p : ℝ) (hpa : (133/32 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (609737661/1250000000 : ℝ)*x 0 + (-1028932271/5000000000 : ℝ)*x 1 + (-115343397/200000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (609737661/1250000000 : ℝ)^67 ≤ (19471246695319/50000000000000 : ℝ)^51 := by
    have hnat : (609737661 : ℕ)^67*50000000000000^51 ≤ 19471246695319^51*1250000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      609737661 1250000000 19471246695319 50000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1028932271/5000000000 : ℝ)^67 ≤ (12531934842207/100000000000000 : ℝ)^51 := by
    have hnat : (1028932271 : ℕ)^67*100000000000000^51 ≤ 12531934842207^51*5000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1028932271 5000000000 12531934842207 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (115343397/200000000 : ℝ)^67 ≤ (48525571753487/100000000000000 : ℝ)^51 := by
    have hnat : (115343397 : ℕ)^67*100000000000000^51 ≤ 48525571753487^51*200000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      115343397 200000000 48525571753487 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(609737661/1250000000 : ℝ), (-1028932271/5000000000 : ℝ), (-115343397/200000000 : ℝ)] ![(19471246695319/50000000000000 : ℝ), (12531934842207/100000000000000 : ℝ), (48525571753487/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(609737661/1250000000 : ℝ)|^67 ≤ (19471246695319/50000000000000 : ℝ)^51
        have hw : |(609737661/1250000000 : ℝ)|=(609737661/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1028932271/5000000000 : ℝ)|^67 ≤ (12531934842207/100000000000000 : ℝ)^51
        have hw : |(-1028932271/5000000000 : ℝ)|=(1028932271/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-115343397/200000000 : ℝ)|^67 ≤ (48525571753487/100000000000000 : ℝ)^51
        have hw : |(-115343397/200000000 : ℝ)|=(115343397/200000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c305062_s4_s4_2 (p : ℝ) (hpa : (133/32 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (5170361767/10000000000 : ℝ)*x 0 + (5169391327/10000000000 : ℝ)*x 1 + (617660103/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5170361767/10000000000 : ℝ)^67 ≤ (42038300012271/100000000000000 : ℝ)^51 := by
    have hnat : (5170361767 : ℕ)^67*100000000000000^51 ≤ 42038300012271^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5170361767 10000000000 42038300012271 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5169391327/10000000000 : ℝ)^67 ≤ (42027934643867/100000000000000 : ℝ)^51 := by
    have hnat : (5169391327 : ℕ)^67*100000000000000^51 ≤ 42027934643867^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5169391327 10000000000 42027934643867 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (617660103/2500000000 : ℝ)^67 ≤ (796688266051/5000000000000 : ℝ)^51 := by
    have hnat : (617660103 : ℕ)^67*5000000000000^51 ≤ 796688266051^51*2500000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      617660103 2500000000 796688266051 5000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5170361767/10000000000 : ℝ), (5169391327/10000000000 : ℝ), (617660103/2500000000 : ℝ)] ![(42038300012271/100000000000000 : ℝ), (42027934643867/100000000000000 : ℝ), (796688266051/5000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5170361767/10000000000 : ℝ)|^67 ≤ (42038300012271/100000000000000 : ℝ)^51
        have hw : |(5170361767/10000000000 : ℝ)|=(5170361767/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5169391327/10000000000 : ℝ)|^67 ≤ (42027934643867/100000000000000 : ℝ)^51
        have hw : |(5169391327/10000000000 : ℝ)|=(5169391327/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(617660103/2500000000 : ℝ)|^67 ≤ (796688266051/5000000000000 : ℝ)^51
        have hw : |(617660103/2500000000 : ℝ)|=(617660103/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c305062_s4_s4_6 (p : ℝ) (hpa : (133/32 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (172226819/312500000 : ℝ)*x 0 + (5499809787/10000000000 : ℝ)*x 1 + (-1557546937/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (172226819/312500000 : ℝ)^67 ≤ (4571666338557/10000000000000 : ℝ)^51 := by
    have hnat : (172226819 : ℕ)^67*10000000000000^51 ≤ 4571666338557^51*312500000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      172226819 312500000 4571666338557 10000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5499809787/10000000000 : ℝ)^67 ≤ (11397986113523/25000000000000 : ℝ)^51 := by
    have hnat : (5499809787 : ℕ)^67*25000000000000^51 ≤ 11397986113523^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5499809787 10000000000 11397986113523 25000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1557546937/10000000000 : ℝ)^67 ≤ (1738278427527/20000000000000 : ℝ)^51 := by
    have hnat : (1557546937 : ℕ)^67*20000000000000^51 ≤ 1738278427527^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1557546937 10000000000 1738278427527 20000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(172226819/312500000 : ℝ), (5499809787/10000000000 : ℝ), (-1557546937/10000000000 : ℝ)] ![(4571666338557/10000000000000 : ℝ), (11397986113523/25000000000000 : ℝ), (1738278427527/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(172226819/312500000 : ℝ)|^67 ≤ (4571666338557/10000000000000 : ℝ)^51
        have hw : |(172226819/312500000 : ℝ)|=(172226819/312500000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5499809787/10000000000 : ℝ)|^67 ≤ (11397986113523/25000000000000 : ℝ)^51
        have hw : |(5499809787/10000000000 : ℝ)|=(5499809787/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1557546937/10000000000 : ℝ)|^67 ≤ (1738278427527/20000000000000 : ℝ)^51
        have hw : |(-1557546937/10000000000 : ℝ)|=(1557546937/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c305062_s4_s4_7 (p : ℝ) (hpa : (133/32 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-410861069/2500000000 : ℝ)*x 0 + (4302803641/10000000000 : ℝ)*x 1 + (-102737811/156250000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (410861069/2500000000 : ℝ)^67 ≤ (1165808839027/12500000000000 : ℝ)^51 := by
    have hnat : (410861069 : ℕ)^67*12500000000000^51 ≤ 1165808839027^51*2500000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      410861069 2500000000 1165808839027 12500000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4302803641/10000000000 : ℝ)^67 ≤ (16512774501049/50000000000000 : ℝ)^51 := by
    have hnat : (4302803641 : ℕ)^67*50000000000000^51 ≤ 16512774501049^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4302803641 10000000000 16512774501049 50000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (102737811/156250000 : ℝ)^67 ≤ (3602998766513/6250000000000 : ℝ)^51 := by
    have hnat : (102737811 : ℕ)^67*6250000000000^51 ≤ 3602998766513^51*156250000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      102737811 156250000 3602998766513 6250000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-410861069/2500000000 : ℝ), (4302803641/10000000000 : ℝ), (-102737811/156250000 : ℝ)] ![(1165808839027/12500000000000 : ℝ), (16512774501049/50000000000000 : ℝ), (3602998766513/6250000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-410861069/2500000000 : ℝ)|^67 ≤ (1165808839027/12500000000000 : ℝ)^51
        have hw : |(-410861069/2500000000 : ℝ)|=(410861069/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4302803641/10000000000 : ℝ)|^67 ≤ (16512774501049/50000000000000 : ℝ)^51
        have hw : |(4302803641/10000000000 : ℝ)|=(4302803641/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-102737811/156250000 : ℝ)|^67 ≤ (3602998766513/6250000000000 : ℝ)^51
        have hw : |(-102737811/156250000 : ℝ)|=(102737811/156250000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c305062_s4_s4_8 (p : ℝ) (hpa : (133/32 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (4776414371/10000000000 : ℝ)*x 0 + (-653847759/5000000000 : ℝ)*x 1 + (-6362530277/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4776414371/10000000000 : ℝ)^67 ≤ (378815824589/1000000000000 : ℝ)^51 := by
    have hnat : (4776414371 : ℕ)^67*1000000000000^51 ≤ 378815824589^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4776414371 10000000000 378815824589 1000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (653847759/5000000000 : ℝ)^67 ≤ (276307222733/4000000000000 : ℝ)^51 := by
    have hnat : (653847759 : ℕ)^67*4000000000000^51 ≤ 276307222733^51*5000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      653847759 5000000000 276307222733 4000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (6362530277/10000000000 : ℝ)^67 ≤ (27605368480043/50000000000000 : ℝ)^51 := by
    have hnat : (6362530277 : ℕ)^67*50000000000000^51 ≤ 27605368480043^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6362530277 10000000000 27605368480043 50000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4776414371/10000000000 : ℝ), (-653847759/5000000000 : ℝ), (-6362530277/10000000000 : ℝ)] ![(378815824589/1000000000000 : ℝ), (276307222733/4000000000000 : ℝ), (27605368480043/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4776414371/10000000000 : ℝ)|^67 ≤ (378815824589/1000000000000 : ℝ)^51
        have hw : |(4776414371/10000000000 : ℝ)|=(4776414371/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-653847759/5000000000 : ℝ)|^67 ≤ (276307222733/4000000000000 : ℝ)^51
        have hw : |(-653847759/5000000000 : ℝ)|=(653847759/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-6362530277/10000000000 : ℝ)|^67 ≤ (27605368480043/50000000000000 : ℝ)^51
        have hw : |(-6362530277/10000000000 : ℝ)|=(6362530277/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c305062_s4_s4_9 (p : ℝ) (hpa : (133/32 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (969137557/2000000000 : ℝ)*x 0 + (6192538451/10000000000 : ℝ)*x 1 + (92383729/625000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (969137557/2000000000 : ℝ)^67 ≤ (38604986596533/100000000000000 : ℝ)^51 := by
    have hnat : (969137557 : ℕ)^67*100000000000000^51 ≤ 38604986596533^51*2000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      969137557 2000000000 38604986596533 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (6192538451/10000000000 : ℝ)^67 ≤ (26640515597293/50000000000000 : ℝ)^51 := by
    have hnat : (6192538451 : ℕ)^67*50000000000000^51 ≤ 26640515597293^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6192538451 10000000000 26640515597293 50000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (92383729/625000000 : ℝ)^67 ≤ (8113982187977/100000000000000 : ℝ)^51 := by
    have hnat : (92383729 : ℕ)^67*100000000000000^51 ≤ 8113982187977^51*625000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      92383729 625000000 8113982187977 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(969137557/2000000000 : ℝ), (6192538451/10000000000 : ℝ), (92383729/625000000 : ℝ)] ![(38604986596533/100000000000000 : ℝ), (26640515597293/50000000000000 : ℝ), (8113982187977/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(969137557/2000000000 : ℝ)|^67 ≤ (38604986596533/100000000000000 : ℝ)^51
        have hw : |(969137557/2000000000 : ℝ)|=(969137557/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(6192538451/10000000000 : ℝ)|^67 ≤ (26640515597293/50000000000000 : ℝ)^51
        have hw : |(6192538451/10000000000 : ℝ)|=(6192538451/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(92383729/625000000 : ℝ)|^67 ≤ (8113982187977/100000000000000 : ℝ)^51
        have hw : |(92383729/625000000 : ℝ)|=(92383729/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c305062_s4_s4_13 (p : ℝ) (hpa : (133/32 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (5105392647/10000000000 : ℝ)*x 0 + (6288338971/10000000000 : ℝ)*x 1 + (-909625863/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5105392647/10000000000 : ℝ)^67 ≤ (2067285480499/5000000000000 : ℝ)^51 := by
    have hnat : (5105392647 : ℕ)^67*5000000000000^51 ≤ 2067285480499^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5105392647 10000000000 2067285480499 5000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (6288338971/10000000000 : ℝ)^67 ≤ (2718325998713/5000000000000 : ℝ)^51 := by
    have hnat : (6288338971 : ℕ)^67*5000000000000^51 ≤ 2718325998713^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6288338971 10000000000 2718325998713 5000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (909625863/10000000000 : ℝ)^67 ≤ (4287770396631/100000000000000 : ℝ)^51 := by
    have hnat : (909625863 : ℕ)^67*100000000000000^51 ≤ 4287770396631^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      909625863 10000000000 4287770396631 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5105392647/10000000000 : ℝ), (6288338971/10000000000 : ℝ), (-909625863/10000000000 : ℝ)] ![(2067285480499/5000000000000 : ℝ), (2718325998713/5000000000000 : ℝ), (4287770396631/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5105392647/10000000000 : ℝ)|^67 ≤ (2067285480499/5000000000000 : ℝ)^51
        have hw : |(5105392647/10000000000 : ℝ)|=(5105392647/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(6288338971/10000000000 : ℝ)|^67 ≤ (2718325998713/5000000000000 : ℝ)^51
        have hw : |(6288338971/10000000000 : ℝ)|=(6288338971/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-909625863/10000000000 : ℝ)|^67 ≤ (4287770396631/100000000000000 : ℝ)^51
        have hw : |(-909625863/10000000000 : ℝ)|=(909625863/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c305062_s4_s4_14 (p : ℝ) (hpa : (133/32 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-300772567/2500000000 : ℝ)*x 0 + (2336027847/5000000000 : ℝ)*x 1 + (-6519839131/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (300772567/2500000000 : ℝ)^67 ≤ (1238210024317/20000000000000 : ℝ)^51 := by
    have hnat : (300772567 : ℕ)^67*20000000000000^51 ≤ 1238210024317^51*2500000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      300772567 2500000000 1238210024317 20000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2336027847/5000000000 : ℝ)^67 ≤ (36798002961679/100000000000000 : ℝ)^51 := by
    have hnat : (2336027847 : ℕ)^67*100000000000000^51 ≤ 36798002961679^51*5000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2336027847 5000000000 36798002961679 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (6519839131/10000000000 : ℝ)^67 ≤ (7126368363437/12500000000000 : ℝ)^51 := by
    have hnat : (6519839131 : ℕ)^67*12500000000000^51 ≤ 7126368363437^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6519839131 10000000000 7126368363437 12500000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-300772567/2500000000 : ℝ), (2336027847/5000000000 : ℝ), (-6519839131/10000000000 : ℝ)] ![(1238210024317/20000000000000 : ℝ), (36798002961679/100000000000000 : ℝ), (7126368363437/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-300772567/2500000000 : ℝ)|^67 ≤ (1238210024317/20000000000000 : ℝ)^51
        have hw : |(-300772567/2500000000 : ℝ)|=(300772567/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2336027847/5000000000 : ℝ)|^67 ≤ (36798002961679/100000000000000 : ℝ)^51
        have hw : |(2336027847/5000000000 : ℝ)|=(2336027847/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-6519839131/10000000000 : ℝ)|^67 ≤ (7126368363437/12500000000000 : ℝ)^51
        have hw : |(-6519839131/10000000000 : ℝ)|=(6519839131/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c305062_s4_s4_15 (p : ℝ) (hpa : (133/32 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (4422116299/10000000000 : ℝ)*x 0 + (-43979731/250000000 : ℝ)*x 1 + (-799224251/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4422116299/10000000000 : ℝ)^67 ≤ (34233815704037/100000000000000 : ℝ)^51 := by
    have hnat : (4422116299 : ℕ)^67*100000000000000^51 ≤ 34233815704037^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4422116299 10000000000 34233815704037 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (43979731/250000000 : ℝ)^67 ≤ (159355808831/1562500000000 : ℝ)^51 := by
    have hnat : (43979731 : ℕ)^67*1562500000000^51 ≤ 159355808831^51*250000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      43979731 250000000 159355808831 1562500000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (799224251/1250000000 : ℝ)^67 ≤ (27783706261647/50000000000000 : ℝ)^51 := by
    have hnat : (799224251 : ℕ)^67*50000000000000^51 ≤ 27783706261647^51*1250000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      799224251 1250000000 27783706261647 50000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4422116299/10000000000 : ℝ), (-43979731/250000000 : ℝ), (-799224251/1250000000 : ℝ)] ![(34233815704037/100000000000000 : ℝ), (159355808831/1562500000000 : ℝ), (27783706261647/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4422116299/10000000000 : ℝ)|^67 ≤ (34233815704037/100000000000000 : ℝ)^51
        have hw : |(4422116299/10000000000 : ℝ)|=(4422116299/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-43979731/250000000 : ℝ)|^67 ≤ (159355808831/1562500000000 : ℝ)^51
        have hw : |(-43979731/250000000 : ℝ)|=(43979731/250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-799224251/1250000000 : ℝ)|^67 ≤ (27783706261647/50000000000000 : ℝ)^51
        have hw : |(-799224251/1250000000 : ℝ)|=(799224251/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c305062_s4_s4_16 (p : ℝ) (hpa : (133/32 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (6067234811/10000000000 : ℝ)*x 0 + (1241174837/2500000000 : ℝ)*x 1 + (60019037/400000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (6067234811/10000000000 : ℝ)^67 ≤ (5186919243951/10000000000000 : ℝ)^51 := by
    have hnat : (6067234811 : ℕ)^67*10000000000000^51 ≤ 5186919243951^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6067234811 10000000000 5186919243951 10000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1241174837/2500000000 : ℝ)^67 ≤ (498192097663/1250000000000 : ℝ)^51 := by
    have hnat : (1241174837 : ℕ)^67*1250000000000^51 ≤ 498192097663^51*2500000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1241174837 2500000000 498192097663 1250000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (60019037/400000000 : ℝ)^67 ≤ (8275439742793/100000000000000 : ℝ)^51 := by
    have hnat : (60019037 : ℕ)^67*100000000000000^51 ≤ 8275439742793^51*400000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      60019037 400000000 8275439742793 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(6067234811/10000000000 : ℝ), (1241174837/2500000000 : ℝ), (60019037/400000000 : ℝ)] ![(5186919243951/10000000000000 : ℝ), (498192097663/1250000000000 : ℝ), (8275439742793/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(6067234811/10000000000 : ℝ)|^67 ≤ (5186919243951/10000000000000 : ℝ)^51
        have hw : |(6067234811/10000000000 : ℝ)|=(6067234811/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1241174837/2500000000 : ℝ)|^67 ≤ (498192097663/1250000000000 : ℝ)^51
        have hw : |(1241174837/2500000000 : ℝ)|=(1241174837/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(60019037/400000000 : ℝ)|^67 ≤ (8275439742793/100000000000000 : ℝ)^51
        have hw : |(60019037/400000000 : ℝ)|=(60019037/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c305062_s4_s4_20 (p : ℝ) (hpa : (133/32 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (3258004129/5000000000 : ℝ)*x 0 + (4856918947/10000000000 : ℝ)*x 1 + (-456645249/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (3258004129/5000000000 : ℝ)^67 ≤ (28483471881121/50000000000000 : ℝ)^51 := by
    have hnat : (3258004129 : ℕ)^67*50000000000000^51 ≤ 28483471881121^51*5000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3258004129 5000000000 28483471881121 50000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4856918947/10000000000 : ℝ)^67 ≤ (38722577866389/100000000000000 : ℝ)^51 := by
    have hnat : (4856918947 : ℕ)^67*100000000000000^51 ≤ 38722577866389^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4856918947 10000000000 38722577866389 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (456645249/5000000000 : ℝ)^67 ≤ (4310478360253/100000000000000 : ℝ)^51 := by
    have hnat : (456645249 : ℕ)^67*100000000000000^51 ≤ 4310478360253^51*5000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      456645249 5000000000 4310478360253 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(3258004129/5000000000 : ℝ), (4856918947/10000000000 : ℝ), (-456645249/5000000000 : ℝ)] ![(28483471881121/50000000000000 : ℝ), (38722577866389/100000000000000 : ℝ), (4310478360253/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(3258004129/5000000000 : ℝ)|^67 ≤ (28483471881121/50000000000000 : ℝ)^51
        have hw : |(3258004129/5000000000 : ℝ)|=(3258004129/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4856918947/10000000000 : ℝ)|^67 ≤ (38722577866389/100000000000000 : ℝ)^51
        have hw : |(4856918947/10000000000 : ℝ)|=(4856918947/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-456645249/5000000000 : ℝ)|^67 ≤ (4310478360253/100000000000000 : ℝ)^51
        have hw : |(-456645249/5000000000 : ℝ)|=(456645249/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c305062_s4_s4_21 (p : ℝ) (hpa : (133/32 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-926545361/10000000000 : ℝ)*x 0 + (5358207541/10000000000 : ℝ)*x 1 + (-1207777419/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (926545361/10000000000 : ℝ)^67 ≤ (2196425286669/50000000000000 : ℝ)^51 := by
    have hnat : (926545361 : ℕ)^67*50000000000000^51 ≤ 2196425286669^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      926545361 10000000000 2196425286669 50000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5358207541/10000000000 : ℝ)^67 ≤ (44056100163273/100000000000000 : ℝ)^51 := by
    have hnat : (5358207541 : ℕ)^67*100000000000000^51 ≤ 44056100163273^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5358207541 10000000000 44056100163273 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1207777419/2000000000 : ℝ)^67 ≤ (10310209850237/20000000000000 : ℝ)^51 := by
    have hnat : (1207777419 : ℕ)^67*20000000000000^51 ≤ 10310209850237^51*2000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1207777419 2000000000 10310209850237 20000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-926545361/10000000000 : ℝ), (5358207541/10000000000 : ℝ), (-1207777419/2000000000 : ℝ)] ![(2196425286669/50000000000000 : ℝ), (44056100163273/100000000000000 : ℝ), (10310209850237/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-926545361/10000000000 : ℝ)|^67 ≤ (2196425286669/50000000000000 : ℝ)^51
        have hw : |(-926545361/10000000000 : ℝ)|=(926545361/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5358207541/10000000000 : ℝ)|^67 ≤ (44056100163273/100000000000000 : ℝ)^51
        have hw : |(5358207541/10000000000 : ℝ)|=(5358207541/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1207777419/2000000000 : ℝ)|^67 ≤ (10310209850237/20000000000000 : ℝ)^51
        have hw : |(-1207777419/2000000000 : ℝ)|=(1207777419/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c305062_s4_s4_22 (p : ℝ) (hpa : (133/32 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (6049381551/10000000000 : ℝ)*x 0 + (-1624259669/10000000000 : ℝ)*x 1 + (-4897437727/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (6049381551/10000000000 : ℝ)^67 ≤ (6458596604607/12500000000000 : ℝ)^51 := by
    have hnat : (6049381551 : ℕ)^67*12500000000000^51 ≤ 6458596604607^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6049381551 10000000000 6458596604607 12500000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1624259669/10000000000 : ℝ)^67 ≤ (4591852853223/50000000000000 : ℝ)^51 := by
    have hnat : (1624259669 : ℕ)^67*50000000000000^51 ≤ 4591852853223^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1624259669 10000000000 4591852853223 50000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4897437727/10000000000 : ℝ)^67 ≤ (39147521444777/100000000000000 : ℝ)^51 := by
    have hnat : (4897437727 : ℕ)^67*100000000000000^51 ≤ 39147521444777^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4897437727 10000000000 39147521444777 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(6049381551/10000000000 : ℝ), (-1624259669/10000000000 : ℝ), (-4897437727/10000000000 : ℝ)] ![(6458596604607/12500000000000 : ℝ), (4591852853223/50000000000000 : ℝ), (39147521444777/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(6049381551/10000000000 : ℝ)|^67 ≤ (6458596604607/12500000000000 : ℝ)^51
        have hw : |(6049381551/10000000000 : ℝ)|=(6049381551/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1624259669/10000000000 : ℝ)|^67 ≤ (4591852853223/50000000000000 : ℝ)^51
        have hw : |(-1624259669/10000000000 : ℝ)|=(1624259669/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-4897437727/10000000000 : ℝ)|^67 ≤ (39147521444777/100000000000000 : ℝ)^51
        have hw : |(-4897437727/10000000000 : ℝ)|=(4897437727/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c305062_s4_s4_23 (p : ℝ) (hpa : (133/32 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (4653125277/10000000000 : ℝ)*x 0 + (2825425271/5000000000 : ℝ)*x 1 + (249657557/1000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4653125277/10000000000 : ℝ)^67 ≤ (18301125827007/50000000000000 : ℝ)^51 := by
    have hnat : (4653125277 : ℕ)^67*50000000000000^51 ≤ 18301125827007^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4653125277 10000000000 18301125827007 50000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2825425271/5000000000 : ℝ)^67 ≤ (11810971363073/25000000000000 : ℝ)^51 := by
    have hnat : (2825425271 : ℕ)^67*25000000000000^51 ≤ 11810971363073^51*5000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2825425271 5000000000 11810971363073 25000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (249657557/1000000000 : ℝ)^67 ≤ (807693144171/5000000000000 : ℝ)^51 := by
    have hnat : (249657557 : ℕ)^67*5000000000000^51 ≤ 807693144171^51*1000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      249657557 1000000000 807693144171 5000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4653125277/10000000000 : ℝ), (2825425271/5000000000 : ℝ), (249657557/1000000000 : ℝ)] ![(18301125827007/50000000000000 : ℝ), (11810971363073/25000000000000 : ℝ), (807693144171/5000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4653125277/10000000000 : ℝ)|^67 ≤ (18301125827007/50000000000000 : ℝ)^51
        have hw : |(4653125277/10000000000 : ℝ)|=(4653125277/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2825425271/5000000000 : ℝ)|^67 ≤ (11810971363073/25000000000000 : ℝ)^51
        have hw : |(2825425271/5000000000 : ℝ)|=(2825425271/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(249657557/1000000000 : ℝ)|^67 ≤ (807693144171/5000000000000 : ℝ)^51
        have hw : |(249657557/1000000000 : ℝ)|=(249657557/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c305062_s4_s4_27 (p : ℝ) (hpa : (133/32 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (3323249033/5000000000 : ℝ)*x 0 + (2289579057/5000000000 : ℝ)*x 1 + (-1128211101/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (3323249033/5000000000 : ℝ)^67 ≤ (14617589330211/25000000000000 : ℝ)^51 := by
    have hnat : (3323249033 : ℕ)^67*25000000000000^51 ≤ 14617589330211^51*5000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3323249033 5000000000 14617589330211 25000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2289579057/5000000000 : ℝ)^67 ≤ (8959947330141/25000000000000 : ℝ)^51 := by
    have hnat : (2289579057 : ℕ)^67*25000000000000^51 ≤ 8959947330141^51*5000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2289579057 5000000000 8959947330141 25000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1128211101/10000000000 : ℝ)^67 ≤ (355615833941/6250000000000 : ℝ)^51 := by
    have hnat : (1128211101 : ℕ)^67*6250000000000^51 ≤ 355615833941^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1128211101 10000000000 355615833941 6250000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(3323249033/5000000000 : ℝ), (2289579057/5000000000 : ℝ), (-1128211101/10000000000 : ℝ)] ![(14617589330211/25000000000000 : ℝ), (8959947330141/25000000000000 : ℝ), (355615833941/6250000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(3323249033/5000000000 : ℝ)|^67 ≤ (14617589330211/25000000000000 : ℝ)^51
        have hw : |(3323249033/5000000000 : ℝ)|=(3323249033/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2289579057/5000000000 : ℝ)|^67 ≤ (8959947330141/25000000000000 : ℝ)^51
        have hw : |(2289579057/5000000000 : ℝ)|=(2289579057/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1128211101/10000000000 : ℝ)|^67 ≤ (355615833941/6250000000000 : ℝ)^51
        have hw : |(-1128211101/10000000000 : ℝ)|=(1128211101/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_c305062_s4 (p : ℝ) (hpa : (133/32 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (4779/3125 : ℝ) (93447/50000 : ℝ) (76771/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, true, false]])
    (hprev3 : (0 : ℝ) ≤ ((13143/20000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(13143/20000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(16511/25000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(16511/25000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-46649/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-46649/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((40531/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(40531/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(4081/10000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(4081/10000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-6483/25000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-6483/25000 : ℝ)*X 1 2) := by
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
  have main2 : (76771/100000 : ℝ)*P 2 ≤ ((-1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.main 2
    change (76771/100000 : ℝ)*P 2 ≤ ((-1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order2 : 0 ≤ ((1 : ℝ)*(X 0 1+X 1 1)) ∧ ((1 : ℝ)*(X 0 1+X 1 1)) ≤ ((1 : ℝ)*(X 0 0+X 1 0)) ∧ ((1 : ℝ)*(X 0 0+X 1 0)) ≤ ((-1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.ordered 2
    change 0 ≤ ((1 : ℝ)*pair X 2 1) ∧ ((1 : ℝ)*pair X 2 1) ≤ ((1 : ℝ)*pair X 2 0) ∧ ((1 : ℝ)*pair X 2 0) ≤ ((-1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have base11 : ((1 : ℝ)*X 0 1+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    linarith only [(f.coord 0 1).2]
  have base39 : ((-1 : ℝ)*X 1 2+(-1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order0.1]
  have base40 : ((-1 : ℝ)*X 1 1+(1 : ℝ)*X 1 2+(-1 : ℝ)*X 2 1+(1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order0.2.1]
  have base49 : ((-1 : ℝ)*X 0 2+(-1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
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
  have s4_pow0 : (13143/20000 : ℝ) ^ (133/32 : ℝ) ≤ (545780670655890363/3125000000000000000 : ℝ) := by
    have hpowers : (13143/20000 : ℝ)^133 ≤ (545780670655890363/3125000000000000000 : ℝ)^32 := by
      have hnat : (13143 : ℕ)^133*3125000000000000000^32 ≤ 545780670655890363^32*20000^133 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        13143 20000 545780670655890363 3125000000000000000 133 32 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (13143/20000 : ℝ)) (X := (545780670655890363/3125000000000000000 : ℝ)) (by norm_num) (by norm_num) 133 32 (by norm_num) hpowers
    exact h
  have s4_corner0a : (3670780670655890363/3125000000000000000 : ℝ) ≤ (5197447055010043/5000000000000000 : ℝ) ^ (133/32 : ℝ) := by
    have hpowers : (3670780670655890363/3125000000000000000 : ℝ)^32 ≤ (5197447055010043/5000000000000000 : ℝ)^133 := by
      have hnat : (3670780670655890363 : ℕ)^32*5000000000000000^133 ≤ 5197447055010043^133*3125000000000000000^32 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        3670780670655890363 3125000000000000000 5197447055010043 5000000000000000 32 133 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5197447055010043/5000000000000000 : ℝ)) (X := (3670780670655890363/3125000000000000000 : ℝ)) (by norm_num) 133 32 (by norm_num) hpowers
    exact h
  have s4_corner0b : (2108280670655890363/1562500000000000000 : ℝ) ≤ (10747421382622911/10000000000000000 : ℝ) ^ (133/32 : ℝ) := by
    have hpowers : (2108280670655890363/1562500000000000000 : ℝ)^32 ≤ (10747421382622911/10000000000000000 : ℝ)^133 := by
      have hnat : (2108280670655890363 : ℕ)^32*10000000000000000^133 ≤ 10747421382622911^133*1562500000000000000^32 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2108280670655890363 1562500000000000000 10747421382622911 10000000000000000 32 133 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10747421382622911/10000000000000000 : ℝ)) (X := (2108280670655890363/1562500000000000000 : ℝ)) (by norm_num) 133 32 (by norm_num) hpowers
    exact h
  have major_s4_0 : P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0))+(197447055010043/3285750000000000 : ℝ)*((1 : ℝ)*(X 1 1+X 2 1))+(14101090904113/262860000000000 : ℝ)*((1 : ℝ)*(X 1 2+X 2 2)) := by
    have hh := chart_majorant (a := (133/32 : ℝ)) (rho := (13143/20000 : ℝ)) (alpha := (197447055010043/3285750000000000 : ℝ)) (beta := (14101090904113/262860000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s4_pow0,s4_corner0a]) (by linarith only [s4_pow0,s4_corner0b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, true, false]] hX 0 (by
        change ((1 : ℝ)*pair X 0 1) ≤ (13143/20000 : ℝ)*((1 : ℝ)*pair X 0 0)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s3_0])
    change lpNorm p (pair X 0) ≤ ((1 : ℝ)*pair X 0 0)+(197447055010043/3285750000000000 : ℝ)*((1 : ℝ)*pair X 0 1)+(14101090904113/262860000000000 : ℝ)*((1 : ℝ)*pair X 0 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s4_pow1 : (16511/25000 : ℝ) ^ (133/32 : ℝ) ≤ (8915638339347492449/50000000000000000000 : ℝ) := by
    have hpowers : (16511/25000 : ℝ)^133 ≤ (8915638339347492449/50000000000000000000 : ℝ)^32 := by
      have hnat : (16511 : ℕ)^133*50000000000000000000^32 ≤ 8915638339347492449^32*25000^133 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        16511 25000 8915638339347492449 50000000000000000000 133 32 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (16511/25000 : ℝ)) (X := (8915638339347492449/50000000000000000000 : ℝ)) (by norm_num) (by norm_num) 133 32 (by norm_num) hpowers
    exact h
  have s4_corner1a : (58915638339347492449/50000000000000000000 : ℝ) ≤ (5201341967125897/5000000000000000 : ℝ) ^ (133/32 : ℝ) := by
    have hpowers : (58915638339347492449/50000000000000000000 : ℝ)^32 ≤ (5201341967125897/5000000000000000 : ℝ)^133 := by
      have hnat : (58915638339347492449 : ℕ)^32*5000000000000000^133 ≤ 5201341967125897^133*50000000000000000000^32 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        58915638339347492449 50000000000000000000 5201341967125897 5000000000000000 32 133 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5201341967125897/5000000000000000 : ℝ)) (X := (58915638339347492449/50000000000000000000 : ℝ)) (by norm_num) 133 32 (by norm_num) hpowers
    exact h
  have s4_corner1b : (33915638339347492449/25000000000000000000 : ℝ) ≤ (10761432154512657/10000000000000000 : ℝ) ^ (133/32 : ℝ) := by
    have hpowers : (33915638339347492449/25000000000000000000 : ℝ)^32 ≤ (10761432154512657/10000000000000000 : ℝ)^133 := by
      have hnat : (33915638339347492449 : ℕ)^32*10000000000000000^133 ≤ 10761432154512657^133*25000000000000000000^32 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        33915638339347492449 25000000000000000000 10761432154512657 10000000000000000 32 133 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10761432154512657/10000000000000000 : ℝ)) (X := (33915638339347492449/25000000000000000000 : ℝ)) (by norm_num) 133 32 (by norm_num) hpowers
    exact h
  have major_s4_1 : P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1))+(201341967125897/3302200000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 2 0))+(358748220260863/6604400000000000 : ℝ)*((1 : ℝ)*(X 0 2+X 2 2)) := by
    have hh := chart_majorant (a := (133/32 : ℝ)) (rho := (16511/25000 : ℝ)) (alpha := (201341967125897/3302200000000000 : ℝ)) (beta := (358748220260863/6604400000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s4_pow1,s4_corner1a]) (by linarith only [s4_pow1,s4_corner1b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, true, false]] hX 1 (by
        change ((1 : ℝ)*pair X 1 0) ≤ (16511/25000 : ℝ)*((1 : ℝ)*pair X 1 1)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s3_1])
    change lpNorm p (pair X 1) ≤ ((1 : ℝ)*pair X 1 1)+(201341967125897/3302200000000000 : ℝ)*((1 : ℝ)*pair X 1 0)+(358748220260863/6604400000000000 : ℝ)*((1 : ℝ)*pair X 1 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s4_pow2 : (46649/100000 : ℝ) ^ (133/32 : ℝ) ≤ (10509110957281703/250000000000000000 : ℝ) := by
    have hpowers : (46649/100000 : ℝ)^133 ≤ (10509110957281703/250000000000000000 : ℝ)^32 := by
      have hnat : (46649 : ℕ)^133*250000000000000000^32 ≤ 10509110957281703^32*100000^133 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        46649 100000 10509110957281703 250000000000000000 133 32 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (46649/100000 : ℝ)) (X := (10509110957281703/250000000000000000 : ℝ)) (by norm_num) (by norm_num) 133 32 (by norm_num) hpowers
    exact h
  have s4_corner2a : (260509110957281703/250000000000000000 : ℝ) ≤ (5049782336775211/5000000000000000 : ℝ) ^ (133/32 : ℝ) := by
    have hpowers : (260509110957281703/250000000000000000 : ℝ)^32 ≤ (5049782336775211/5000000000000000 : ℝ)^133 := by
      have hnat : (260509110957281703 : ℕ)^32*5000000000000000^133 ≤ 5049782336775211^133*250000000000000000^32 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        260509110957281703 250000000000000000 5049782336775211 5000000000000000 32 133 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5049782336775211/5000000000000000 : ℝ)) (X := (260509110957281703/250000000000000000 : ℝ)) (by norm_num) 133 32 (by norm_num) hpowers
    exact h
  have s4_corner2b : (135509110957281703/125000000000000000 : ℝ) ≤ (10196124357558377/10000000000000000 : ℝ) ^ (133/32 : ℝ) := by
    have hpowers : (135509110957281703/125000000000000000 : ℝ)^32 ≤ (10196124357558377/10000000000000000 : ℝ)^133 := by
      have hnat : (135509110957281703 : ℕ)^32*10000000000000000^133 ≤ 10196124357558377^133*125000000000000000^32 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        135509110957281703 125000000000000000 10196124357558377 10000000000000000 32 133 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10196124357558377/10000000000000000 : ℝ)) (X := (135509110957281703/125000000000000000 : ℝ)) (by norm_num) 133 32 (by norm_num) hpowers
    exact h
  have major_s4_2 : P 2 ≤ ((-1 : ℝ)*(X 0 2+X 1 2))+(49782336775211/2332450000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 1 0))+(19311936801591/932980000000000 : ℝ)*((1 : ℝ)*(X 0 1+X 1 1)) := by
    have hh := chart_majorant (a := (133/32 : ℝ)) (rho := (46649/100000 : ℝ)) (alpha := (49782336775211/2332450000000000 : ℝ)) (beta := (19311936801591/932980000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s4_pow2,s4_corner2a]) (by linarith only [s4_pow2,s4_corner2b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, true, false]] hX 2 (by
        change ((1 : ℝ)*pair X 2 0) ≤ (46649/100000 : ℝ)*((-1 : ℝ)*pair X 2 2)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s3_2])
    change lpNorm p (pair X 2) ≤ ((-1 : ℝ)*pair X 2 2)+(49782336775211/2332450000000000 : ℝ)*((1 : ℝ)*pair X 2 0)+(19311936801591/932980000000000 : ℝ)*((1 : ℝ)*pair X 2 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have sp_s4_0 : ((-51303499/250000000 : ℝ)*X 0 0+(4878672067/10000000000 : ℝ)*X 0 1+(-577057959/1000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c305062_s4_s4_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_1 : ((609737661/1250000000 : ℝ)*X 1 0+(-1028932271/5000000000 : ℝ)*X 1 1+(-115343397/200000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c305062_s4_s4_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_2 : ((5170361767/10000000000 : ℝ)*X 2 0+(5169391327/10000000000 : ℝ)*X 2 1+(617660103/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c305062_s4_s4_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_6 : ((172226819/312500000 : ℝ)*X 0 0+(5499809787/10000000000 : ℝ)*X 0 1+(-1557546937/10000000000 : ℝ)*X 0 2+(172226819/312500000 : ℝ)*X 1 0+(5499809787/10000000000 : ℝ)*X 1 1+(-1557546937/10000000000 : ℝ)*X 1 2+(172226819/312500000 : ℝ)*X 2 0+(5499809787/10000000000 : ℝ)*X 2 1+(-1557546937/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c305062_s4_s4_6 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_7 : ((-410861069/2500000000 : ℝ)*X 0 0+(4302803641/10000000000 : ℝ)*X 0 1+(-102737811/156250000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c305062_s4_s4_7 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_8 : ((4776414371/10000000000 : ℝ)*X 1 0+(-653847759/5000000000 : ℝ)*X 1 1+(-6362530277/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c305062_s4_s4_8 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_9 : ((969137557/2000000000 : ℝ)*X 2 0+(6192538451/10000000000 : ℝ)*X 2 1+(92383729/625000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c305062_s4_s4_9 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_13 : ((5105392647/10000000000 : ℝ)*X 0 0+(6288338971/10000000000 : ℝ)*X 0 1+(-909625863/10000000000 : ℝ)*X 0 2+(5105392647/10000000000 : ℝ)*X 1 0+(6288338971/10000000000 : ℝ)*X 1 1+(-909625863/10000000000 : ℝ)*X 1 2+(5105392647/10000000000 : ℝ)*X 2 0+(6288338971/10000000000 : ℝ)*X 2 1+(-909625863/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c305062_s4_s4_13 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_14 : ((-300772567/2500000000 : ℝ)*X 0 0+(2336027847/5000000000 : ℝ)*X 0 1+(-6519839131/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c305062_s4_s4_14 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_15 : ((4422116299/10000000000 : ℝ)*X 1 0+(-43979731/250000000 : ℝ)*X 1 1+(-799224251/1250000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c305062_s4_s4_15 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_16 : ((6067234811/10000000000 : ℝ)*X 2 0+(1241174837/2500000000 : ℝ)*X 2 1+(60019037/400000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c305062_s4_s4_16 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_20 : ((3258004129/5000000000 : ℝ)*X 0 0+(4856918947/10000000000 : ℝ)*X 0 1+(-456645249/5000000000 : ℝ)*X 0 2+(3258004129/5000000000 : ℝ)*X 1 0+(4856918947/10000000000 : ℝ)*X 1 1+(-456645249/5000000000 : ℝ)*X 1 2+(3258004129/5000000000 : ℝ)*X 2 0+(4856918947/10000000000 : ℝ)*X 2 1+(-456645249/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c305062_s4_s4_20 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_21 : ((-926545361/10000000000 : ℝ)*X 0 0+(5358207541/10000000000 : ℝ)*X 0 1+(-1207777419/2000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c305062_s4_s4_21 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_22 : ((6049381551/10000000000 : ℝ)*X 1 0+(-1624259669/10000000000 : ℝ)*X 1 1+(-4897437727/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c305062_s4_s4_22 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_23 : ((4653125277/10000000000 : ℝ)*X 2 0+(2825425271/5000000000 : ℝ)*X 2 1+(249657557/1000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c305062_s4_s4_23 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_27 : ((3323249033/5000000000 : ℝ)*X 0 0+(2289579057/5000000000 : ℝ)*X 0 1+(-1128211101/10000000000 : ℝ)*X 0 2+(3323249033/5000000000 : ℝ)*X 1 0+(2289579057/5000000000 : ℝ)*X 1 1+(-1128211101/10000000000 : ℝ)*X 1 2+(3323249033/5000000000 : ℝ)*X 2 0+(2289579057/5000000000 : ℝ)*X 2 1+(-1128211101/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c305062_s4_s4_27 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have ratio_s4_0 : (0 : ℝ) ≤ ((40531/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(40531/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (81181625959690223615799837/25546158625000000000000000000000 : ℝ) := by norm_num
    linear_combination (20587057679/125000000000 : ℝ)*(base39) + (6017703047/1000000000000 : ℝ)*(base49) + (164088261521/1000000000000 : ℝ)*(base60) + (5414778740289/1000000000000 : ℝ)*(major_s4_0) + (5414778740289/1000000000000 : ℝ)*(major_s4_1) + (5414778740289/1000000000000 : ℝ)*(major_s4_2) + (11633217/1000000000000 : ℝ)*(sp_s4_0) + (259471/20000000000 : ℝ)*(sp_s4_1) + (3644403743337/500000000000 : ℝ)*(sp_s4_7) + (7288778583347/1000000000000 : ℝ)*(sp_s4_8) + (58310307307/8000000000 : ℝ)*(sp_s4_9) + (3540737301403/1000000000000 : ℝ)*(sp_s4_13) + (5512599/200000000000 : ℝ)*(sp_s4_15) + (7676629/250000000000 : ℝ)*(sp_s4_23) + (3540737301403/1000000000000 : ℝ)*(f.failure) + (7288819119891/1000000000000 : ℝ)*(f.sum) + (87119927139351271367/154044327800000000000000000000000 : ℝ)*base62 + (291625134447771/932980000000000000000000000 : ℝ)*base65 + (1931839510199993/6604400000000000000000000000 : ℝ)*base66 + (89180124634491/145778125000000000000000000 : ℝ)*base68 + (6515211841071312407/102184634500000000000000000000000 : ℝ)*base71 + (143304866273/17524000000000000000000000 : ℝ)*base72 + (429386454453673/3302200000000000000000000000 : ℝ)*base75 + (143746904443059/1095250000000000000000000000 : ℝ)*base77 + (795216730530381407/28933876400000000000000000000000 : ℝ)*base79 + (1/1000000000000 : ℝ)*base83 + (453/781250000000000 : ℝ)*base87 + (453/781250000000000 : ℝ)*base89 + (453/781250000000000 : ℝ)*base91 + hcertificate_margin
  have ratio_s4_1 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(4081/10000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(4081/10000 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (91224793633764753/10000000000000000000000 : ℝ) := by norm_num
    linear_combination (28563770887/200000000000 : ℝ)*(base39) + (45790707301/1000000000000 : ℝ)*(base49) + (396823/500000000000 : ℝ)*(base60) + (5499944145541/1000000000000 : ℝ)*(major_s4_0) + (5499944145541/1000000000000 : ℝ)*(major_s4_1) + (5499944145541/1000000000000 : ℝ)*(major_s4_2) + (18303199/1000000000000 : ℝ)*(sp_s4_6) + (15109953/500000000000 : ℝ)*(sp_s4_7) + (24546447/500000000000 : ℝ)*(sp_s4_8) + (7403427858383/1000000000000 : ℝ)*(sp_s4_14) + (1480681797079/200000000000 : ℝ)*(sp_s4_15) + (7403458078289/1000000000000 : ℝ)*(sp_s4_16) + (3596241244133/1000000000000 : ℝ)*(sp_s4_20) + (20953079/125000000000 : ℝ)*(sp_s4_27) + (899106792991/250000000000 : ℝ)*(f.failure) + (7403458078289/1000000000000 : ℝ)*(f.sum) + (15499248516564709377/154044327800000000000000000000000 : ℝ)*base63 + (339133527429949/932980000000000000000000000 : ℝ)*base64 + (2806622984261323/6604400000000000000000000000 : ℝ)*base67 + (355356111352557/1166225000000000000000000000 : ℝ)*base68 + (16561606528818512699/306553903500000000000000000000000 : ℝ)*base71 + (15967052329931/52572000000000000000000000 : ℝ)*base73 + (1314548733150063/3302200000000000000000000000 : ℝ)*base74 + (1129599773989537/3285750000000000000000000000 : ℝ)*base76 + (12692887987105476791/86801629200000000000000000000000 : ℝ)*base78 + (331/3125000000000000 : ℝ)*base87 + (331/3125000000000000 : ℝ)*base89 + (331/3125000000000000 : ℝ)*base91 + hcertificate_margin
  have ratio_s4_2 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-6483/25000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-6483/25000 : ℝ)*X 1 2) := by
    have hcertificate_margin : (0 : ℝ) ≤ (45715697852793540861365004720483/3374341000459000000000000000000000000 : ℝ) := by norm_num
    linear_combination (1895867/200000000000 : ℝ)*(base11) + (678111992683/1000000000000 : ℝ)*(base39) + (298221/1000000000000 : ℝ)*(base40) + (320827/1000000000000 : ℝ)*(base59) + (4394099413653/1000000000000 : ℝ)*(major_s4_0) + (4394099413653/1000000000000 : ℝ)*(major_s4_1) + (4394099413653/1000000000000 : ℝ)*(major_s4_2) + (1659881/40000000000 : ℝ)*(sp_s4_0) + (6311809/1000000000000 : ℝ)*(sp_s4_2) + (2507871/40000000000 : ℝ)*(sp_s4_9) + (2957415393383/500000000000 : ℝ)*(sp_s4_21) + (2957440881563/500000000000 : ℝ)*(sp_s4_22) + (2957406377271/500000000000 : ℝ)*(sp_s4_23) + (1436656274081/500000000000 : ℝ)*(sp_s4_27) + (1436656274081/500000000000 : ℝ)*(f.failure) + (2957440881563/500000000000 : ℝ)*(f.sum) + (4582295136480996881/154044327800000000000000000000000 : ℝ)*base63 + (931555320620679/932980000000000000000000000 : ℝ)*base64 + (903423584270619/6604400000000000000000000000 : ℝ)*base67 + (948344110202127/2332450000000000000000000000 : ℝ)*base68 + (79987322698984528211/102184634500000000000000000000000 : ℝ)*base70 + (95762925264831/87620000000000000000000000 : ℝ)*base73 + (1323018347443139/3302200000000000000000000000 : ℝ)*base74 + (1001790999351807/1095250000000000000000000000 : ℝ)*base76 + (17628264642348458179/28933876400000000000000000000000 : ℝ)*base79 + (573/3125000000000000 : ℝ)*base87 + (573/3125000000000000 : ℝ)*base89 + (573/3125000000000000 : ℝ)*base91 + hcertificate_margin
  exact ⟨ratio_s4_0,ratio_s4_1,ratio_s4_2⟩

end HlawkaSchatten.DiagonalCutoff4

theorem solution (p : ℝ) (hpa : (133/32 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (4779/3125 : ℝ) (93447/50000 : ℝ) (76771/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, true, false]])
    (hprev3 : (0 : ℝ) ≤ ((13143/20000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(13143/20000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(16511/25000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(16511/25000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-46649/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-46649/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((40531/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(40531/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(4081/10000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(4081/10000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-6483/25000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-6483/25000 : ℝ)*X 1 2) := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c305062_s4 p hpa hpb X hX hprev3

#print axioms solution
