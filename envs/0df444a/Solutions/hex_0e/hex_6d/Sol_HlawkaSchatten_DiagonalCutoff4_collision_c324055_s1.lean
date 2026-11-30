-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c324055_s1
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-29T01:57:57.190906+00:00
-- url     : https://prove2.me/submissions/264d4870-aa00-4b93-9b8c-8a5058647855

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
theorem collision_support_c324055_s1_s1_0 (p : ℝ) (hpa : (21/4 : ℝ) ≤ p) (hpb : p ≤ (85/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-67175191/400000000 : ℝ)*x 0 + (5586392097/10000000000 : ℝ)*x 1 + (4761439989/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (67175191/400000000 : ℝ)^85 ≤ (1387980352571/12500000000000 : ℝ)^69 := by
    have hnat : (67175191 : ℕ)^85*12500000000000^69 ≤ 1387980352571^69*400000000^85 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      67175191 400000000 1387980352571 12500000000000 85 69 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5586392097/10000000000 : ℝ)^85 ≤ (9761694604711/20000000000000 : ℝ)^69 := by
    have hnat : (5586392097 : ℕ)^85*20000000000000^69 ≤ 9761694604711^69*10000000000^85 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5586392097 10000000000 9761694604711 20000000000000 85 69 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4761439989/10000000000 : ℝ)^85 ≤ (40087684137771/100000000000000 : ℝ)^69 := by
    have hnat : (4761439989 : ℕ)^85*100000000000000^69 ≤ 40087684137771^69*10000000000^85 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4761439989 10000000000 40087684137771 100000000000000 85 69 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (85/16 : ℝ)) 85 69 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-67175191/400000000 : ℝ), (5586392097/10000000000 : ℝ), (4761439989/10000000000 : ℝ)] ![(1387980352571/12500000000000 : ℝ), (9761694604711/20000000000000 : ℝ), (40087684137771/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-67175191/400000000 : ℝ)|^85 ≤ (1387980352571/12500000000000 : ℝ)^69
        have hw : |(-67175191/400000000 : ℝ)|=(67175191/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5586392097/10000000000 : ℝ)|^85 ≤ (9761694604711/20000000000000 : ℝ)^69
        have hw : |(5586392097/10000000000 : ℝ)|=(5586392097/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4761439989/10000000000 : ℝ)|^85 ≤ (40087684137771/100000000000000 : ℝ)^69
        have hw : |(4761439989/10000000000 : ℝ)|=(4761439989/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c324055_s1_s1_1 (p : ℝ) (hpa : (21/4 : ℝ) ≤ p) (hpb : p ≤ (85/16 : ℝ)) (x : Fin 3 → ℝ) :
    (4750696233/10000000000 : ℝ)*x 0 + (-400154449/5000000000 : ℝ)*x 1 + (1241327119/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4750696233/10000000000 : ℝ)^85 ≤ (39976284205499/100000000000000 : ℝ)^69 := by
    have hnat : (4750696233 : ℕ)^85*100000000000000^69 ≤ 39976284205499^69*10000000000^85 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4750696233 10000000000 39976284205499 100000000000000 85 69 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (400154449/5000000000 : ℝ)^85 ≤ (1113988189461/25000000000000 : ℝ)^69 := by
    have hnat : (400154449 : ℕ)^85*25000000000000^69 ≤ 1113988189461^69*5000000000^85 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      400154449 5000000000 1113988189461 25000000000000 85 69 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1241327119/2000000000 : ℝ)^85 ≤ (13891940757571/25000000000000 : ℝ)^69 := by
    have hnat : (1241327119 : ℕ)^85*25000000000000^69 ≤ 13891940757571^69*2000000000^85 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1241327119 2000000000 13891940757571 25000000000000 85 69 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (85/16 : ℝ)) 85 69 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4750696233/10000000000 : ℝ), (-400154449/5000000000 : ℝ), (1241327119/2000000000 : ℝ)] ![(39976284205499/100000000000000 : ℝ), (1113988189461/25000000000000 : ℝ), (13891940757571/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4750696233/10000000000 : ℝ)|^85 ≤ (39976284205499/100000000000000 : ℝ)^69
        have hw : |(4750696233/10000000000 : ℝ)|=(4750696233/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-400154449/5000000000 : ℝ)|^85 ≤ (1113988189461/25000000000000 : ℝ)^69
        have hw : |(-400154449/5000000000 : ℝ)|=(400154449/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1241327119/2000000000 : ℝ)|^85 ≤ (13891940757571/25000000000000 : ℝ)^69
        have hw : |(1241327119/2000000000 : ℝ)|=(1241327119/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c324055_s1_s1_2 (p : ℝ) (hpa : (21/4 : ℝ) ≤ p) (hpb : p ≤ (85/16 : ℝ)) (x : Fin 3 → ℝ) :
    (4735406899/10000000000 : ℝ)*x 0 + (5633670763/10000000000 : ℝ)*x 1 + (-824955923/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4735406899/10000000000 : ℝ)^85 ≤ (9954463193307/25000000000000 : ℝ)^69 := by
    have hnat : (4735406899 : ℕ)^85*25000000000000^69 ≤ 9954463193307^69*10000000000^85 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4735406899 10000000000 9954463193307 25000000000000 85 69 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5633670763/10000000000 : ℝ)^85 ≤ (49317831894231/100000000000000 : ℝ)^69 := by
    have hnat : (5633670763 : ℕ)^85*100000000000000^69 ≤ 49317831894231^69*10000000000^85 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5633670763 10000000000 49317831894231 100000000000000 85 69 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (824955923/5000000000 : ℝ)^85 ≤ (21219365853/195312500000 : ℝ)^69 := by
    have hnat : (824955923 : ℕ)^85*195312500000^69 ≤ 21219365853^69*5000000000^85 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      824955923 5000000000 21219365853 195312500000 85 69 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (85/16 : ℝ)) 85 69 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4735406899/10000000000 : ℝ), (5633670763/10000000000 : ℝ), (-824955923/5000000000 : ℝ)] ![(9954463193307/25000000000000 : ℝ), (49317831894231/100000000000000 : ℝ), (21219365853/195312500000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4735406899/10000000000 : ℝ)|^85 ≤ (9954463193307/25000000000000 : ℝ)^69
        have hw : |(4735406899/10000000000 : ℝ)|=(4735406899/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5633670763/10000000000 : ℝ)|^85 ≤ (49317831894231/100000000000000 : ℝ)^69
        have hw : |(5633670763/10000000000 : ℝ)|=(5633670763/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-824955923/5000000000 : ℝ)|^85 ≤ (21219365853/195312500000 : ℝ)^69
        have hw : |(-824955923/5000000000 : ℝ)|=(824955923/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c324055_s1_s1_6 (p : ℝ) (hpa : (21/4 : ℝ) ≤ p) (hpb : p ≤ (85/16 : ℝ)) (x : Fin 3 → ℝ) :
    (6304194527/10000000000 : ℝ)*x 0 + (3750542163/10000000000 : ℝ)*x 1 + (122837009/625000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (6304194527/10000000000 : ℝ)^85 ≤ (56645694455771/100000000000000 : ℝ)^69 := by
    have hnat : (6304194527 : ℕ)^85*100000000000000^69 ≤ 56645694455771^69*10000000000^85 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6304194527 10000000000 56645694455771 100000000000000 85 69 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3750542163/10000000000 : ℝ)^85 ≤ (5975348617609/20000000000000 : ℝ)^69 := by
    have hnat : (3750542163 : ℕ)^85*20000000000000^69 ≤ 5975348617609^69*10000000000^85 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3750542163 10000000000 5975348617609 20000000000000 85 69 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (122837009/625000000 : ℝ)^85 ≤ (6738781223427/50000000000000 : ℝ)^69 := by
    have hnat : (122837009 : ℕ)^85*50000000000000^69 ≤ 6738781223427^69*625000000^85 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      122837009 625000000 6738781223427 50000000000000 85 69 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (85/16 : ℝ)) 85 69 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(6304194527/10000000000 : ℝ), (3750542163/10000000000 : ℝ), (122837009/625000000 : ℝ)] ![(56645694455771/100000000000000 : ℝ), (5975348617609/20000000000000 : ℝ), (6738781223427/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(6304194527/10000000000 : ℝ)|^85 ≤ (56645694455771/100000000000000 : ℝ)^69
        have hw : |(6304194527/10000000000 : ℝ)|=(6304194527/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3750542163/10000000000 : ℝ)|^85 ≤ (5975348617609/20000000000000 : ℝ)^69
        have hw : |(3750542163/10000000000 : ℝ)|=(3750542163/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(122837009/625000000 : ℝ)|^85 ≤ (6738781223427/50000000000000 : ℝ)^69
        have hw : |(122837009/625000000 : ℝ)|=(122837009/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c324055_s1_s1_7 (p : ℝ) (hpa : (21/4 : ℝ) ≤ p) (hpb : p ≤ (85/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-168668853/1250000000 : ℝ)*x 0 + (4992073259/10000000000 : ℝ)*x 1 + (175207983/312500000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (168668853/1250000000 : ℝ)^85 ≤ (4240184067639/50000000000000 : ℝ)^69 := by
    have hnat : (168668853 : ℕ)^85*50000000000000^69 ≤ 4240184067639^69*1250000000^85 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      168668853 1250000000 4240184067639 50000000000000 85 69 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4992073259/10000000000 : ℝ)^85 ≤ (42492972509983/100000000000000 : ℝ)^69 := by
    have hnat : (4992073259 : ℕ)^85*100000000000000^69 ≤ 42492972509983^69*10000000000^85 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4992073259 10000000000 42492972509983 100000000000000 85 69 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (175207983/312500000 : ℝ)^85 ≤ (49026659342993/100000000000000 : ℝ)^69 := by
    have hnat : (175207983 : ℕ)^85*100000000000000^69 ≤ 49026659342993^69*312500000^85 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      175207983 312500000 49026659342993 100000000000000 85 69 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (85/16 : ℝ)) 85 69 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-168668853/1250000000 : ℝ), (4992073259/10000000000 : ℝ), (175207983/312500000 : ℝ)] ![(4240184067639/50000000000000 : ℝ), (42492972509983/100000000000000 : ℝ), (49026659342993/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-168668853/1250000000 : ℝ)|^85 ≤ (4240184067639/50000000000000 : ℝ)^69
        have hw : |(-168668853/1250000000 : ℝ)|=(168668853/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4992073259/10000000000 : ℝ)|^85 ≤ (42492972509983/100000000000000 : ℝ)^69
        have hw : |(4992073259/10000000000 : ℝ)|=(4992073259/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(175207983/312500000 : ℝ)|^85 ≤ (49026659342993/100000000000000 : ℝ)^69
        have hw : |(175207983/312500000 : ℝ)|=(175207983/312500000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c324055_s1_s1_8 (p : ℝ) (hpa : (21/4 : ℝ) ≤ p) (hpb : p ≤ (85/16 : ℝ)) (x : Fin 3 → ℝ) :
    (7457799/16000000 : ℝ)*x 0 + (-51825849/2500000000 : ℝ)*x 1 + (661508443/1000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (7457799/16000000 : ℝ)^85 ≤ (19524906922251/50000000000000 : ℝ)^69 := by
    have hnat : (7457799 : ℕ)^85*50000000000000^69 ≤ 19524906922251^69*16000000^85 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      7457799 16000000 19524906922251 50000000000000 85 69 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (51825849/2500000000 : ℝ)^85 ≤ (210957169677/25000000000000 : ℝ)^69 := by
    have hnat : (51825849 : ℕ)^85*25000000000000^69 ≤ 210957169677^69*2500000000^85 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      51825849 2500000000 210957169677 25000000000000 85 69 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (661508443/1000000000 : ℝ)^85 ≤ (60106357469481/100000000000000 : ℝ)^69 := by
    have hnat : (661508443 : ℕ)^85*100000000000000^69 ≤ 60106357469481^69*1000000000^85 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      661508443 1000000000 60106357469481 100000000000000 85 69 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (85/16 : ℝ)) 85 69 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(7457799/16000000 : ℝ), (-51825849/2500000000 : ℝ), (661508443/1000000000 : ℝ)] ![(19524906922251/50000000000000 : ℝ), (210957169677/25000000000000 : ℝ), (60106357469481/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(7457799/16000000 : ℝ)|^85 ≤ (19524906922251/50000000000000 : ℝ)^69
        have hw : |(7457799/16000000 : ℝ)|=(7457799/16000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-51825849/2500000000 : ℝ)|^85 ≤ (210957169677/25000000000000 : ℝ)^69
        have hw : |(-51825849/2500000000 : ℝ)|=(51825849/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(661508443/1000000000 : ℝ)|^85 ≤ (60106357469481/100000000000000 : ℝ)^69
        have hw : |(661508443/1000000000 : ℝ)|=(661508443/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c324055_s1_s1_9 (p : ℝ) (hpa : (21/4 : ℝ) ≤ p) (hpb : p ≤ (85/16 : ℝ)) (x : Fin 3 → ℝ) :
    (116143103/250000000 : ℝ)*x 0 + (627318311/1000000000 : ℝ)*x 1 + (-170208247/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (116143103/250000000 : ℝ)^85 ≤ (777818748197/2000000000000 : ℝ)^69 := by
    have hnat : (116143103 : ℕ)^85*2000000000000^69 ≤ 777818748197^69*250000000^85 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      116143103 250000000 777818748197 2000000000000 85 69 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (627318311/1000000000 : ℝ)^85 ≤ (56302626095171/100000000000000 : ℝ)^69 := by
    have hnat : (627318311 : ℕ)^85*100000000000000^69 ≤ 56302626095171^69*1000000000^85 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      627318311 1000000000 56302626095171 100000000000000 85 69 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (170208247/2000000000 : ℝ)^85 ≤ (4806436475943/100000000000000 : ℝ)^69 := by
    have hnat : (170208247 : ℕ)^85*100000000000000^69 ≤ 4806436475943^69*2000000000^85 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      170208247 2000000000 4806436475943 100000000000000 85 69 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (85/16 : ℝ)) 85 69 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(116143103/250000000 : ℝ), (627318311/1000000000 : ℝ), (-170208247/2000000000 : ℝ)] ![(777818748197/2000000000000 : ℝ), (56302626095171/100000000000000 : ℝ), (4806436475943/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(116143103/250000000 : ℝ)|^85 ≤ (777818748197/2000000000000 : ℝ)^69
        have hw : |(116143103/250000000 : ℝ)|=(116143103/250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(627318311/1000000000 : ℝ)|^85 ≤ (56302626095171/100000000000000 : ℝ)^69
        have hw : |(627318311/1000000000 : ℝ)|=(627318311/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-170208247/2000000000 : ℝ)|^85 ≤ (4806436475943/100000000000000 : ℝ)^69
        have hw : |(-170208247/2000000000 : ℝ)|=(170208247/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c324055_s1_s1_13 (p : ℝ) (hpa : (21/4 : ℝ) ≤ p) (hpb : p ≤ (85/16 : ℝ)) (x : Fin 3 → ℝ) :
    (528943389/1000000000 : ℝ)*x 0 + (1408214737/2500000000 : ℝ)*x 1 + (887115867/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (528943389/1000000000 : ℝ)^85 ≤ (9126456550103/20000000000000 : ℝ)^69 := by
    have hnat : (528943389 : ℕ)^85*20000000000000^69 ≤ 9126456550103^69*1000000000^85 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      528943389 1000000000 9126456550103 20000000000000 85 69 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1408214737/2500000000 : ℝ)^85 ≤ (1972363095111/4000000000000 : ℝ)^69 := by
    have hnat : (1408214737 : ℕ)^85*4000000000000^69 ≤ 1972363095111^69*2500000000^85 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1408214737 2500000000 1972363095111 4000000000000 85 69 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (887115867/10000000000 : ℝ)^85 ≤ (5058639850627/100000000000000 : ℝ)^69 := by
    have hnat : (887115867 : ℕ)^85*100000000000000^69 ≤ 5058639850627^69*10000000000^85 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      887115867 10000000000 5058639850627 100000000000000 85 69 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (85/16 : ℝ)) 85 69 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(528943389/1000000000 : ℝ), (1408214737/2500000000 : ℝ), (887115867/10000000000 : ℝ)] ![(9126456550103/20000000000000 : ℝ), (1972363095111/4000000000000 : ℝ), (5058639850627/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(528943389/1000000000 : ℝ)|^85 ≤ (9126456550103/20000000000000 : ℝ)^69
        have hw : |(528943389/1000000000 : ℝ)|=(528943389/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1408214737/2500000000 : ℝ)|^85 ≤ (1972363095111/4000000000000 : ℝ)^69
        have hw : |(1408214737/2500000000 : ℝ)|=(1408214737/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(887115867/10000000000 : ℝ)|^85 ≤ (5058639850627/100000000000000 : ℝ)^69
        have hw : |(887115867/10000000000 : ℝ)|=(887115867/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c324055_s1_s1_14 (p : ℝ) (hpa : (21/4 : ℝ) ≤ p) (hpb : p ≤ (85/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-380643907/5000000000 : ℝ)*x 0 + (1318775927/2500000000 : ℝ)*x 1 + (1431839939/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (380643907/5000000000 : ℝ)^85 ≤ (2094922193109/50000000000000 : ℝ)^69 := by
    have hnat : (380643907 : ℕ)^85*50000000000000^69 ≤ 2094922193109^69*5000000000^85 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      380643907 5000000000 2094922193109 50000000000000 85 69 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1318775927/2500000000 : ℝ)^85 ≤ (45480036007867/100000000000000 : ℝ)^69 := by
    have hnat : (1318775927 : ℕ)^85*100000000000000^69 ≤ 45480036007867^69*2500000000^85 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1318775927 2500000000 45480036007867 100000000000000 85 69 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1431839939/2500000000 : ℝ)^85 ≤ (1572816237297/3125000000000 : ℝ)^69 := by
    have hnat : (1431839939 : ℕ)^85*3125000000000^69 ≤ 1572816237297^69*2500000000^85 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1431839939 2500000000 1572816237297 3125000000000 85 69 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (85/16 : ℝ)) 85 69 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-380643907/5000000000 : ℝ), (1318775927/2500000000 : ℝ), (1431839939/2500000000 : ℝ)] ![(2094922193109/50000000000000 : ℝ), (45480036007867/100000000000000 : ℝ), (1572816237297/3125000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-380643907/5000000000 : ℝ)|^85 ≤ (2094922193109/50000000000000 : ℝ)^69
        have hw : |(-380643907/5000000000 : ℝ)|=(380643907/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1318775927/2500000000 : ℝ)|^85 ≤ (45480036007867/100000000000000 : ℝ)^69
        have hw : |(1318775927/2500000000 : ℝ)|=(1318775927/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1431839939/2500000000 : ℝ)|^85 ≤ (1572816237297/3125000000000 : ℝ)^69
        have hw : |(1431839939/2500000000 : ℝ)|=(1431839939/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c324055_s1_s1_15 (p : ℝ) (hpa : (21/4 : ℝ) ≤ p) (hpb : p ≤ (85/16 : ℝ)) (x : Fin 3 → ℝ) :
    (4390991861/10000000000 : ℝ)*x 0 + (-64992333/1000000000 : ℝ)*x 1 + (1657445717/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4390991861/10000000000 : ℝ)^85 ≤ (3628094619359/10000000000000 : ℝ)^69 := by
    have hnat : (4390991861 : ℕ)^85*10000000000000^69 ≤ 3628094619359^69*10000000000^85 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4390991861 10000000000 3628094619359 10000000000000 85 69 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (64992333/1000000000 : ℝ)^85 ≤ (344813117887/10000000000000 : ℝ)^69 := by
    have hnat : (64992333 : ℕ)^85*10000000000000^69 ≤ 344813117887^69*1000000000^85 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      64992333 1000000000 344813117887 10000000000000 85 69 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1657445717/2500000000 : ℝ)^85 ≤ (30135461304507/50000000000000 : ℝ)^69 := by
    have hnat : (1657445717 : ℕ)^85*50000000000000^69 ≤ 30135461304507^69*2500000000^85 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1657445717 2500000000 30135461304507 50000000000000 85 69 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (85/16 : ℝ)) 85 69 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4390991861/10000000000 : ℝ), (-64992333/1000000000 : ℝ), (1657445717/2500000000 : ℝ)] ![(3628094619359/10000000000000 : ℝ), (344813117887/10000000000000 : ℝ), (30135461304507/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4390991861/10000000000 : ℝ)|^85 ≤ (3628094619359/10000000000000 : ℝ)^69
        have hw : |(4390991861/10000000000 : ℝ)|=(4390991861/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-64992333/1000000000 : ℝ)|^85 ≤ (344813117887/10000000000000 : ℝ)^69
        have hw : |(-64992333/1000000000 : ℝ)|=(64992333/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1657445717/2500000000 : ℝ)|^85 ≤ (30135461304507/50000000000000 : ℝ)^69
        have hw : |(1657445717/2500000000 : ℝ)|=(1657445717/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c324055_s1_s1_16 (p : ℝ) (hpa : (21/4 : ℝ) ≤ p) (hpb : p ≤ (85/16 : ℝ)) (x : Fin 3 → ℝ) :
    (1424966771/2500000000 : ℝ)*x 0 + (332670269/625000000 : ℝ)*x 1 + (-29213449/400000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1424966771/2500000000 : ℝ)^85 ≤ (10006533337901/20000000000000 : ℝ)^69 := by
    have hnat : (1424966771 : ℕ)^85*20000000000000^69 ≤ 10006533337901^69*2500000000^85 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1424966771 2500000000 10006533337901 20000000000000 85 69 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (332670269/625000000 : ℝ)^85 ≤ (22993167891071/50000000000000 : ℝ)^69 := by
    have hnat : (332670269 : ℕ)^85*50000000000000^69 ≤ 22993167891071^69*625000000^85 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      332670269 625000000 22993167891071 50000000000000 85 69 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (29213449/400000000 : ℝ)^85 ≤ (1990498761083/50000000000000 : ℝ)^69 := by
    have hnat : (29213449 : ℕ)^85*50000000000000^69 ≤ 1990498761083^69*400000000^85 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      29213449 400000000 1990498761083 50000000000000 85 69 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (85/16 : ℝ)) 85 69 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1424966771/2500000000 : ℝ), (332670269/625000000 : ℝ), (-29213449/400000000 : ℝ)] ![(10006533337901/20000000000000 : ℝ), (22993167891071/50000000000000 : ℝ), (1990498761083/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1424966771/2500000000 : ℝ)|^85 ≤ (10006533337901/20000000000000 : ℝ)^69
        have hw : |(1424966771/2500000000 : ℝ)|=(1424966771/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(332670269/625000000 : ℝ)|^85 ≤ (22993167891071/50000000000000 : ℝ)^69
        have hw : |(332670269/625000000 : ℝ)|=(332670269/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-29213449/400000000 : ℝ)|^85 ≤ (1990498761083/50000000000000 : ℝ)^69
        have hw : |(-29213449/400000000 : ℝ)|=(29213449/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c324055_s1_s1_20 (p : ℝ) (hpa : (21/4 : ℝ) ≤ p) (hpb : p ≤ (85/16 : ℝ)) (x : Fin 3 → ℝ) :
    (1868201197/2500000000 : ℝ)*x 0 + (3287389633/10000000000 : ℝ)*x 1 + (843525033/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1868201197/2500000000 : ℝ)^85 ≤ (69846799334433/100000000000000 : ℝ)^69 := by
    have hnat : (1868201197 : ℕ)^85*100000000000000^69 ≤ 69846799334433^69*2500000000^85 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1868201197 2500000000 69846799334433 100000000000000 85 69 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3287389633/10000000000 : ℝ)^85 ≤ (793718849553/3125000000000 : ℝ)^69 := by
    have hnat : (3287389633 : ℕ)^85*3125000000000^69 ≤ 793718849553^69*10000000000^85 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3287389633 10000000000 793718849553 3125000000000 85 69 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (843525033/10000000000 : ℝ)^85 ≤ (1188549366497/25000000000000 : ℝ)^69 := by
    have hnat : (843525033 : ℕ)^85*25000000000000^69 ≤ 1188549366497^69*10000000000^85 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      843525033 10000000000 1188549366497 25000000000000 85 69 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (85/16 : ℝ)) 85 69 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1868201197/2500000000 : ℝ), (3287389633/10000000000 : ℝ), (843525033/10000000000 : ℝ)] ![(69846799334433/100000000000000 : ℝ), (793718849553/3125000000000 : ℝ), (1188549366497/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1868201197/2500000000 : ℝ)|^85 ≤ (69846799334433/100000000000000 : ℝ)^69
        have hw : |(1868201197/2500000000 : ℝ)|=(1868201197/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3287389633/10000000000 : ℝ)|^85 ≤ (793718849553/3125000000000 : ℝ)^69
        have hw : |(3287389633/10000000000 : ℝ)|=(3287389633/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(843525033/10000000000 : ℝ)|^85 ≤ (1188549366497/25000000000000 : ℝ)^69
        have hw : |(843525033/10000000000 : ℝ)|=(843525033/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c324055_s1_s1_21 (p : ℝ) (hpa : (21/4 : ℝ) ≤ p) (hpb : p ≤ (85/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-207845241/2500000000 : ℝ)*x 0 + (769963329/1250000000 : ℝ)*x 1 + (119497769/250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (207845241/2500000000 : ℝ)^85 ≤ (116750552177/2500000000000 : ℝ)^69 := by
    have hnat : (207845241 : ℕ)^85*2500000000000^69 ≤ 116750552177^69*2500000000^85 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      207845241 2500000000 116750552177 2500000000000 85 69 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (769963329/1250000000 : ℝ)^85 ≤ (688132971003/1250000000000 : ℝ)^69 := by
    have hnat : (769963329 : ℕ)^85*1250000000000^69 ≤ 688132971003^69*1250000000^85 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      769963329 1250000000 688132971003 1250000000000 85 69 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (119497769/250000000 : ℝ)^85 ≤ (20139670109857/50000000000000 : ℝ)^69 := by
    have hnat : (119497769 : ℕ)^85*50000000000000^69 ≤ 20139670109857^69*250000000^85 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      119497769 250000000 20139670109857 50000000000000 85 69 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (85/16 : ℝ)) 85 69 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-207845241/2500000000 : ℝ), (769963329/1250000000 : ℝ), (119497769/250000000 : ℝ)] ![(116750552177/2500000000000 : ℝ), (688132971003/1250000000000 : ℝ), (20139670109857/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-207845241/2500000000 : ℝ)|^85 ≤ (116750552177/2500000000000 : ℝ)^69
        have hw : |(-207845241/2500000000 : ℝ)|=(207845241/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(769963329/1250000000 : ℝ)|^85 ≤ (688132971003/1250000000000 : ℝ)^69
        have hw : |(769963329/1250000000 : ℝ)|=(769963329/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(119497769/250000000 : ℝ)|^85 ≤ (20139670109857/50000000000000 : ℝ)^69
        have hw : |(119497769/250000000 : ℝ)|=(119497769/250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c324055_s1_s1_22 (p : ℝ) (hpa : (21/4 : ℝ) ≤ p) (hpb : p ≤ (85/16 : ℝ)) (x : Fin 3 → ℝ) :
    (225806967/400000000 : ℝ)*x 0 + (-175136009/10000000000 : ℝ)*x 1 + (1137010687/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (225806967/400000000 : ℝ)^85 ≤ (49441914747851/100000000000000 : ℝ)^69 := by
    have hnat : (225806967 : ℕ)^85*100000000000000^69 ≤ 49441914747851^69*400000000^85 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      225806967 400000000 49441914747851 100000000000000 85 69 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (175136009/10000000000 : ℝ)^85 ≤ (342777434379/50000000000000 : ℝ)^69 := by
    have hnat : (175136009 : ℕ)^85*50000000000000^69 ≤ 342777434379^69*10000000000^85 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      175136009 10000000000 342777434379 50000000000000 85 69 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1137010687/2000000000 : ℝ)^85 ≤ (12468132593117/25000000000000 : ℝ)^69 := by
    have hnat : (1137010687 : ℕ)^85*25000000000000^69 ≤ 12468132593117^69*2000000000^85 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1137010687 2000000000 12468132593117 25000000000000 85 69 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (85/16 : ℝ)) 85 69 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(225806967/400000000 : ℝ), (-175136009/10000000000 : ℝ), (1137010687/2000000000 : ℝ)] ![(49441914747851/100000000000000 : ℝ), (342777434379/50000000000000 : ℝ), (12468132593117/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(225806967/400000000 : ℝ)|^85 ≤ (49441914747851/100000000000000 : ℝ)^69
        have hw : |(225806967/400000000 : ℝ)|=(225806967/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-175136009/10000000000 : ℝ)|^85 ≤ (342777434379/50000000000000 : ℝ)^69
        have hw : |(-175136009/10000000000 : ℝ)|=(175136009/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1137010687/2000000000 : ℝ)|^85 ≤ (12468132593117/25000000000000 : ℝ)^69
        have hw : |(1137010687/2000000000 : ℝ)|=(1137010687/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c324055_s1_s1_23 (p : ℝ) (hpa : (21/4 : ℝ) ≤ p) (hpb : p ≤ (85/16 : ℝ)) (x : Fin 3 → ℝ) :
    (4308642277/10000000000 : ℝ)*x 0 + (788168809/1250000000 : ℝ)*x 1 + (-636745129/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4308642277/10000000000 : ℝ)^85 ≤ (35444578447549/100000000000000 : ℝ)^69 := by
    have hnat : (4308642277 : ℕ)^85*100000000000000^69 ≤ 35444578447549^69*10000000000^85 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4308642277 10000000000 35444578447549 100000000000000 85 69 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (788168809/1250000000 : ℝ)^85 ≤ (28329244923037/50000000000000 : ℝ)^69 := by
    have hnat : (788168809 : ℕ)^85*50000000000000^69 ≤ 28329244923037^69*1250000000^85 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      788168809 1250000000 28329244923037 50000000000000 85 69 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (636745129/5000000000 : ℝ)^85 ≤ (7896931686801/100000000000000 : ℝ)^69 := by
    have hnat : (636745129 : ℕ)^85*100000000000000^69 ≤ 7896931686801^69*5000000000^85 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      636745129 5000000000 7896931686801 100000000000000 85 69 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (85/16 : ℝ)) 85 69 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4308642277/10000000000 : ℝ), (788168809/1250000000 : ℝ), (-636745129/5000000000 : ℝ)] ![(35444578447549/100000000000000 : ℝ), (28329244923037/50000000000000 : ℝ), (7896931686801/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4308642277/10000000000 : ℝ)|^85 ≤ (35444578447549/100000000000000 : ℝ)^69
        have hw : |(4308642277/10000000000 : ℝ)|=(4308642277/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(788168809/1250000000 : ℝ)|^85 ≤ (28329244923037/50000000000000 : ℝ)^69
        have hw : |(788168809/1250000000 : ℝ)|=(788168809/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-636745129/5000000000 : ℝ)|^85 ≤ (7896931686801/100000000000000 : ℝ)^69
        have hw : |(-636745129/5000000000 : ℝ)|=(636745129/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c324055_s1_s1_27 (p : ℝ) (hpa : (21/4 : ℝ) ≤ p) (hpb : p ≤ (85/16 : ℝ)) (x : Fin 3 → ℝ) :
    (1917839179/2500000000 : ℝ)*x 0 + (271253987/1250000000 : ℝ)*x 1 + (372972521/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1917839179/2500000000 : ℝ)^85 ≤ (18034988920949/25000000000000 : ℝ)^69 := by
    have hnat : (1917839179 : ℕ)^85*25000000000000^69 ≤ 18034988920949^69*2500000000^85 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1917839179 2500000000 18034988920949 25000000000000 85 69 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (271253987/1250000000 : ℝ)^85 ≤ (190332609111/1250000000000 : ℝ)^69 := by
    have hnat : (271253987 : ℕ)^85*1250000000000^69 ≤ 190332609111^69*1250000000^85 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      271253987 1250000000 190332609111 1250000000000 85 69 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (372972521/2000000000 : ℝ)^85 ≤ (6316717788357/50000000000000 : ℝ)^69 := by
    have hnat : (372972521 : ℕ)^85*50000000000000^69 ≤ 6316717788357^69*2000000000^85 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      372972521 2000000000 6316717788357 50000000000000 85 69 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (85/16 : ℝ)) 85 69 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1917839179/2500000000 : ℝ), (271253987/1250000000 : ℝ), (372972521/2000000000 : ℝ)] ![(18034988920949/25000000000000 : ℝ), (190332609111/1250000000000 : ℝ), (6316717788357/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1917839179/2500000000 : ℝ)|^85 ≤ (18034988920949/25000000000000 : ℝ)^69
        have hw : |(1917839179/2500000000 : ℝ)|=(1917839179/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(271253987/1250000000 : ℝ)|^85 ≤ (190332609111/1250000000000 : ℝ)^69
        have hw : |(271253987/1250000000 : ℝ)|=(271253987/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(372972521/2000000000 : ℝ)|^85 ≤ (6316717788357/50000000000000 : ℝ)^69
        have hw : |(372972521/2000000000 : ℝ)|=(372972521/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_c324055_s1 (p : ℝ) (hpa : (21/4 : ℝ) ≤ p) (hpb : p ≤ (85/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (49571/25000 : ℝ) (83049/50000 : ℝ) (81117/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, true]])
    (hprev0 : (0 : ℝ) ≤ ((17319/25000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(17319/25000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(8259/12500 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(8259/12500 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(67249/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(67249/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((18893/50000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(18893/50000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(38349/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(38349/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(38023/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(38023/100000 : ℝ)*X 1 2) := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : RawLinearData _ _ X N P T := raw_linear_data (by linarith : (1 : ℝ) ≤ p) X hX.raw
  have bounds := raw_linear_data_bounds f (by norm_num)
  have main0 : (81117/100000 : ℝ)*P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.main 0
    change (81117/100000 : ℝ)*P 0 ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order0 : 0 ≤ ((1 : ℝ)*(X 1 2+X 2 2)) ∧ ((1 : ℝ)*(X 1 2+X 2 2)) ≤ ((1 : ℝ)*(X 1 1+X 2 1)) ∧ ((1 : ℝ)*(X 1 1+X 2 1)) ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.ordered 0
    change 0 ≤ ((1 : ℝ)*pair X 0 2) ∧ ((1 : ℝ)*pair X 0 2) ≤ ((1 : ℝ)*pair X 0 1) ∧ ((1 : ℝ)*pair X 0 1) ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main1 : (81117/100000 : ℝ)*P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.main 1
    change (81117/100000 : ℝ)*P 1 ≤ ((1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order1 : 0 ≤ ((-1 : ℝ)*(X 0 2+X 2 2)) ∧ ((-1 : ℝ)*(X 0 2+X 2 2)) ≤ ((1 : ℝ)*(X 0 0+X 2 0)) ∧ ((1 : ℝ)*(X 0 0+X 2 0)) ≤ ((1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.ordered 1
    change 0 ≤ ((-1 : ℝ)*pair X 1 2) ∧ ((-1 : ℝ)*pair X 1 2) ≤ ((1 : ℝ)*pair X 1 0) ∧ ((1 : ℝ)*pair X 1 0) ≤ ((1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main2 : (81117/100000 : ℝ)*P 2 ≤ ((1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.main 2
    change (81117/100000 : ℝ)*P 2 ≤ ((1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order2 : 0 ≤ ((1 : ℝ)*(X 0 1+X 1 1)) ∧ ((1 : ℝ)*(X 0 1+X 1 1)) ≤ ((1 : ℝ)*(X 0 0+X 1 0)) ∧ ((1 : ℝ)*(X 0 0+X 1 0)) ≤ ((1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.ordered 2
    change 0 ≤ ((1 : ℝ)*pair X 2 1) ∧ ((1 : ℝ)*pair X 2 1) ≤ ((1 : ℝ)*pair X 2 0) ∧ ((1 : ℝ)*pair X 2 0) ≤ ((1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have base15 : ((1 : ℝ)*X 1 0+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    linarith only [(f.coord 1 0).2]
  have base19 : ((1 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    linarith only [(f.coord 1 2).2]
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
  rcases hprev0 with ⟨ratio_s0_0,ratio_s0_1,ratio_s0_2⟩
  have s1_pow0 : (17319/25000 : ℝ) ^ (21/4 : ℝ) ≤ (7278296152222121027/50000000000000000000 : ℝ) := by
    have hpowers : (17319/25000 : ℝ)^21 ≤ (7278296152222121027/50000000000000000000 : ℝ)^4 := by
      have hnat : (17319 : ℕ)^21*50000000000000000000^4 ≤ 7278296152222121027^4*25000^21 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        17319 25000 7278296152222121027 50000000000000000000 21 4 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (17319/25000 : ℝ)) (X := (7278296152222121027/50000000000000000000 : ℝ)) (by norm_num) (by norm_num) 21 4 (by norm_num) hpowers
    exact h
  have s1_corner0a : (57278296152222121027/50000000000000000000 : ℝ) ≤ (10262234188013201/10000000000000000 : ℝ) ^ (21/4 : ℝ) := by
    have hpowers : (57278296152222121027/50000000000000000000 : ℝ)^4 ≤ (10262234188013201/10000000000000000 : ℝ)^21 := by
      have hnat : (57278296152222121027 : ℕ)^4*10000000000000000^21 ≤ 10262234188013201^21*50000000000000000000^4 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        57278296152222121027 50000000000000000000 10262234188013201 10000000000000000 4 21 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10262234188013201/10000000000000000 : ℝ)) (X := (57278296152222121027/50000000000000000000 : ℝ)) (by norm_num) 21 4 (by norm_num) hpowers
    exact h
  have s1_corner0b : (32278296152222121027/25000000000000000000 : ℝ) ≤ (10498741819112941/10000000000000000 : ℝ) ^ (21/4 : ℝ) := by
    have hpowers : (32278296152222121027/25000000000000000000 : ℝ)^4 ≤ (10498741819112941/10000000000000000 : ℝ)^21 := by
      have hnat : (32278296152222121027 : ℕ)^4*10000000000000000^21 ≤ 10498741819112941^21*25000000000000000000^4 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        32278296152222121027 25000000000000000000 10498741819112941 10000000000000000 4 21 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10498741819112941/10000000000000000 : ℝ)) (X := (32278296152222121027/25000000000000000000 : ℝ)) (by norm_num) 21 4 (by norm_num) hpowers
    exact h
  have major_s1_0 : P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0))+(262234188013201/6927600000000000 : ℝ)*((1 : ℝ)*(X 1 1+X 2 1))+(11825381554987/346380000000000 : ℝ)*((1 : ℝ)*(X 1 2+X 2 2)) := by
    have hh := chart_majorant (a := (21/4 : ℝ)) (rho := (17319/25000 : ℝ)) (alpha := (262234188013201/6927600000000000 : ℝ)) (beta := (11825381554987/346380000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s1_pow0,s1_corner0a]) (by linarith only [s1_pow0,s1_corner0b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, true]] hX 0 (by
        change ((1 : ℝ)*pair X 0 1) ≤ (17319/25000 : ℝ)*((1 : ℝ)*pair X 0 0)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s0_0])
    change lpNorm p (pair X 0) ≤ ((1 : ℝ)*pair X 0 0)+(262234188013201/6927600000000000 : ℝ)*((1 : ℝ)*pair X 0 1)+(11825381554987/346380000000000 : ℝ)*((1 : ℝ)*pair X 0 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s1_pow1 : (8259/12500 : ℝ) ^ (21/4 : ℝ) ≤ (11352503090489519467/100000000000000000000 : ℝ) := by
    have hpowers : (8259/12500 : ℝ)^21 ≤ (11352503090489519467/100000000000000000000 : ℝ)^4 := by
      have hnat : (8259 : ℕ)^21*100000000000000000000^4 ≤ 11352503090489519467^4*12500^21 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        8259 12500 11352503090489519467 100000000000000000000 21 4 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (8259/12500 : ℝ)) (X := (11352503090489519467/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 21 4 (by norm_num) hpowers
    exact h
  have s1_corner1a : (111352503090489519467/100000000000000000000 : ℝ) ≤ (5103466159729843/5000000000000000 : ℝ) ^ (21/4 : ℝ) := by
    have hpowers : (111352503090489519467/100000000000000000000 : ℝ)^4 ≤ (5103466159729843/5000000000000000 : ℝ)^21 := by
      have hnat : (111352503090489519467 : ℕ)^4*5000000000000000^21 ≤ 5103466159729843^21*100000000000000000000^4 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        111352503090489519467 100000000000000000000 5103466159729843 5000000000000000 4 21 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5103466159729843/5000000000000000 : ℝ)) (X := (111352503090489519467/100000000000000000000 : ℝ)) (by norm_num) 21 4 (by norm_num) hpowers
    exact h
  have s1_corner1b : (61352503090489519467/50000000000000000000 : ℝ) ≤ (10397433440275769/10000000000000000 : ℝ) ^ (21/4 : ℝ) := by
    have hpowers : (61352503090489519467/50000000000000000000 : ℝ)^4 ≤ (10397433440275769/10000000000000000 : ℝ)^21 := by
      have hnat : (61352503090489519467 : ℕ)^4*10000000000000000^21 ≤ 10397433440275769^21*50000000000000000000^4 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        61352503090489519467 50000000000000000000 10397433440275769 10000000000000000 4 21 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10397433440275769/10000000000000000 : ℝ)) (X := (61352503090489519467/50000000000000000000 : ℝ)) (by norm_num) 21 4 (by norm_num) hpowers
    exact h
  have major_s1_1 : P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1))+(103466159729843/3303600000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 2 0))+(63500373605361/2202400000000000 : ℝ)*((-1 : ℝ)*(X 0 2+X 2 2)) := by
    have hh := chart_majorant (a := (21/4 : ℝ)) (rho := (8259/12500 : ℝ)) (alpha := (103466159729843/3303600000000000 : ℝ)) (beta := (63500373605361/2202400000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s1_pow1,s1_corner1a]) (by linarith only [s1_pow1,s1_corner1b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, true]] hX 1 (by
        change ((1 : ℝ)*pair X 1 0) ≤ (8259/12500 : ℝ)*((1 : ℝ)*pair X 1 1)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s0_1])
    change lpNorm p (pair X 1) ≤ ((1 : ℝ)*pair X 1 1)+(103466159729843/3303600000000000 : ℝ)*((1 : ℝ)*pair X 1 0)+(63500373605361/2202400000000000 : ℝ)*((-1 : ℝ)*pair X 1 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s1_pow2 : (67249/100000 : ℝ) ^ (21/4 : ℝ) ≤ (6227598646696498587/50000000000000000000 : ℝ) := by
    have hpowers : (67249/100000 : ℝ)^21 ≤ (6227598646696498587/50000000000000000000 : ℝ)^4 := by
      have hnat : (67249 : ℕ)^21*50000000000000000000^4 ≤ 6227598646696498587^4*100000^21 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        67249 100000 6227598646696498587 50000000000000000000 21 4 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (67249/100000 : ℝ)) (X := (6227598646696498587/50000000000000000000 : ℝ)) (by norm_num) (by norm_num) 21 4 (by norm_num) hpowers
    exact h
  have s1_corner2a : (56227598646696498587/50000000000000000000 : ℝ) ≤ (10226108280901077/10000000000000000 : ℝ) ^ (21/4 : ℝ) := by
    have hpowers : (56227598646696498587/50000000000000000000 : ℝ)^4 ≤ (10226108280901077/10000000000000000 : ℝ)^21 := by
      have hnat : (56227598646696498587 : ℕ)^4*10000000000000000^21 ≤ 10226108280901077^21*50000000000000000000^4 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        56227598646696498587 50000000000000000000 10226108280901077 10000000000000000 4 21 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10226108280901077/10000000000000000 : ℝ)) (X := (56227598646696498587/50000000000000000000 : ℝ)) (by norm_num) 21 4 (by norm_num) hpowers
    exact h
  have s1_corner2b : (31227598646696498587/25000000000000000000 : ℝ) ≤ (10432772318398967/10000000000000000 : ℝ) ^ (21/4 : ℝ) := by
    have hpowers : (31227598646696498587/25000000000000000000 : ℝ)^4 ≤ (10432772318398967/10000000000000000 : ℝ)^21 := by
      have hnat : (31227598646696498587 : ℕ)^4*10000000000000000^21 ≤ 10432772318398967^21*25000000000000000000^4 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        31227598646696498587 25000000000000000000 10432772318398967 10000000000000000 4 21 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10432772318398967/10000000000000000 : ℝ)) (X := (31227598646696498587/25000000000000000000 : ℝ)) (by norm_num) 21 4 (by norm_num) hpowers
    exact h
  have major_s1_2 : P 2 ≤ ((1 : ℝ)*(X 0 2+X 1 2))+(226108280901077/6724900000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 1 0))+(2952343392827/96070000000000 : ℝ)*((1 : ℝ)*(X 0 1+X 1 1)) := by
    have hh := chart_majorant (a := (21/4 : ℝ)) (rho := (67249/100000 : ℝ)) (alpha := (226108280901077/6724900000000000 : ℝ)) (beta := (2952343392827/96070000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s1_pow2,s1_corner2a]) (by linarith only [s1_pow2,s1_corner2b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, true]] hX 2 (by
        change ((1 : ℝ)*pair X 2 0) ≤ (67249/100000 : ℝ)*((1 : ℝ)*pair X 2 2)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s0_2])
    change lpNorm p (pair X 2) ≤ ((1 : ℝ)*pair X 2 2)+(226108280901077/6724900000000000 : ℝ)*((1 : ℝ)*pair X 2 0)+(2952343392827/96070000000000 : ℝ)*((1 : ℝ)*pair X 2 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have sp_s1_0 : ((-67175191/400000000 : ℝ)*X 0 0+(5586392097/10000000000 : ℝ)*X 0 1+(4761439989/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c324055_s1_s1_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_1 : ((4750696233/10000000000 : ℝ)*X 1 0+(-400154449/5000000000 : ℝ)*X 1 1+(1241327119/2000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c324055_s1_s1_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_2 : ((4735406899/10000000000 : ℝ)*X 2 0+(5633670763/10000000000 : ℝ)*X 2 1+(-824955923/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c324055_s1_s1_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_6 : ((6304194527/10000000000 : ℝ)*X 0 0+(3750542163/10000000000 : ℝ)*X 0 1+(122837009/625000000 : ℝ)*X 0 2+(6304194527/10000000000 : ℝ)*X 1 0+(3750542163/10000000000 : ℝ)*X 1 1+(122837009/625000000 : ℝ)*X 1 2+(6304194527/10000000000 : ℝ)*X 2 0+(3750542163/10000000000 : ℝ)*X 2 1+(122837009/625000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c324055_s1_s1_6 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_7 : ((-168668853/1250000000 : ℝ)*X 0 0+(4992073259/10000000000 : ℝ)*X 0 1+(175207983/312500000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c324055_s1_s1_7 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_8 : ((7457799/16000000 : ℝ)*X 1 0+(-51825849/2500000000 : ℝ)*X 1 1+(661508443/1000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c324055_s1_s1_8 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_9 : ((116143103/250000000 : ℝ)*X 2 0+(627318311/1000000000 : ℝ)*X 2 1+(-170208247/2000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c324055_s1_s1_9 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_13 : ((528943389/1000000000 : ℝ)*X 0 0+(1408214737/2500000000 : ℝ)*X 0 1+(887115867/10000000000 : ℝ)*X 0 2+(528943389/1000000000 : ℝ)*X 1 0+(1408214737/2500000000 : ℝ)*X 1 1+(887115867/10000000000 : ℝ)*X 1 2+(528943389/1000000000 : ℝ)*X 2 0+(1408214737/2500000000 : ℝ)*X 2 1+(887115867/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c324055_s1_s1_13 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_14 : ((-380643907/5000000000 : ℝ)*X 0 0+(1318775927/2500000000 : ℝ)*X 0 1+(1431839939/2500000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c324055_s1_s1_14 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_15 : ((4390991861/10000000000 : ℝ)*X 1 0+(-64992333/1000000000 : ℝ)*X 1 1+(1657445717/2500000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c324055_s1_s1_15 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_16 : ((1424966771/2500000000 : ℝ)*X 2 0+(332670269/625000000 : ℝ)*X 2 1+(-29213449/400000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c324055_s1_s1_16 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_20 : ((1868201197/2500000000 : ℝ)*X 0 0+(3287389633/10000000000 : ℝ)*X 0 1+(843525033/10000000000 : ℝ)*X 0 2+(1868201197/2500000000 : ℝ)*X 1 0+(3287389633/10000000000 : ℝ)*X 1 1+(843525033/10000000000 : ℝ)*X 1 2+(1868201197/2500000000 : ℝ)*X 2 0+(3287389633/10000000000 : ℝ)*X 2 1+(843525033/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c324055_s1_s1_20 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_21 : ((-207845241/2500000000 : ℝ)*X 0 0+(769963329/1250000000 : ℝ)*X 0 1+(119497769/250000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c324055_s1_s1_21 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_22 : ((225806967/400000000 : ℝ)*X 1 0+(-175136009/10000000000 : ℝ)*X 1 1+(1137010687/2000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c324055_s1_s1_22 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_23 : ((4308642277/10000000000 : ℝ)*X 2 0+(788168809/1250000000 : ℝ)*X 2 1+(-636745129/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c324055_s1_s1_23 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_27 : ((1917839179/2500000000 : ℝ)*X 0 0+(271253987/1250000000 : ℝ)*X 0 1+(372972521/2000000000 : ℝ)*X 0 2+(1917839179/2500000000 : ℝ)*X 1 0+(271253987/1250000000 : ℝ)*X 1 1+(372972521/2000000000 : ℝ)*X 1 2+(1917839179/2500000000 : ℝ)*X 2 0+(271253987/1250000000 : ℝ)*X 2 1+(372972521/2000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c324055_s1_s1_27 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have ratio_s1_0 : (0 : ℝ) ≤ ((18893/50000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(18893/50000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (1956004294357356965582693160387/213758599436200000000000000000000000 : ℝ) := by norm_num
    linear_combination (4825307/1000000000000 : ℝ)*(base19) + (476214187487/1000000000000 : ℝ)*(base49) + (2710183218549/500000000000 : ℝ)*(major_s1_0) + (2710183218549/500000000000 : ℝ)*(major_s1_1) + (2710183218549/500000000000 : ℝ)*(major_s1_2) + (27478447/1000000000000 : ℝ)*(sp_s1_0) + (3721359/1000000000000 : ℝ)*(sp_s1_6) + (8107061479191/1000000000000 : ℝ)*(sp_s1_7) + (8107041897467/1000000000000 : ℝ)*(sp_s1_8) + (8106995366057/1000000000000 : ℝ)*(sp_s1_9) + (2733634109781/1000000000000 : ℝ)*(sp_s1_13) + (22635051/500000000000 : ℝ)*(sp_s1_15) + (1517619/500000000000 : ℝ)*(sp_s1_21) + (96626819/1000000000000 : ℝ)*(sp_s1_23) + (136681891557/50000000000 : ℝ)*(f.failure) + (2026772998219/250000000000 : ℝ)*(f.sum) + (2041340760089573777/37027299400000000000000000000000 : ℝ)*base63 + (24159890259603/96070000000000000000000000 : ℝ)*base65 + (341515122792971/1101200000000000000000000000 : ℝ)*base67 + (978898089530923/3362450000000000000000000000 : ℝ)*base69 + (329234510478119581/11092242200000000000000000000000 : ℝ)*base71 + (1870709744873/7216250000000000000000000 : ℝ)*base73 + (162169341470109/550600000000000000000000000 : ℝ)*base75 + (276214383135003/1154600000000000000000000000 : ℝ)*base77 + (479583399153772663/6357227600000000000000000000000 : ℝ)*base79 + (453/1250000000000000 : ℝ)*base86 + (453/1250000000000000 : ℝ)*base88 + (453/1250000000000000 : ℝ)*base90 + hcertificate_margin
  have ratio_s1_1 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(38349/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(38349/100000 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (200010595117835351635694392553/26719824929525000000000000000000000 : ℝ) := by norm_num
    linear_combination (32553/20000000000 : ℝ)*(base39) + (45439164121/125000000000 : ℝ)*(base49) + (1128663/1000000000000 : ℝ)*(base60) + (2524384942873/500000000000 : ℝ)*(major_s1_0) + (2524384942873/500000000000 : ℝ)*(major_s1_1) + (2524384942873/500000000000 : ℝ)*(major_s1_2) + (1598249/500000000000 : ℝ)*(sp_s1_2) + (3375411/200000000000 : ℝ)*(sp_s1_7) + (4477/80000000 : ℝ)*(sp_s1_8) + (7551288789187/1000000000000 : ℝ)*(sp_s1_14) + (3775624851871/500000000000 : ℝ)*(sp_s1_15) + (471956404359/62500000000 : ℝ)*(sp_s1_16) + (2546197984579/1000000000000 : ℝ)*(sp_s1_20) + (33625509/1000000000000 : ℝ)*(sp_s1_27) + (318278951261/125000000000 : ℝ)*(f.failure) + (3775652833121/500000000000 : ℝ)*(f.sum) + (631383792133077793/111081898200000000000000000000000 : ℝ)*base62 + (26124314233371/48035000000000000000000000 : ℝ)*base64 + (62531677717367/1101200000000000000000000000 : ℝ)*base67 + (580962784757989/3362450000000000000000000000 : ℝ)*base68 + (12068341034195405189/33276726600000000000000000000000 : ℝ)*base70 + (105227622668801/173190000000000000000000000 : ℝ)*base72 + (744633789451981/1651800000000000000000000000 : ℝ)*base74 + (907079339873507/3463800000000000000000000000 : ℝ)*base76 + (2765512349310108007/19071682800000000000000000000000 : ℝ)*base78 + (2781/3125000000000000 : ℝ)*base87 + (2781/3125000000000000 : ℝ)*base89 + (2781/3125000000000000 : ℝ)*base91 + hcertificate_margin
  have ratio_s1_2 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(38023/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(38023/100000 : ℝ)*X 1 2) := by
    have hcertificate_margin : (0 : ℝ) ≤ (426172242849839907822445881891/26719824929525000000000000000000000 : ℝ) := by norm_num
    linear_combination (253209/31250000000 : ℝ)*(base15) + (7420071197/100000000000 : ℝ)*(base40) + (220316975721/500000000000 : ℝ)*(base49) + (817781/200000000000 : ℝ)*(base59) + (5060779849813/1000000000000 : ℝ)*(major_s1_0) + (5060779849813/1000000000000 : ℝ)*(major_s1_1) + (5060779849813/1000000000000 : ℝ)*(major_s1_2) + (878261/1000000000000 : ℝ)*(sp_s1_1) + (98079677/1000000000000 : ℝ)*(sp_s1_9) + (64186271/1000000000000 : ℝ)*(sp_s1_20) + (236539556947/31250000000 : ℝ)*(sp_s1_21) + (1892314210339/250000000000 : ℝ)*(sp_s1_22) + (7569167742627/1000000000000 : ℝ)*(sp_s1_23) + (1276112187243/500000000000 : ℝ)*(sp_s1_27) + (1276144280379/500000000000 : ℝ)*(f.failure) + (236539556947/31250000000 : ℝ)*(f.sum) + (103845781939579754507/222163796400000000000000000000000 : ℝ)*base63 + (58774080546631/48035000000000000000000000 : ℝ)*base65 + (345867063329387/2202400000000000000000000000 : ℝ)*base67 + (3416961931922471/6724900000000000000000000000 : ℝ)*base69 + (72606920550684275011/66553453200000000000000000000000 : ℝ)*base71 + (95365529754233/346380000000000000000000000 : ℝ)*base72 + (3388757452679879/3303600000000000000000000000 : ℝ)*base75 + (8318629062431533/6927600000000000000000000000 : ℝ)*base77 + (31597275812756164267/38143365600000000000000000000000 : ℝ)*base78 + (1/1000000000000 : ℝ)*base83 + (4909/12500000000000000 : ℝ)*base87 + (4909/12500000000000000 : ℝ)*base89 + (4909/12500000000000000 : ℝ)*base91 + (1/1000000000000 : ℝ)*base92 + hcertificate_margin
  exact ⟨ratio_s1_0,ratio_s1_1,ratio_s1_2⟩

end HlawkaSchatten.DiagonalCutoff4

theorem solution (p : ℝ) (hpa : (21/4 : ℝ) ≤ p) (hpb : p ≤ (85/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (49571/25000 : ℝ) (83049/50000 : ℝ) (81117/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, true]])
    (hprev0 : (0 : ℝ) ≤ ((17319/25000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(17319/25000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(8259/12500 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(8259/12500 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(67249/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(67249/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((18893/50000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(18893/50000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(38349/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(38349/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(38023/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(38023/100000 : ℝ)*X 1 2) := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c324055_s1 p hpa hpb X hX hprev0

#print axioms solution
