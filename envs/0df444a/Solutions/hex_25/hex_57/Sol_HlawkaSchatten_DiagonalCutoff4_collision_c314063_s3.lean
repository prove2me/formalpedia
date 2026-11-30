-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c314063_s3
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-29T00:48:28.877571+00:00
-- url     : https://prove2.me/submissions/6a25fbd5-b55a-45ae-a643-db08429df98a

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
theorem collision_support_c314063_s3_s3_0 (p : ℝ) (hpa : (37/8 : ℝ) ≤ p) (hpb : p ≤ (75/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-782014453/5000000000 : ℝ)*x 0 + (2676634503/5000000000 : ℝ)*x 1 + (5368842043/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (782014453/5000000000 : ℝ)^75 ≤ (9456597048779/100000000000000 : ℝ)^59 := by
    have hnat : (782014453 : ℕ)^75*100000000000000^59 ≤ 9456597048779^59*5000000000^75 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      782014453 5000000000 9456597048779 100000000000000 75 59 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2676634503/5000000000 : ℝ)^75 ≤ (22594058182139/50000000000000 : ℝ)^59 := by
    have hnat : (2676634503 : ℕ)^75*50000000000000^59 ≤ 22594058182139^59*5000000000^75 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2676634503 5000000000 22594058182139 50000000000000 75 59 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5368842043/10000000000 : ℝ)^75 ≤ (22677643287707/50000000000000 : ℝ)^59 := by
    have hnat : (5368842043 : ℕ)^75*50000000000000^59 ≤ 22677643287707^59*10000000000^75 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5368842043 10000000000 22677643287707 50000000000000 75 59 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (75/16 : ℝ)) 75 59 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-782014453/5000000000 : ℝ), (2676634503/5000000000 : ℝ), (5368842043/10000000000 : ℝ)] ![(9456597048779/100000000000000 : ℝ), (22594058182139/50000000000000 : ℝ), (22677643287707/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-782014453/5000000000 : ℝ)|^75 ≤ (9456597048779/100000000000000 : ℝ)^59
        have hw : |(-782014453/5000000000 : ℝ)|=(782014453/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2676634503/5000000000 : ℝ)|^75 ≤ (22594058182139/50000000000000 : ℝ)^59
        have hw : |(2676634503/5000000000 : ℝ)|=(2676634503/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5368842043/10000000000 : ℝ)|^75 ≤ (22677643287707/50000000000000 : ℝ)^59
        have hw : |(5368842043/10000000000 : ℝ)|=(5368842043/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c314063_s3_s3_1 (p : ℝ) (hpa : (37/8 : ℝ) ≤ p) (hpb : p ≤ (75/16 : ℝ)) (x : Fin 3 → ℝ) :
    (1070786373/2000000000 : ℝ)*x 0 + (-784679927/5000000000 : ℝ)*x 1 + (5364361963/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1070786373/2000000000 : ℝ)^75 ≤ (22597614600761/50000000000000 : ℝ)^59 := by
    have hnat : (1070786373 : ℕ)^75*50000000000000^59 ≤ 22597614600761^59*2000000000^75 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1070786373 2000000000 22597614600761 50000000000000 75 59 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (784679927/5000000000 : ℝ)^75 ≤ (9497589539811/100000000000000 : ℝ)^59 := by
    have hnat : (784679927 : ℕ)^75*100000000000000^59 ≤ 9497589539811^59*5000000000^75 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      784679927 5000000000 9497589539811 100000000000000 75 59 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5364361963/10000000000 : ℝ)^75 ≤ (22653590624953/50000000000000 : ℝ)^59 := by
    have hnat : (5364361963 : ℕ)^75*50000000000000^59 ≤ 22653590624953^59*10000000000^75 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5364361963 10000000000 22653590624953 50000000000000 75 59 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (75/16 : ℝ)) 75 59 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1070786373/2000000000 : ℝ), (-784679927/5000000000 : ℝ), (5364361963/10000000000 : ℝ)] ![(22597614600761/50000000000000 : ℝ), (9497589539811/100000000000000 : ℝ), (22653590624953/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1070786373/2000000000 : ℝ)|^75 ≤ (22597614600761/50000000000000 : ℝ)^59
        have hw : |(1070786373/2000000000 : ℝ)|=(1070786373/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-784679927/5000000000 : ℝ)|^75 ≤ (9497589539811/100000000000000 : ℝ)^59
        have hw : |(-784679927/5000000000 : ℝ)|=(784679927/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5364361963/10000000000 : ℝ)|^75 ≤ (22653590624953/50000000000000 : ℝ)^59
        have hw : |(5364361963/10000000000 : ℝ)|=(5364361963/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c314063_s3_s3_2 (p : ℝ) (hpa : (37/8 : ℝ) ≤ p) (hpb : p ≤ (75/16 : ℝ)) (x : Fin 3 → ℝ) :
    (5366111121/10000000000 : ℝ)*x 0 + (2681186093/5000000000 : ℝ)*x 1 + (-388781389/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5366111121/10000000000 : ℝ)^75 ≤ (45325961720103/100000000000000 : ℝ)^59 := by
    have hnat : (5366111121 : ℕ)^75*100000000000000^59 ≤ 45325961720103^59*10000000000^75 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5366111121 10000000000 45325961720103 100000000000000 75 59 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2681186093/5000000000 : ℝ)^75 ≤ (45285819305413/100000000000000 : ℝ)^59 := by
    have hnat : (2681186093 : ℕ)^75*100000000000000^59 ≤ 45285819305413^59*5000000000^75 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2681186093 5000000000 45285819305413 100000000000000 75 59 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (388781389/2500000000 : ℝ)^75 ≤ (4694109477363/50000000000000 : ℝ)^59 := by
    have hnat : (388781389 : ℕ)^75*50000000000000^59 ≤ 4694109477363^59*2500000000^75 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      388781389 2500000000 4694109477363 50000000000000 75 59 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (75/16 : ℝ)) 75 59 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5366111121/10000000000 : ℝ), (2681186093/5000000000 : ℝ), (-388781389/2500000000 : ℝ)] ![(45325961720103/100000000000000 : ℝ), (45285819305413/100000000000000 : ℝ), (4694109477363/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5366111121/10000000000 : ℝ)|^75 ≤ (45325961720103/100000000000000 : ℝ)^59
        have hw : |(5366111121/10000000000 : ℝ)|=(5366111121/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2681186093/5000000000 : ℝ)|^75 ≤ (45285819305413/100000000000000 : ℝ)^59
        have hw : |(2681186093/5000000000 : ℝ)|=(2681186093/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-388781389/2500000000 : ℝ)|^75 ≤ (4694109477363/50000000000000 : ℝ)^59
        have hw : |(-388781389/2500000000 : ℝ)|=(388781389/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c314063_s3_s3_6 (p : ℝ) (hpa : (37/8 : ℝ) ≤ p) (hpb : p ≤ (75/16 : ℝ)) (x : Fin 3 → ℝ) :
    (2108980431/5000000000 : ℝ)*x 0 + (4215669567/10000000000 : ℝ)*x 1 + (4207496751/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2108980431/5000000000 : ℝ)^75 ≤ (33376088581771/100000000000000 : ℝ)^59 := by
    have hnat : (2108980431 : ℕ)^75*100000000000000^59 ≤ 33376088581771^59*5000000000^75 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2108980431 5000000000 33376088581771 100000000000000 75 59 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4215669567/10000000000 : ℝ)^75 ≤ (4169130351901/12500000000000 : ℝ)^59 := by
    have hnat : (4215669567 : ℕ)^75*12500000000000^59 ≤ 4169130351901^59*10000000000^75 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4215669567 10000000000 4169130351901 12500000000000 75 59 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4207496751/10000000000 : ℝ)^75 ≤ (6654173717197/20000000000000 : ℝ)^59 := by
    have hnat : (4207496751 : ℕ)^75*20000000000000^59 ≤ 6654173717197^59*10000000000^75 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4207496751 10000000000 6654173717197 20000000000000 75 59 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (75/16 : ℝ)) 75 59 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2108980431/5000000000 : ℝ), (4215669567/10000000000 : ℝ), (4207496751/10000000000 : ℝ)] ![(33376088581771/100000000000000 : ℝ), (4169130351901/12500000000000 : ℝ), (6654173717197/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2108980431/5000000000 : ℝ)|^75 ≤ (33376088581771/100000000000000 : ℝ)^59
        have hw : |(2108980431/5000000000 : ℝ)|=(2108980431/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4215669567/10000000000 : ℝ)|^75 ≤ (4169130351901/12500000000000 : ℝ)^59
        have hw : |(4215669567/10000000000 : ℝ)|=(4215669567/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4207496751/10000000000 : ℝ)|^75 ≤ (6654173717197/20000000000000 : ℝ)^59
        have hw : |(4207496751/10000000000 : ℝ)|=(4207496751/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c314063_s3_s3_7 (p : ℝ) (hpa : (37/8 : ℝ) ≤ p) (hpb : p ≤ (75/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-184290647/1250000000 : ℝ)*x 0 + (4657761927/10000000000 : ℝ)*x 1 + (6101705763/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (184290647/1250000000 : ℝ)^75 ≤ (4386287128403/50000000000000 : ℝ)^59 := by
    have hnat : (184290647 : ℕ)^75*50000000000000^59 ≤ 4386287128403^59*1250000000^75 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      184290647 1250000000 4386287128403 50000000000000 75 59 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4657761927/10000000000 : ℝ)^75 ≤ (37860946426591/100000000000000 : ℝ)^59 := by
    have hnat : (4657761927 : ℕ)^75*100000000000000^59 ≤ 37860946426591^59*10000000000^75 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4657761927 10000000000 37860946426591 100000000000000 75 59 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (6101705763/10000000000 : ℝ)^75 ≤ (53366479298071/100000000000000 : ℝ)^59 := by
    have hnat : (6101705763 : ℕ)^75*100000000000000^59 ≤ 53366479298071^59*10000000000^75 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6101705763 10000000000 53366479298071 100000000000000 75 59 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (75/16 : ℝ)) 75 59 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-184290647/1250000000 : ℝ), (4657761927/10000000000 : ℝ), (6101705763/10000000000 : ℝ)] ![(4386287128403/50000000000000 : ℝ), (37860946426591/100000000000000 : ℝ), (53366479298071/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-184290647/1250000000 : ℝ)|^75 ≤ (4386287128403/50000000000000 : ℝ)^59
        have hw : |(-184290647/1250000000 : ℝ)|=(184290647/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4657761927/10000000000 : ℝ)|^75 ≤ (37860946426591/100000000000000 : ℝ)^59
        have hw : |(4657761927/10000000000 : ℝ)|=(4657761927/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(6101705763/10000000000 : ℝ)|^75 ≤ (53366479298071/100000000000000 : ℝ)^59
        have hw : |(6101705763/10000000000 : ℝ)|=(6101705763/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c314063_s3_s3_8 (p : ℝ) (hpa : (37/8 : ℝ) ≤ p) (hpb : p ≤ (75/16 : ℝ)) (x : Fin 3 → ℝ) :
    (1264640673/2500000000 : ℝ)*x 0 + (-111546477/1250000000 : ℝ)*x 1 + (3048598011/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1264640673/2500000000 : ℝ)^75 ≤ (42049739468163/100000000000000 : ℝ)^59 := by
    have hnat : (1264640673 : ℕ)^75*100000000000000^59 ≤ 42049739468163^59*2500000000^75 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1264640673 2500000000 42049739468163 100000000000000 75 59 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (111546477/1250000000 : ℝ)^75 ≤ (4633915483381/100000000000000 : ℝ)^59 := by
    have hnat : (111546477 : ℕ)^75*100000000000000^59 ≤ 4633915483381^59*1250000000^75 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      111546477 1250000000 4633915483381 100000000000000 75 59 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3048598011/5000000000 : ℝ)^75 ≤ (10663269007589/20000000000000 : ℝ)^59 := by
    have hnat : (3048598011 : ℕ)^75*20000000000000^59 ≤ 10663269007589^59*5000000000^75 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3048598011 5000000000 10663269007589 20000000000000 75 59 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (75/16 : ℝ)) 75 59 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1264640673/2500000000 : ℝ), (-111546477/1250000000 : ℝ), (3048598011/5000000000 : ℝ)] ![(42049739468163/100000000000000 : ℝ), (4633915483381/100000000000000 : ℝ), (10663269007589/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1264640673/2500000000 : ℝ)|^75 ≤ (42049739468163/100000000000000 : ℝ)^59
        have hw : |(1264640673/2500000000 : ℝ)|=(1264640673/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-111546477/1250000000 : ℝ)|^75 ≤ (4633915483381/100000000000000 : ℝ)^59
        have hw : |(-111546477/1250000000 : ℝ)|=(111546477/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(3048598011/5000000000 : ℝ)|^75 ≤ (10663269007589/20000000000000 : ℝ)^59
        have hw : |(3048598011/5000000000 : ℝ)|=(3048598011/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c314063_s3_s3_9 (p : ℝ) (hpa : (37/8 : ℝ) ≤ p) (hpb : p ≤ (75/16 : ℝ)) (x : Fin 3 → ℝ) :
    (2432316693/5000000000 : ℝ)*x 0 + (6293113763/10000000000 : ℝ)*x 1 + (-217440833/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2432316693/5000000000 : ℝ)^75 ≤ (40011271321341/100000000000000 : ℝ)^59 := by
    have hnat : (2432316693 : ℕ)^75*100000000000000^59 ≤ 40011271321341^59*5000000000^75 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2432316693 5000000000 40011271321341 100000000000000 75 59 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (6293113763/10000000000 : ℝ)^75 ≤ (3468971032903/6250000000000 : ℝ)^59 := by
    have hnat : (6293113763 : ℕ)^75*6250000000000^59 ≤ 3468971032903^59*10000000000^75 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6293113763 10000000000 3468971032903 6250000000000 75 59 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (217440833/2500000000 : ℝ)^75 ≤ (2242596069399/50000000000000 : ℝ)^59 := by
    have hnat : (217440833 : ℕ)^75*50000000000000^59 ≤ 2242596069399^59*2500000000^75 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      217440833 2500000000 2242596069399 50000000000000 75 59 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (75/16 : ℝ)) 75 59 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2432316693/5000000000 : ℝ), (6293113763/10000000000 : ℝ), (-217440833/2500000000 : ℝ)] ![(40011271321341/100000000000000 : ℝ), (3468971032903/6250000000000 : ℝ), (2242596069399/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2432316693/5000000000 : ℝ)|^75 ≤ (40011271321341/100000000000000 : ℝ)^59
        have hw : |(2432316693/5000000000 : ℝ)|=(2432316693/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(6293113763/10000000000 : ℝ)|^75 ≤ (3468971032903/6250000000000 : ℝ)^59
        have hw : |(6293113763/10000000000 : ℝ)|=(6293113763/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-217440833/2500000000 : ℝ)|^75 ≤ (2242596069399/50000000000000 : ℝ)^59
        have hw : |(-217440833/2500000000 : ℝ)|=(217440833/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c314063_s3_s3_13 (p : ℝ) (hpa : (37/8 : ℝ) ≤ p) (hpb : p ≤ (75/16 : ℝ)) (x : Fin 3 → ℝ) :
    (4476162759/10000000000 : ℝ)*x 0 + (21999737/40000000 : ℝ)*x 1 + (1254109881/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4476162759/10000000000 : ℝ)^75 ≤ (7198902151927/20000000000000 : ℝ)^59 := by
    have hnat : (4476162759 : ℕ)^75*20000000000000^59 ≤ 7198902151927^59*10000000000^75 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4476162759 10000000000 7198902151927 20000000000000 75 59 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (21999737/40000000 : ℝ)^75 ≤ (11691923908433/25000000000000 : ℝ)^59 := by
    have hnat : (21999737 : ℕ)^75*25000000000000^59 ≤ 11691923908433^59*40000000^75 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      21999737 40000000 11691923908433 25000000000000 75 59 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1254109881/5000000000 : ℝ)^75 ≤ (17237793596489/100000000000000 : ℝ)^59 := by
    have hnat : (1254109881 : ℕ)^75*100000000000000^59 ≤ 17237793596489^59*5000000000^75 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1254109881 5000000000 17237793596489 100000000000000 75 59 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (75/16 : ℝ)) 75 59 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4476162759/10000000000 : ℝ), (21999737/40000000 : ℝ), (1254109881/5000000000 : ℝ)] ![(7198902151927/20000000000000 : ℝ), (11691923908433/25000000000000 : ℝ), (17237793596489/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4476162759/10000000000 : ℝ)|^75 ≤ (7198902151927/20000000000000 : ℝ)^59
        have hw : |(4476162759/10000000000 : ℝ)|=(4476162759/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(21999737/40000000 : ℝ)|^75 ≤ (11691923908433/25000000000000 : ℝ)^59
        have hw : |(21999737/40000000 : ℝ)|=(21999737/40000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1254109881/5000000000 : ℝ)|^75 ≤ (17237793596489/100000000000000 : ℝ)^59
        have hw : |(1254109881/5000000000 : ℝ)|=(1254109881/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c314063_s3_s3_14 (p : ℝ) (hpa : (37/8 : ℝ) ≤ p) (hpb : p ≤ (75/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-222452631/2500000000 : ℝ)*x 0 + (5066629819/10000000000 : ℝ)*x 1 + (3045522591/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (222452631/2500000000 : ℝ)^75 ≤ (2308507455021/50000000000000 : ℝ)^59 := by
    have hnat : (222452631 : ℕ)^75*50000000000000^59 ≤ 2308507455021^59*2500000000^75 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      222452631 2500000000 2308507455021 50000000000000 75 59 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5066629819/10000000000 : ℝ)^75 ≤ (42135001991701/100000000000000 : ℝ)^59 := by
    have hnat : (5066629819 : ℕ)^75*100000000000000^59 ≤ 42135001991701^59*10000000000^75 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5066629819 10000000000 42135001991701 100000000000000 75 59 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3045522591/5000000000 : ℝ)^75 ≤ (5324798308361/10000000000000 : ℝ)^59 := by
    have hnat : (3045522591 : ℕ)^75*10000000000000^59 ≤ 5324798308361^59*5000000000^75 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3045522591 5000000000 5324798308361 10000000000000 75 59 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (75/16 : ℝ)) 75 59 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-222452631/2500000000 : ℝ), (5066629819/10000000000 : ℝ), (3045522591/5000000000 : ℝ)] ![(2308507455021/50000000000000 : ℝ), (42135001991701/100000000000000 : ℝ), (5324798308361/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-222452631/2500000000 : ℝ)|^75 ≤ (2308507455021/50000000000000 : ℝ)^59
        have hw : |(-222452631/2500000000 : ℝ)|=(222452631/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5066629819/10000000000 : ℝ)|^75 ≤ (42135001991701/100000000000000 : ℝ)^59
        have hw : |(5066629819/10000000000 : ℝ)|=(5066629819/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(3045522591/5000000000 : ℝ)|^75 ≤ (5324798308361/10000000000000 : ℝ)^59
        have hw : |(3045522591/5000000000 : ℝ)|=(3045522591/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c314063_s3_s3_15 (p : ℝ) (hpa : (37/8 : ℝ) ≤ p) (hpb : p ≤ (75/16 : ℝ)) (x : Fin 3 → ℝ) :
    (935214771/2000000000 : ℝ)*x 0 + (-1471589829/10000000000 : ℝ)*x 1 + (3043266579/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (935214771/2000000000 : ℝ)^75 ≤ (7610052608777/20000000000000 : ℝ)^59 := by
    have hnat : (935214771 : ℕ)^75*20000000000000^59 ≤ 7610052608777^59*2000000000^75 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      935214771 2000000000 7610052608777 20000000000000 75 59 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1471589829/10000000000 : ℝ)^75 ≤ (8751889704153/100000000000000 : ℝ)^59 := by
    have hnat : (1471589829 : ℕ)^75*100000000000000^59 ≤ 8751889704153^59*10000000000^75 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1471589829 10000000000 8751889704153 100000000000000 75 59 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3043266579/5000000000 : ℝ)^75 ≤ (5319784723591/10000000000000 : ℝ)^59 := by
    have hnat : (3043266579 : ℕ)^75*10000000000000^59 ≤ 5319784723591^59*5000000000^75 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3043266579 5000000000 5319784723591 10000000000000 75 59 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (75/16 : ℝ)) 75 59 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(935214771/2000000000 : ℝ), (-1471589829/10000000000 : ℝ), (3043266579/5000000000 : ℝ)] ![(7610052608777/20000000000000 : ℝ), (8751889704153/100000000000000 : ℝ), (5319784723591/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(935214771/2000000000 : ℝ)|^75 ≤ (7610052608777/20000000000000 : ℝ)^59
        have hw : |(935214771/2000000000 : ℝ)|=(935214771/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1471589829/10000000000 : ℝ)|^75 ≤ (8751889704153/100000000000000 : ℝ)^59
        have hw : |(-1471589829/10000000000 : ℝ)|=(1471589829/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(3043266579/5000000000 : ℝ)|^75 ≤ (5319784723591/10000000000000 : ℝ)^59
        have hw : |(3043266579/5000000000 : ℝ)|=(3043266579/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c314063_s3_s3_16 (p : ℝ) (hpa : (37/8 : ℝ) ≤ p) (hpb : p ≤ (75/16 : ℝ)) (x : Fin 3 → ℝ) :
    (761018233/1250000000 : ℝ)*x 0 + (5075522223/10000000000 : ℝ)*x 1 + (-220106503/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (761018233/1250000000 : ℝ)^75 ≤ (53215765837813/100000000000000 : ℝ)^59 := by
    have hnat : (761018233 : ℕ)^75*100000000000000^59 ≤ 53215765837813^59*1250000000^75 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      761018233 1250000000 53215765837813 100000000000000 75 59 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5075522223/10000000000 : ℝ)^75 ≤ (21114514820367/50000000000000 : ℝ)^59 := by
    have hnat : (5075522223 : ℕ)^75*50000000000000^59 ≤ 21114514820367^59*10000000000^75 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5075522223 10000000000 21114514820367 50000000000000 75 59 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (220106503/2500000000 : ℝ)^75 ≤ (2277602253509/50000000000000 : ℝ)^59 := by
    have hnat : (220106503 : ℕ)^75*50000000000000^59 ≤ 2277602253509^59*2500000000^75 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      220106503 2500000000 2277602253509 50000000000000 75 59 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (75/16 : ℝ)) 75 59 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(761018233/1250000000 : ℝ), (5075522223/10000000000 : ℝ), (-220106503/2500000000 : ℝ)] ![(53215765837813/100000000000000 : ℝ), (21114514820367/50000000000000 : ℝ), (2277602253509/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(761018233/1250000000 : ℝ)|^75 ≤ (53215765837813/100000000000000 : ℝ)^59
        have hw : |(761018233/1250000000 : ℝ)|=(761018233/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5075522223/10000000000 : ℝ)|^75 ≤ (21114514820367/50000000000000 : ℝ)^59
        have hw : |(5075522223/10000000000 : ℝ)|=(5075522223/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-220106503/2500000000 : ℝ)|^75 ≤ (2277602253509/50000000000000 : ℝ)^59
        have hw : |(-220106503/2500000000 : ℝ)|=(220106503/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c314063_s3_s3_20 (p : ℝ) (hpa : (37/8 : ℝ) ≤ p) (hpb : p ≤ (75/16 : ℝ)) (x : Fin 3 → ℝ) :
    (5961880409/10000000000 : ℝ)*x 0 + (1975676381/5000000000 : ℝ)*x 1 + (2534252121/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5961880409/10000000000 : ℝ)^75 ≤ (10363351809947/20000000000000 : ℝ)^59 := by
    have hnat : (5961880409 : ℕ)^75*20000000000000^59 ≤ 10363351809947^59*10000000000^75 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5961880409 10000000000 10363351809947 20000000000000 75 59 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1975676381/5000000000 : ℝ)^75 ≤ (6143540548649/20000000000000 : ℝ)^59 := by
    have hnat : (1975676381 : ℕ)^75*20000000000000^59 ≤ 6143540548649^59*5000000000^75 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1975676381 5000000000 6143540548649 20000000000000 75 59 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2534252121/10000000000 : ℝ)^75 ≤ (2183192274497/12500000000000 : ℝ)^59 := by
    have hnat : (2534252121 : ℕ)^75*12500000000000^59 ≤ 2183192274497^59*10000000000^75 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2534252121 10000000000 2183192274497 12500000000000 75 59 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (75/16 : ℝ)) 75 59 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5961880409/10000000000 : ℝ), (1975676381/5000000000 : ℝ), (2534252121/10000000000 : ℝ)] ![(10363351809947/20000000000000 : ℝ), (6143540548649/20000000000000 : ℝ), (2183192274497/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5961880409/10000000000 : ℝ)|^75 ≤ (10363351809947/20000000000000 : ℝ)^59
        have hw : |(5961880409/10000000000 : ℝ)|=(5961880409/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1975676381/5000000000 : ℝ)|^75 ≤ (6143540548649/20000000000000 : ℝ)^59
        have hw : |(1975676381/5000000000 : ℝ)|=(1975676381/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2534252121/10000000000 : ℝ)|^75 ≤ (2183192274497/12500000000000 : ℝ)^59
        have hw : |(2534252121/10000000000 : ℝ)|=(2534252121/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c314063_s3_s3_21 (p : ℝ) (hpa : (37/8 : ℝ) ≤ p) (hpb : p ≤ (75/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-835608777/10000000000 : ℝ)*x 0 + (5788258833/10000000000 : ℝ)*x 1 + (2706561131/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (835608777/10000000000 : ℝ)^75 ≤ (852500843403/20000000000000 : ℝ)^59 := by
    have hnat : (835608777 : ℕ)^75*20000000000000^59 ≤ 852500843403^59*10000000000^75 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      835608777 10000000000 852500843403 20000000000000 75 59 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5788258833/10000000000 : ℝ)^75 ≤ (9981232240079/20000000000000 : ℝ)^59 := by
    have hnat : (5788258833 : ℕ)^75*20000000000000^59 ≤ 9981232240079^59*10000000000^75 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5788258833 10000000000 9981232240079 20000000000000 75 59 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2706561131/5000000000 : ℝ)^75 ≤ (9166266914413/20000000000000 : ℝ)^59 := by
    have hnat : (2706561131 : ℕ)^75*20000000000000^59 ≤ 9166266914413^59*5000000000^75 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2706561131 5000000000 9166266914413 20000000000000 75 59 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (75/16 : ℝ)) 75 59 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-835608777/10000000000 : ℝ), (5788258833/10000000000 : ℝ), (2706561131/5000000000 : ℝ)] ![(852500843403/20000000000000 : ℝ), (9981232240079/20000000000000 : ℝ), (9166266914413/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-835608777/10000000000 : ℝ)|^75 ≤ (852500843403/20000000000000 : ℝ)^59
        have hw : |(-835608777/10000000000 : ℝ)|=(835608777/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5788258833/10000000000 : ℝ)|^75 ≤ (9981232240079/20000000000000 : ℝ)^59
        have hw : |(5788258833/10000000000 : ℝ)|=(5788258833/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2706561131/5000000000 : ℝ)|^75 ≤ (9166266914413/20000000000000 : ℝ)^59
        have hw : |(2706561131/5000000000 : ℝ)|=(2706561131/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c314063_s3_s3_22 (p : ℝ) (hpa : (37/8 : ℝ) ≤ p) (hpb : p ≤ (75/16 : ℝ)) (x : Fin 3 → ℝ) :
    (3064906783/5000000000 : ℝ)*x 0 + (-166752593/2000000000 : ℝ)*x 1 + (5060506879/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (3064906783/5000000000 : ℝ)^75 ≤ (26839588368431/50000000000000 : ℝ)^59 := by
    have hnat : (3064906783 : ℕ)^75*50000000000000^59 ≤ 26839588368431^59*5000000000^75 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3064906783 5000000000 26839588368431 50000000000000 75 59 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (166752593/2000000000 : ℝ)^75 ≤ (2125269392587/50000000000000 : ℝ)^59 := by
    have hnat : (166752593 : ℕ)^75*50000000000000^59 ≤ 2125269392587^59*2000000000^75 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      166752593 2000000000 2125269392587 50000000000000 75 59 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5060506879/10000000000 : ℝ)^75 ≤ (42070284465489/100000000000000 : ℝ)^59 := by
    have hnat : (5060506879 : ℕ)^75*100000000000000^59 ≤ 42070284465489^59*10000000000^75 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5060506879 10000000000 42070284465489 100000000000000 75 59 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (75/16 : ℝ)) 75 59 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(3064906783/5000000000 : ℝ), (-166752593/2000000000 : ℝ), (5060506879/10000000000 : ℝ)] ![(26839588368431/50000000000000 : ℝ), (2125269392587/50000000000000 : ℝ), (42070284465489/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(3064906783/5000000000 : ℝ)|^75 ≤ (26839588368431/50000000000000 : ℝ)^59
        have hw : |(3064906783/5000000000 : ℝ)|=(3064906783/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-166752593/2000000000 : ℝ)|^75 ≤ (2125269392587/50000000000000 : ℝ)^59
        have hw : |(-166752593/2000000000 : ℝ)|=(166752593/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5060506879/10000000000 : ℝ)|^75 ≤ (42070284465489/100000000000000 : ℝ)^59
        have hw : |(5060506879/10000000000 : ℝ)|=(5060506879/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c314063_s3_s3_23 (p : ℝ) (hpa : (37/8 : ℝ) ≤ p) (hpb : p ≤ (75/16 : ℝ)) (x : Fin 3 → ℝ) :
    (4623071053/10000000000 : ℝ)*x 0 + (1229051251/2000000000 : ℝ)*x 1 + (-1457566219/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4623071053/10000000000 : ℝ)^75 ≤ (37502850762389/100000000000000 : ℝ)^59 := by
    have hnat : (4623071053 : ℕ)^75*100000000000000^59 ≤ 37502850762389^59*10000000000^75 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4623071053 10000000000 37502850762389 100000000000000 75 59 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1229051251/2000000000 : ℝ)^75 ≤ (13462785328409/25000000000000 : ℝ)^59 := by
    have hnat : (1229051251 : ℕ)^75*25000000000000^59 ≤ 13462785328409^59*2000000000^75 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1229051251 2000000000 13462785328409 25000000000000 75 59 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1457566219/10000000000 : ℝ)^75 ≤ (4323003954577/50000000000000 : ℝ)^59 := by
    have hnat : (1457566219 : ℕ)^75*50000000000000^59 ≤ 4323003954577^59*10000000000^75 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1457566219 10000000000 4323003954577 50000000000000 75 59 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (75/16 : ℝ)) 75 59 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4623071053/10000000000 : ℝ), (1229051251/2000000000 : ℝ), (-1457566219/10000000000 : ℝ)] ![(37502850762389/100000000000000 : ℝ), (13462785328409/25000000000000 : ℝ), (4323003954577/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4623071053/10000000000 : ℝ)|^75 ≤ (37502850762389/100000000000000 : ℝ)^59
        have hw : |(4623071053/10000000000 : ℝ)|=(4623071053/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1229051251/2000000000 : ℝ)|^75 ≤ (13462785328409/25000000000000 : ℝ)^59
        have hw : |(1229051251/2000000000 : ℝ)|=(1229051251/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1457566219/10000000000 : ℝ)|^75 ≤ (4323003954577/50000000000000 : ℝ)^59
        have hw : |(-1457566219/10000000000 : ℝ)|=(1457566219/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c314063_s3_s3_27 (p : ℝ) (hpa : (37/8 : ℝ) ≤ p) (hpb : p ≤ (75/16 : ℝ)) (x : Fin 3 → ℝ) :
    (3060943241/5000000000 : ℝ)*x 0 + (3244023737/10000000000 : ℝ)*x 1 + (193338573/625000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (3060943241/5000000000 : ℝ)^75 ≤ (53590949006199/100000000000000 : ℝ)^59 := by
    have hnat : (3060943241 : ℕ)^75*100000000000000^59 ≤ 53590949006199^59*5000000000^75 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3060943241 5000000000 53590949006199 100000000000000 75 59 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3244023737/10000000000 : ℝ)^75 ≤ (5976358598889/25000000000000 : ℝ)^59 := by
    have hnat : (3244023737 : ℕ)^75*25000000000000^59 ≤ 5976358598889^59*10000000000^75 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3244023737 10000000000 5976358598889 25000000000000 75 59 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (193338573/625000000 : ℝ)^75 ≤ (2812952072619/12500000000000 : ℝ)^59 := by
    have hnat : (193338573 : ℕ)^75*12500000000000^59 ≤ 2812952072619^59*625000000^75 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      193338573 625000000 2812952072619 12500000000000 75 59 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (75/16 : ℝ)) 75 59 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(3060943241/5000000000 : ℝ), (3244023737/10000000000 : ℝ), (193338573/625000000 : ℝ)] ![(53590949006199/100000000000000 : ℝ), (5976358598889/25000000000000 : ℝ), (2812952072619/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(3060943241/5000000000 : ℝ)|^75 ≤ (53590949006199/100000000000000 : ℝ)^59
        have hw : |(3060943241/5000000000 : ℝ)|=(3060943241/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3244023737/10000000000 : ℝ)|^75 ≤ (5976358598889/25000000000000 : ℝ)^59
        have hw : |(3244023737/10000000000 : ℝ)|=(3244023737/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(193338573/625000000 : ℝ)|^75 ≤ (2812952072619/12500000000000 : ℝ)^59
        have hw : |(193338573/625000000 : ℝ)|=(193338573/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_c314063_s3 (p : ℝ) (hpa : (37/8 : ℝ) ≤ p) (hpb : p ≤ (75/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (172069/100000 : ℝ) (87867/50000 : ℝ) (15771/20000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, true, true]])
    (hprev2 : (0 : ℝ) ≤ ((44137/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(44137/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(8973/20000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(8973/20000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(10713/25000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(10713/25000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((30461/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(30461/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(30861/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(30861/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(29547/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(29547/100000 : ℝ)*X 1 2) := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : RawLinearData _ _ X N P T := raw_linear_data (by linarith : (1 : ℝ) ≤ p) X hX.raw
  have bounds := raw_linear_data_bounds f (by norm_num)
  have main0 : (15771/20000 : ℝ)*P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.main 0
    change (15771/20000 : ℝ)*P 0 ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order0 : 0 ≤ ((1 : ℝ)*(X 1 2+X 2 2)) ∧ ((1 : ℝ)*(X 1 2+X 2 2)) ≤ ((1 : ℝ)*(X 1 1+X 2 1)) ∧ ((1 : ℝ)*(X 1 1+X 2 1)) ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.ordered 0
    change 0 ≤ ((1 : ℝ)*pair X 0 2) ∧ ((1 : ℝ)*pair X 0 2) ≤ ((1 : ℝ)*pair X 0 1) ∧ ((1 : ℝ)*pair X 0 1) ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main1 : (15771/20000 : ℝ)*P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.main 1
    change (15771/20000 : ℝ)*P 1 ≤ ((1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order1 : 0 ≤ ((1 : ℝ)*(X 0 2+X 2 2)) ∧ ((1 : ℝ)*(X 0 2+X 2 2)) ≤ ((1 : ℝ)*(X 0 0+X 2 0)) ∧ ((1 : ℝ)*(X 0 0+X 2 0)) ≤ ((1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.ordered 1
    change 0 ≤ ((1 : ℝ)*pair X 1 2) ∧ ((1 : ℝ)*pair X 1 2) ≤ ((1 : ℝ)*pair X 1 0) ∧ ((1 : ℝ)*pair X 1 0) ≤ ((1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main2 : (15771/20000 : ℝ)*P 2 ≤ ((1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.main 2
    change (15771/20000 : ℝ)*P 2 ≤ ((1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order2 : 0 ≤ ((1 : ℝ)*(X 0 1+X 1 1)) ∧ ((1 : ℝ)*(X 0 1+X 1 1)) ≤ ((1 : ℝ)*(X 0 0+X 1 0)) ∧ ((1 : ℝ)*(X 0 0+X 1 0)) ≤ ((1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.ordered 2
    change 0 ≤ ((1 : ℝ)*pair X 2 1) ∧ ((1 : ℝ)*pair X 2 1) ≤ ((1 : ℝ)*pair X 2 0) ∧ ((1 : ℝ)*pair X 2 0) ≤ ((1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have base15 : ((1 : ℝ)*X 1 0+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    linarith only [(f.coord 1 0).2]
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
  rcases hprev2 with ⟨ratio_s2_0,ratio_s2_1,ratio_s2_2⟩
  have s3_pow0 : (44137/100000 : ℝ) ^ (37/8 : ℝ) ≤ (569053381500366411/25000000000000000000 : ℝ) := by
    have hpowers : (44137/100000 : ℝ)^37 ≤ (569053381500366411/25000000000000000000 : ℝ)^8 := by
      have hnat : (44137 : ℕ)^37*25000000000000000000^8 ≤ 569053381500366411^8*100000^37 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        44137 100000 569053381500366411 25000000000000000000 37 8 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (44137/100000 : ℝ)) (X := (569053381500366411/25000000000000000000 : ℝ)) (by norm_num) (by norm_num) 37 8 (by norm_num) hpowers
    exact h
  have s3_corner0a : (25569053381500366411/25000000000000000000 : ℝ) ≤ (5024391130307291/5000000000000000 : ℝ) ^ (37/8 : ℝ) := by
    have hpowers : (25569053381500366411/25000000000000000000 : ℝ)^8 ≤ (5024391130307291/5000000000000000 : ℝ)^37 := by
      have hnat : (25569053381500366411 : ℕ)^8*5000000000000000^37 ≤ 5024391130307291^37*25000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        25569053381500366411 25000000000000000000 5024391130307291 5000000000000000 8 37 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5024391130307291/5000000000000000 : ℝ)) (X := (25569053381500366411/25000000000000000000 : ℝ)) (by norm_num) 37 8 (by norm_num) hpowers
    exact h
  have s3_corner0b : (13069053381500366411/12500000000000000000 : ℝ) ≤ (5048360434244819/5000000000000000 : ℝ) ^ (37/8 : ℝ) := by
    have hpowers : (13069053381500366411/12500000000000000000 : ℝ)^8 ≤ (5048360434244819/5000000000000000 : ℝ)^37 := by
      have hnat : (13069053381500366411 : ℕ)^8*5000000000000000^37 ≤ 5048360434244819^37*12500000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        13069053381500366411 12500000000000000000 5048360434244819 5000000000000000 8 37 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5048360434244819/5000000000000000 : ℝ)) (X := (13069053381500366411/12500000000000000000 : ℝ)) (by norm_num) 37 8 (by norm_num) hpowers
    exact h
  have major_s3_0 : P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0))+(24391130307291/2206850000000000 : ℝ)*((1 : ℝ)*(X 1 1+X 2 1))+(2996162992191/275856250000000 : ℝ)*((1 : ℝ)*(X 1 2+X 2 2)) := by
    have hh := chart_majorant (a := (37/8 : ℝ)) (rho := (44137/100000 : ℝ)) (alpha := (24391130307291/2206850000000000 : ℝ)) (beta := (2996162992191/275856250000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s3_pow0,s3_corner0a]) (by linarith only [s3_pow0,s3_corner0b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, true, true]] hX 0 (by
        change ((1 : ℝ)*pair X 0 1) ≤ (44137/100000 : ℝ)*((1 : ℝ)*pair X 0 0)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s2_0])
    change lpNorm p (pair X 0) ≤ ((1 : ℝ)*pair X 0 0)+(24391130307291/2206850000000000 : ℝ)*((1 : ℝ)*pair X 0 1)+(2996162992191/275856250000000 : ℝ)*((1 : ℝ)*pair X 0 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s3_pow1 : (8973/20000 : ℝ) ^ (37/8 : ℝ) ≤ (2455121465395388251/100000000000000000000 : ℝ) := by
    have hpowers : (8973/20000 : ℝ)^37 ≤ (2455121465395388251/100000000000000000000 : ℝ)^8 := by
      have hnat : (8973 : ℕ)^37*100000000000000000000^8 ≤ 2455121465395388251^8*20000^37 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        8973 20000 2455121465395388251 100000000000000000000 37 8 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (8973/20000 : ℝ)) (X := (2455121465395388251/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 37 8 (by norm_num) hpowers
    exact h
  have s3_corner1a : (102455121465395388251/100000000000000000000 : ℝ) ≤ (2513145074336217/2500000000000000 : ℝ) ^ (37/8 : ℝ) := by
    have hpowers : (102455121465395388251/100000000000000000000 : ℝ)^8 ≤ (2513145074336217/2500000000000000 : ℝ)^37 := by
      have hnat : (102455121465395388251 : ℕ)^8*2500000000000000^37 ≤ 2513145074336217^37*100000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        102455121465395388251 100000000000000000000 2513145074336217 2500000000000000 8 37 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2513145074336217/2500000000000000 : ℝ)) (X := (102455121465395388251/100000000000000000000 : ℝ)) (by norm_num) 37 8 (by norm_num) hpowers
    exact h
  have s3_corner1b : (52455121465395388251/50000000000000000000 : ℝ) ≤ (1263022766596319/1250000000000000 : ℝ) ^ (37/8 : ℝ) := by
    have hpowers : (52455121465395388251/50000000000000000000 : ℝ)^8 ≤ (1263022766596319/1250000000000000 : ℝ)^37 := by
      have hnat : (52455121465395388251 : ℕ)^8*1250000000000000^37 ≤ 1263022766596319^37*50000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        52455121465395388251 50000000000000000000 1263022766596319 1250000000000000 8 37 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (1263022766596319/1250000000000000 : ℝ)) (X := (52455121465395388251/50000000000000000000 : ℝ)) (by norm_num) 37 8 (by norm_num) hpowers
    exact h
  have major_s3_1 : P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1))+(13145074336217/1121625000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 2 0))+(12900458856421/1121625000000000 : ℝ)*((1 : ℝ)*(X 0 2+X 2 2)) := by
    have hh := chart_majorant (a := (37/8 : ℝ)) (rho := (8973/20000 : ℝ)) (alpha := (13145074336217/1121625000000000 : ℝ)) (beta := (12900458856421/1121625000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s3_pow1,s3_corner1a]) (by linarith only [s3_pow1,s3_corner1b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, true, true]] hX 1 (by
        change ((1 : ℝ)*pair X 1 0) ≤ (8973/20000 : ℝ)*((1 : ℝ)*pair X 1 1)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s2_1])
    change lpNorm p (pair X 1) ≤ ((1 : ℝ)*pair X 1 1)+(13145074336217/1121625000000000 : ℝ)*((1 : ℝ)*pair X 1 0)+(12900458856421/1121625000000000 : ℝ)*((1 : ℝ)*pair X 1 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s3_pow2 : (10713/25000 : ℝ) ^ (37/8 : ℝ) ≤ (1985483672914334219/100000000000000000000 : ℝ) := by
    have hpowers : (10713/25000 : ℝ)^37 ≤ (1985483672914334219/100000000000000000000 : ℝ)^8 := by
      have hnat : (10713 : ℕ)^37*100000000000000000000^8 ≤ 1985483672914334219^8*25000^37 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        10713 25000 1985483672914334219 100000000000000000000 37 8 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (10713/25000 : ℝ)) (X := (1985483672914334219/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 37 8 (by norm_num) hpowers
    exact h
  have s3_corner2a : (101985483672914334219/100000000000000000000 : ℝ) ≤ (10042599235147123/10000000000000000 : ℝ) ^ (37/8 : ℝ) := by
    have hpowers : (101985483672914334219/100000000000000000000 : ℝ)^8 ≤ (10042599235147123/10000000000000000 : ℝ)^37 := by
      have hnat : (101985483672914334219 : ℕ)^8*10000000000000000^37 ≤ 10042599235147123^37*100000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        101985483672914334219 100000000000000000000 10042599235147123 10000000000000000 8 37 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10042599235147123/10000000000000000 : ℝ)) (X := (101985483672914334219/100000000000000000000 : ℝ)) (by norm_num) 37 8 (by norm_num) hpowers
    exact h
  have s3_corner2b : (51985483672914334219/50000000000000000000 : ℝ) ≤ (2521138332297463/2500000000000000 : ℝ) ^ (37/8 : ℝ) := by
    have hpowers : (51985483672914334219/50000000000000000000 : ℝ)^8 ≤ (2521138332297463/2500000000000000 : ℝ)^37 := by
      have hnat : (51985483672914334219 : ℕ)^8*2500000000000000^37 ≤ 2521138332297463^37*50000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        51985483672914334219 50000000000000000000 2521138332297463 2500000000000000 8 37 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2521138332297463/2500000000000000 : ℝ)) (X := (51985483672914334219/50000000000000000000 : ℝ)) (by norm_num) 37 8 (by norm_num) hpowers
    exact h
  have major_s3_2 : P 2 ≤ ((1 : ℝ)*(X 0 2+X 1 2))+(14199745049041/1428400000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 1 0))+(13984698014243/1428400000000000 : ℝ)*((1 : ℝ)*(X 0 1+X 1 1)) := by
    have hh := chart_majorant (a := (37/8 : ℝ)) (rho := (10713/25000 : ℝ)) (alpha := (14199745049041/1428400000000000 : ℝ)) (beta := (13984698014243/1428400000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s3_pow2,s3_corner2a]) (by linarith only [s3_pow2,s3_corner2b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, true, true]] hX 2 (by
        change ((1 : ℝ)*pair X 2 0) ≤ (10713/25000 : ℝ)*((1 : ℝ)*pair X 2 2)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s2_2])
    change lpNorm p (pair X 2) ≤ ((1 : ℝ)*pair X 2 2)+(14199745049041/1428400000000000 : ℝ)*((1 : ℝ)*pair X 2 0)+(13984698014243/1428400000000000 : ℝ)*((1 : ℝ)*pair X 2 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have sp_s3_0 : ((-782014453/5000000000 : ℝ)*X 0 0+(2676634503/5000000000 : ℝ)*X 0 1+(5368842043/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c314063_s3_s3_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s3_1 : ((1070786373/2000000000 : ℝ)*X 1 0+(-784679927/5000000000 : ℝ)*X 1 1+(5364361963/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c314063_s3_s3_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s3_2 : ((5366111121/10000000000 : ℝ)*X 2 0+(2681186093/5000000000 : ℝ)*X 2 1+(-388781389/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c314063_s3_s3_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s3_6 : ((2108980431/5000000000 : ℝ)*X 0 0+(4215669567/10000000000 : ℝ)*X 0 1+(4207496751/10000000000 : ℝ)*X 0 2+(2108980431/5000000000 : ℝ)*X 1 0+(4215669567/10000000000 : ℝ)*X 1 1+(4207496751/10000000000 : ℝ)*X 1 2+(2108980431/5000000000 : ℝ)*X 2 0+(4215669567/10000000000 : ℝ)*X 2 1+(4207496751/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c314063_s3_s3_6 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s3_7 : ((-184290647/1250000000 : ℝ)*X 0 0+(4657761927/10000000000 : ℝ)*X 0 1+(6101705763/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c314063_s3_s3_7 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s3_8 : ((1264640673/2500000000 : ℝ)*X 1 0+(-111546477/1250000000 : ℝ)*X 1 1+(3048598011/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c314063_s3_s3_8 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s3_9 : ((2432316693/5000000000 : ℝ)*X 2 0+(6293113763/10000000000 : ℝ)*X 2 1+(-217440833/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c314063_s3_s3_9 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s3_13 : ((4476162759/10000000000 : ℝ)*X 0 0+(21999737/40000000 : ℝ)*X 0 1+(1254109881/5000000000 : ℝ)*X 0 2+(4476162759/10000000000 : ℝ)*X 1 0+(21999737/40000000 : ℝ)*X 1 1+(1254109881/5000000000 : ℝ)*X 1 2+(4476162759/10000000000 : ℝ)*X 2 0+(21999737/40000000 : ℝ)*X 2 1+(1254109881/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c314063_s3_s3_13 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s3_14 : ((-222452631/2500000000 : ℝ)*X 0 0+(5066629819/10000000000 : ℝ)*X 0 1+(3045522591/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c314063_s3_s3_14 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s3_15 : ((935214771/2000000000 : ℝ)*X 1 0+(-1471589829/10000000000 : ℝ)*X 1 1+(3043266579/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c314063_s3_s3_15 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s3_16 : ((761018233/1250000000 : ℝ)*X 2 0+(5075522223/10000000000 : ℝ)*X 2 1+(-220106503/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c314063_s3_s3_16 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s3_20 : ((5961880409/10000000000 : ℝ)*X 0 0+(1975676381/5000000000 : ℝ)*X 0 1+(2534252121/10000000000 : ℝ)*X 0 2+(5961880409/10000000000 : ℝ)*X 1 0+(1975676381/5000000000 : ℝ)*X 1 1+(2534252121/10000000000 : ℝ)*X 1 2+(5961880409/10000000000 : ℝ)*X 2 0+(1975676381/5000000000 : ℝ)*X 2 1+(2534252121/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c314063_s3_s3_20 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s3_21 : ((-835608777/10000000000 : ℝ)*X 0 0+(5788258833/10000000000 : ℝ)*X 0 1+(2706561131/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c314063_s3_s3_21 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s3_22 : ((3064906783/5000000000 : ℝ)*X 1 0+(-166752593/2000000000 : ℝ)*X 1 1+(5060506879/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c314063_s3_s3_22 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s3_23 : ((4623071053/10000000000 : ℝ)*X 2 0+(1229051251/2000000000 : ℝ)*X 2 1+(-1457566219/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c314063_s3_s3_23 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s3_27 : ((3060943241/5000000000 : ℝ)*X 0 0+(3244023737/10000000000 : ℝ)*X 0 1+(193338573/625000000 : ℝ)*X 0 2+(3060943241/5000000000 : ℝ)*X 1 0+(3244023737/10000000000 : ℝ)*X 1 1+(193338573/625000000 : ℝ)*X 1 2+(3060943241/5000000000 : ℝ)*X 2 0+(3244023737/10000000000 : ℝ)*X 2 1+(193338573/625000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c314063_s3_s3_27 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have ratio_s3_0 : (0 : ℝ) ≤ ((30461/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(30461/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (255523794837942899118320152001/23571058097850000000000000000000000 : ℝ) := by norm_num
    linear_combination (2160743/1000000000000 : ℝ)*(base50) + (9087562053/62500000000 : ℝ)*(base60) + (248172476483/50000000000 : ℝ)*(major_s3_0) + (248172476483/50000000000 : ℝ)*(major_s3_1) + (248172476483/50000000000 : ℝ)*(major_s3_2) + (2607683/1000000000000 : ℝ)*(sp_s3_0) + (9067409/1000000000000 : ℝ)*(sp_s3_6) + (140845500859/20000000000 : ℝ)*(sp_s3_7) + (1408452061151/200000000000 : ℝ)*(sp_s3_8) + (281690158863/40000000000 : ℝ)*(sp_s3_9) + (1442280110729/500000000000 : ℝ)*(sp_s3_13) + (48506293/1000000000000 : ℝ)*(sp_s3_14) + (65851171/1000000000000 : ℝ)*(sp_s3_15) + (72185351/1000000000000 : ℝ)*(sp_s3_23) + (2884569288867/1000000000000 : ℝ)*(f.failure) + (3521163078463/500000000000 : ℝ)*(f.sum) + (300420118078518391/3204258300000000000000000000000 : ℝ)*base63 + (31104034809387/71420000000000000000000000 : ℝ)*base64 + (23508632736689/112162500000000000000000000 : ℝ)*base66 + (1795146842187/71420000000000000000000000 : ℝ)*base68 + (924624660995278399/3152264540000000000000000000000 : ℝ)*base70 + (4337954032727/17654800000000000000000000 : ℝ)*base72 + (122104986647557/448650000000000000000000000 : ℝ)*base74 + (73511735933509/441370000000000000000000000 : ℝ)*base76 + (992629089271707481/9901032525000000000000000000000 : ℝ)*base78 + (55823/100000000000000000 : ℝ)*base87 + (55823/100000000000000000 : ℝ)*base89 + (55823/100000000000000000 : ℝ)*base91 + hcertificate_margin
  have ratio_s3_1 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(30861/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(30861/100000 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (30447854274977607697016113073/4910637103718750000000000000000000 : ℝ) := by norm_num
    linear_combination (41117/40000000000 : ℝ)*(base60) + (629498417991/125000000000 : ℝ)*(major_s3_0) + (629498417991/125000000000 : ℝ)*(major_s3_1) + (629498417991/125000000000 : ℝ)*(major_s3_2) + (12234163/1000000000000 : ℝ)*(sp_s3_0) + (4260581/250000000000 : ℝ)*(sp_s3_1) + (33726827/1000000000000 : ℝ)*(sp_s3_2) + (48616637/1000000000000 : ℝ)*(sp_s3_7) + (2589411/200000000000 : ℝ)*(sp_s3_8) + (7145186245071/1000000000000 : ℝ)*(sp_s3_14) + (1786304276623/250000000000 : ℝ)*(sp_s3_15) + (7145213369043/1000000000000 : ℝ)*(sp_s3_16) + (2926695898867/1000000000000 : ℝ)*(sp_s3_20) + (7406579/250000000000 : ℝ)*(sp_s3_27) + (45730086331/15625000000 : ℝ)*(f.failure) + (7145247095871/1000000000000 : ℝ)*(f.sum) + (1317394978371799/10430528320312500000000000000 : ℝ)*base63 + (43872229489753/178550000000000000000000000 : ℝ)*base65 + (27101354976883/747750000000000000000000000 : ℝ)*base66 + (6613716839297/89275000000000000000000000 : ℝ)*base68 + (3353990201762398019/7880661350000000000000000000000 : ℝ)*base71 + (2420639787179/2206850000000000000000000000 : ℝ)*base73 + (264548960036867/373875000000000000000000000 : ℝ)*base75 + (1203735118868503/2206850000000000000000000000 : ℝ)*base77 + (1825414695077611499/33003441750000000000000000000000 : ℝ)*base79 + (1/1000000000000 : ℝ)*base84 + (1339/1562500000000000 : ℝ)*base87 + (1339/1562500000000000 : ℝ)*base89 + (1339/1562500000000000 : ℝ)*base91 + (1/1000000000000 : ℝ)*base92 + hcertificate_margin
  have ratio_s3_2 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(29547/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(29547/100000 : ℝ)*X 1 2) := by
    have hcertificate_margin : (0 : ℝ) ≤ (597987563435448304413558847199/39285096829750000000000000000000000 : ℝ) := by norm_num
    linear_combination (8407377/1000000000000 : ℝ)*(base15) + (114563421969/500000000000 : ℝ)*(base40) + (289943158927/62500000000 : ℝ)*(major_s3_0) + (289943158927/62500000000 : ℝ)*(major_s3_1) + (289943158927/62500000000 : ℝ)*(major_s3_2) + (18824143/250000000000 : ℝ)*(sp_s3_0) + (14792353/200000000000 : ℝ)*(sp_s3_1) + (193059/6250000000 : ℝ)*(sp_s3_2) + (27853509/500000000000 : ℝ)*(sp_s3_9) + (8950043/100000000000 : ℝ)*(sp_s3_20) + (6582036611331/1000000000000 : ℝ)*(sp_s3_21) + (6582029538761/1000000000000 : ℝ)*(sp_s3_22) + (3291012655723/500000000000 : ℝ)*(sp_s3_23) + (2695974603407/1000000000000 : ℝ)*(sp_s3_27) + (2696064103837/1000000000000 : ℝ)*(f.failure) + (102845498561/15625000000 : ℝ)*(f.sum) + (588829306172480983/8010645750000000000000000000000 : ℝ)*base63 + (16687251951219/22318750000000000000000000 : ℝ)*base65 + (425270654446811/560812500000000000000000000 : ℝ)*base67 + (172053683524789/178550000000000000000000000 : ℝ)*base69 + (676747894992242013/3940330675000000000000000000000 : ℝ)*base71 + (259194496765149/551712500000000000000000000 : ℝ)*base73 + (321648639002669/1121625000000000000000000000 : ℝ)*base75 + (705682717465857/2206850000000000000000000000 : ℝ)*base77 + (689764143953457167/24752581312500000000000000000000 : ℝ)*base79 + (1/1000000000000 : ℝ)*base80 + (1/1000000000000 : ℝ)*base82 + (71247/100000000000000000 : ℝ)*base86 + (71247/100000000000000000 : ℝ)*base88 + (71247/100000000000000000 : ℝ)*base90 + hcertificate_margin
  exact ⟨ratio_s3_0,ratio_s3_1,ratio_s3_2⟩

end HlawkaSchatten.DiagonalCutoff4

theorem solution (p : ℝ) (hpa : (37/8 : ℝ) ≤ p) (hpb : p ≤ (75/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (172069/100000 : ℝ) (87867/50000 : ℝ) (15771/20000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, true, true]])
    (hprev2 : (0 : ℝ) ≤ ((44137/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(44137/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(8973/20000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(8973/20000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(10713/25000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(10713/25000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((30461/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(30461/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(30861/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(30861/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(29547/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(29547/100000 : ℝ)*X 1 2) := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c314063_s3 p hpa hpb X hX hprev2

#print axioms solution
