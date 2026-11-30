-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c304086_s1
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T16:50:41.112988+00:00
-- url     : https://prove2.me/submissions/c5b0d54d-8ac2-4a33-9045-0bc3810f4096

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
theorem collision_support_c304086_s1_s1_1 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (102892973/156250000 : ℝ)*x 0 + (1570718463/5000000000 : ℝ)*x 1 + (751649159/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (102892973/156250000 : ℝ)^133 ≤ (2884373895679/5000000000000 : ℝ)^101 := by
    have hnat : (102892973 : ℕ)^133*5000000000000^101 ≤ 2884373895679^101*156250000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      102892973 156250000 2884373895679 5000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1570718463/5000000000 : ℝ)^133 ≤ (10883602596919/50000000000000 : ℝ)^101 := by
    have hnat : (1570718463 : ℕ)^133*50000000000000^101 ≤ 10883602596919^101*5000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1570718463 5000000000 10883602596919 50000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (751649159/2500000000 : ℝ)^133 ≤ (20545316878521/100000000000000 : ℝ)^101 := by
    have hnat : (751649159 : ℕ)^133*100000000000000^101 ≤ 20545316878521^101*2500000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      751649159 2500000000 20545316878521 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(102892973/156250000 : ℝ), (1570718463/5000000000 : ℝ), (751649159/2500000000 : ℝ)] ![(2884373895679/5000000000000 : ℝ), (10883602596919/50000000000000 : ℝ), (20545316878521/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(102892973/156250000 : ℝ)|^133 ≤ (2884373895679/5000000000000 : ℝ)^101
        have hw : |(102892973/156250000 : ℝ)|=(102892973/156250000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1570718463/5000000000 : ℝ)|^133 ≤ (10883602596919/50000000000000 : ℝ)^101
        have hw : |(1570718463/5000000000 : ℝ)|=(1570718463/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(751649159/2500000000 : ℝ)|^133 ≤ (20545316878521/100000000000000 : ℝ)^101
        have hw : |(751649159/2500000000 : ℝ)|=(751649159/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304086_s1_s1_2 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (6221233861/10000000000 : ℝ)*x 0 + (-3445790939/10000000000 : ℝ)*x 1 + (-788649593/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (6221233861/10000000000 : ℝ)^133 ≤ (267633260247/500000000000 : ℝ)^101 := by
    have hnat : (6221233861 : ℕ)^133*500000000000^101 ≤ 267633260247^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6221233861 10000000000 267633260247 500000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3445790939/10000000000 : ℝ)^133 ≤ (6146493186027/25000000000000 : ℝ)^101 := by
    have hnat : (3445790939 : ℕ)^133*25000000000000^101 ≤ 6146493186027^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3445790939 10000000000 6146493186027 25000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (788649593/2500000000 : ℝ)^133 ≤ (10943687598557/50000000000000 : ℝ)^101 := by
    have hnat : (788649593 : ℕ)^133*50000000000000^101 ≤ 10943687598557^101*2500000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      788649593 2500000000 10943687598557 50000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(6221233861/10000000000 : ℝ), (-3445790939/10000000000 : ℝ), (-788649593/2500000000 : ℝ)] ![(267633260247/500000000000 : ℝ), (6146493186027/25000000000000 : ℝ), (10943687598557/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(6221233861/10000000000 : ℝ)|^133 ≤ (267633260247/500000000000 : ℝ)^101
        have hw : |(6221233861/10000000000 : ℝ)|=(6221233861/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-3445790939/10000000000 : ℝ)|^133 ≤ (6146493186027/25000000000000 : ℝ)^101
        have hw : |(-3445790939/10000000000 : ℝ)|=(3445790939/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-788649593/2500000000 : ℝ)|^133 ≤ (10943687598557/50000000000000 : ℝ)^101
        have hw : |(-788649593/2500000000 : ℝ)|=(788649593/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304086_s1_s1_6 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (144505283/400000000 : ℝ)*x 0 + (-2420997513/10000000000 : ℝ)*x 1 + (6645810077/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (144505283/400000000 : ℝ)^133 ≤ (26165454489071/100000000000000 : ℝ)^101 := by
    have hnat : (144505283 : ℕ)^133*100000000000000^101 ≤ 26165454489071^101*400000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      144505283 400000000 26165454489071 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2420997513/10000000000 : ℝ)^133 ≤ (7723145887627/50000000000000 : ℝ)^101 := by
    have hnat : (2420997513 : ℕ)^133*50000000000000^101 ≤ 7723145887627^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2420997513 10000000000 7723145887627 50000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (6645810077/10000000000 : ℝ)^133 ≤ (72985317161/125000000000 : ℝ)^101 := by
    have hnat : (6645810077 : ℕ)^133*125000000000^101 ≤ 72985317161^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6645810077 10000000000 72985317161 125000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(144505283/400000000 : ℝ), (-2420997513/10000000000 : ℝ), (6645810077/10000000000 : ℝ)] ![(26165454489071/100000000000000 : ℝ), (7723145887627/50000000000000 : ℝ), (72985317161/125000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(144505283/400000000 : ℝ)|^133 ≤ (26165454489071/100000000000000 : ℝ)^101
        have hw : |(144505283/400000000 : ℝ)|=(144505283/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2420997513/10000000000 : ℝ)|^133 ≤ (7723145887627/50000000000000 : ℝ)^101
        have hw : |(-2420997513/10000000000 : ℝ)|=(2420997513/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(6645810077/10000000000 : ℝ)|^133 ≤ (72985317161/125000000000 : ℝ)^101
        have hw : |(6645810077/10000000000 : ℝ)|=(6645810077/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304086_s1_s1_7 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (159463259/10000000000 : ℝ)*x 0 + (-4228127089/5000000000 : ℝ)*x 1 + (2876520493/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (159463259/10000000000 : ℝ)^133 ≤ (214870395873/50000000000000 : ℝ)^101 := by
    have hnat : (159463259 : ℕ)^133*50000000000000^101 ≤ 214870395873^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      159463259 10000000000 214870395873 50000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4228127089/5000000000 : ℝ)^133 ≤ (20046831009833/25000000000000 : ℝ)^101 := by
    have hnat : (4228127089 : ℕ)^133*25000000000000^101 ≤ 20046831009833^101*5000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4228127089 5000000000 20046831009833 25000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2876520493/10000000000 : ℝ)^133 ≤ (1938293515513/10000000000000 : ℝ)^101 := by
    have hnat : (2876520493 : ℕ)^133*10000000000000^101 ≤ 1938293515513^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2876520493 10000000000 1938293515513 10000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(159463259/10000000000 : ℝ), (-4228127089/5000000000 : ℝ), (2876520493/10000000000 : ℝ)] ![(214870395873/50000000000000 : ℝ), (20046831009833/25000000000000 : ℝ), (1938293515513/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(159463259/10000000000 : ℝ)|^133 ≤ (214870395873/50000000000000 : ℝ)^101
        have hw : |(159463259/10000000000 : ℝ)|=(159463259/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-4228127089/5000000000 : ℝ)|^133 ≤ (20046831009833/25000000000000 : ℝ)^101
        have hw : |(-4228127089/5000000000 : ℝ)|=(4228127089/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2876520493/10000000000 : ℝ)|^133 ≤ (1938293515513/10000000000000 : ℝ)^101
        have hw : |(2876520493/10000000000 : ℝ)|=(2876520493/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304086_s1_s1_8 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (3393121729/10000000000 : ℝ)*x 0 + (1397086007/2000000000 : ℝ)*x 1 + (137053631/625000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (3393121729/10000000000 : ℝ)^133 ≤ (3011538945961/12500000000000 : ℝ)^101 := by
    have hnat : (3393121729 : ℕ)^133*12500000000000^101 ≤ 3011538945961^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3393121729 10000000000 3011538945961 12500000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1397086007/2000000000 : ℝ)^133 ≤ (15587217964683/25000000000000 : ℝ)^101 := by
    have hnat : (1397086007 : ℕ)^133*25000000000000^101 ≤ 15587217964683^101*2000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1397086007 2000000000 15587217964683 25000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (137053631/625000000 : ℝ)^133 ≤ (6779408280473/50000000000000 : ℝ)^101 := by
    have hnat : (137053631 : ℕ)^133*50000000000000^101 ≤ 6779408280473^101*625000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      137053631 625000000 6779408280473 50000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(3393121729/10000000000 : ℝ), (1397086007/2000000000 : ℝ), (137053631/625000000 : ℝ)] ![(3011538945961/12500000000000 : ℝ), (15587217964683/25000000000000 : ℝ), (6779408280473/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(3393121729/10000000000 : ℝ)|^133 ≤ (3011538945961/12500000000000 : ℝ)^101
        have hw : |(3393121729/10000000000 : ℝ)|=(3393121729/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1397086007/2000000000 : ℝ)|^133 ≤ (15587217964683/25000000000000 : ℝ)^101
        have hw : |(1397086007/2000000000 : ℝ)|=(1397086007/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(137053631/625000000 : ℝ)|^133 ≤ (6779408280473/50000000000000 : ℝ)^101
        have hw : |(137053631/625000000 : ℝ)|=(137053631/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304086_s1_s1_9 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (1904640687/2000000000 : ℝ)*x 0 + (-71501917/10000000000 : ℝ)*x 1 + (-1192789351/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1904640687/2000000000 : ℝ)^133 ≤ (9376934094973/10000000000000 : ℝ)^101 := by
    have hnat : (1904640687 : ℕ)^133*10000000000000^101 ≤ 9376934094973^101*2000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1904640687 2000000000 9376934094973 10000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (71501917/10000000000 : ℝ)^133 ≤ (9340659993/6250000000000 : ℝ)^101 := by
    have hnat : (71501917 : ℕ)^133*6250000000000^101 ≤ 9340659993^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      71501917 10000000000 9340659993 6250000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1192789351/10000000000 : ℝ)^133 ≤ (190037765149/3125000000000 : ℝ)^101 := by
    have hnat : (1192789351 : ℕ)^133*3125000000000^101 ≤ 190037765149^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1192789351 10000000000 190037765149 3125000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1904640687/2000000000 : ℝ), (-71501917/10000000000 : ℝ), (-1192789351/10000000000 : ℝ)] ![(9376934094973/10000000000000 : ℝ), (9340659993/6250000000000 : ℝ), (190037765149/3125000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1904640687/2000000000 : ℝ)|^133 ≤ (9376934094973/10000000000000 : ℝ)^101
        have hw : |(1904640687/2000000000 : ℝ)|=(1904640687/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-71501917/10000000000 : ℝ)|^133 ≤ (9340659993/6250000000000 : ℝ)^101
        have hw : |(-71501917/10000000000 : ℝ)|=(71501917/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1192789351/10000000000 : ℝ)|^133 ≤ (190037765149/3125000000000 : ℝ)^101
        have hw : |(-1192789351/10000000000 : ℝ)|=(1192789351/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304086_s1_s1_13 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (735545339/2000000000 : ℝ)*x 0 + (-1557765541/10000000000 : ℝ)*x 1 + (1434704919/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (735545339/2000000000 : ℝ)^133 ≤ (3348507467177/12500000000000 : ℝ)^101 := by
    have hnat : (735545339 : ℕ)^133*12500000000000^101 ≤ 3348507467177^101*2000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      735545339 2000000000 3348507467177 12500000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1557765541/10000000000 : ℝ)^133 ≤ (4321466750533/50000000000000 : ℝ)^101 := by
    have hnat : (1557765541 : ℕ)^133*50000000000000^101 ≤ 4321466750533^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1557765541 10000000000 4321466750533 50000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1434704919/2000000000 : ℝ)^133 ≤ (64569006756079/100000000000000 : ℝ)^101 := by
    have hnat : (1434704919 : ℕ)^133*100000000000000^101 ≤ 64569006756079^101*2000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1434704919 2000000000 64569006756079 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(735545339/2000000000 : ℝ), (-1557765541/10000000000 : ℝ), (1434704919/2000000000 : ℝ)] ![(3348507467177/12500000000000 : ℝ), (4321466750533/50000000000000 : ℝ), (64569006756079/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(735545339/2000000000 : ℝ)|^133 ≤ (3348507467177/12500000000000 : ℝ)^101
        have hw : |(735545339/2000000000 : ℝ)|=(735545339/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1557765541/10000000000 : ℝ)|^133 ≤ (4321466750533/50000000000000 : ℝ)^101
        have hw : |(-1557765541/10000000000 : ℝ)|=(1557765541/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1434704919/2000000000 : ℝ)|^133 ≤ (64569006756079/100000000000000 : ℝ)^101
        have hw : |(1434704919/2000000000 : ℝ)|=(1434704919/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304086_s1_s1_14 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (20917/10000000000 : ℝ)*x 0 + (-3725192293/10000000000 : ℝ)*x 1 + (3927102133/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (20917/10000000000 : ℝ)^133 ≤ (663871/20000000000000 : ℝ)^101 := by
    have hnat : (20917 : ℕ)^133*20000000000000^101 ≤ 663871^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      20917 10000000000 663871 20000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3725192293/10000000000 : ℝ)^133 ≤ (6811064984343/25000000000000 : ℝ)^101 := by
    have hnat : (3725192293 : ℕ)^133*25000000000000^101 ≤ 6811064984343^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3725192293 10000000000 6811064984343 25000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3927102133/5000000000 : ℝ)^133 ≤ (14551147345729/20000000000000 : ℝ)^101 := by
    have hnat : (3927102133 : ℕ)^133*20000000000000^101 ≤ 14551147345729^101*5000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3927102133 5000000000 14551147345729 20000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(20917/10000000000 : ℝ), (-3725192293/10000000000 : ℝ), (3927102133/5000000000 : ℝ)] ![(663871/20000000000000 : ℝ), (6811064984343/25000000000000 : ℝ), (14551147345729/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(20917/10000000000 : ℝ)|^133 ≤ (663871/20000000000000 : ℝ)^101
        have hw : |(20917/10000000000 : ℝ)|=(20917/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-3725192293/10000000000 : ℝ)|^133 ≤ (6811064984343/25000000000000 : ℝ)^101
        have hw : |(-3725192293/10000000000 : ℝ)|=(3725192293/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(3927102133/5000000000 : ℝ)|^133 ≤ (14551147345729/20000000000000 : ℝ)^101
        have hw : |(3927102133/5000000000 : ℝ)|=(3927102133/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304086_s1_s1_15 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (8644595697/10000000000 : ℝ)*x 0 + (1184401301/5000000000 : ℝ)*x 1 + (298404231/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (8644595697/10000000000 : ℝ)^133 ≤ (82547400012629/100000000000000 : ℝ)^101 := by
    have hnat : (8644595697 : ℕ)^133*100000000000000^101 ≤ 82547400012629^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      8644595697 10000000000 82547400012629 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1184401301/5000000000 : ℝ)^133 ≤ (15009277978081/100000000000000 : ℝ)^101 := by
    have hnat : (1184401301 : ℕ)^133*100000000000000^101 ≤ 15009277978081^101*5000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1184401301 5000000000 15009277978081 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (298404231/5000000000 : ℝ)^133 ≤ (2443322003347/100000000000000 : ℝ)^101 := by
    have hnat : (298404231 : ℕ)^133*100000000000000^101 ≤ 2443322003347^101*5000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      298404231 5000000000 2443322003347 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(8644595697/10000000000 : ℝ), (1184401301/5000000000 : ℝ), (298404231/5000000000 : ℝ)] ![(82547400012629/100000000000000 : ℝ), (15009277978081/100000000000000 : ℝ), (2443322003347/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(8644595697/10000000000 : ℝ)|^133 ≤ (82547400012629/100000000000000 : ℝ)^101
        have hw : |(8644595697/10000000000 : ℝ)|=(8644595697/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1184401301/5000000000 : ℝ)|^133 ≤ (15009277978081/100000000000000 : ℝ)^101
        have hw : |(1184401301/5000000000 : ℝ)|=(1184401301/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(298404231/5000000000 : ℝ)|^133 ≤ (2443322003347/100000000000000 : ℝ)^101
        have hw : |(298404231/5000000000 : ℝ)|=(298404231/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304086_s1_s1_16 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (7923082653/10000000000 : ℝ)*x 0 + (-1987213911/10000000000 : ℝ)*x 1 + (-2306673729/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (7923082653/10000000000 : ℝ)^133 ≤ (73597093144751/100000000000000 : ℝ)^101 := by
    have hnat : (7923082653 : ℕ)^133*100000000000000^101 ≤ 73597093144751^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      7923082653 10000000000 73597093144751 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1987213911/10000000000 : ℝ)^133 ≤ (11909849679071/100000000000000 : ℝ)^101 := by
    have hnat : (1987213911 : ℕ)^133*100000000000000^101 ≤ 11909849679071^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1987213911 10000000000 11909849679071 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2306673729/10000000000 : ℝ)^133 ≤ (3623264291861/25000000000000 : ℝ)^101 := by
    have hnat : (2306673729 : ℕ)^133*25000000000000^101 ≤ 3623264291861^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2306673729 10000000000 3623264291861 25000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(7923082653/10000000000 : ℝ), (-1987213911/10000000000 : ℝ), (-2306673729/10000000000 : ℝ)] ![(73597093144751/100000000000000 : ℝ), (11909849679071/100000000000000 : ℝ), (3623264291861/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(7923082653/10000000000 : ℝ)|^133 ≤ (73597093144751/100000000000000 : ℝ)^101
        have hw : |(7923082653/10000000000 : ℝ)|=(7923082653/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1987213911/10000000000 : ℝ)|^133 ≤ (11909849679071/100000000000000 : ℝ)^101
        have hw : |(-1987213911/10000000000 : ℝ)|=(1987213911/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2306673729/10000000000 : ℝ)|^133 ≤ (3623264291861/25000000000000 : ℝ)^101
        have hw : |(-2306673729/10000000000 : ℝ)|=(2306673729/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304086_s1_s1_20 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (2290542279/10000000000 : ℝ)*x 0 + (-1315559549/10000000000 : ℝ)*x 1 + (8338620917/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2290542279/10000000000 : ℝ)^133 ≤ (14359737158297/100000000000000 : ℝ)^101 := by
    have hnat : (2290542279 : ℕ)^133*100000000000000^101 ≤ 14359737158297^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2290542279 10000000000 14359737158297 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1315559549/10000000000 : ℝ)^133 ≤ (1383715505489/20000000000000 : ℝ)^101 := by
    have hnat : (1315559549 : ℕ)^133*20000000000000^101 ≤ 1383715505489^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1315559549 10000000000 1383715505489 20000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (8338620917/10000000000 : ℝ)^133 ≤ (39360842655023/50000000000000 : ℝ)^101 := by
    have hnat : (8338620917 : ℕ)^133*50000000000000^101 ≤ 39360842655023^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      8338620917 10000000000 39360842655023 50000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2290542279/10000000000 : ℝ), (-1315559549/10000000000 : ℝ), (8338620917/10000000000 : ℝ)] ![(14359737158297/100000000000000 : ℝ), (1383715505489/20000000000000 : ℝ), (39360842655023/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2290542279/10000000000 : ℝ)|^133 ≤ (14359737158297/100000000000000 : ℝ)^101
        have hw : |(2290542279/10000000000 : ℝ)|=(2290542279/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1315559549/10000000000 : ℝ)|^133 ≤ (1383715505489/20000000000000 : ℝ)^101
        have hw : |(-1315559549/10000000000 : ℝ)|=(1315559549/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(8338620917/10000000000 : ℝ)|^133 ≤ (39360842655023/50000000000000 : ℝ)^101
        have hw : |(8338620917/10000000000 : ℝ)|=(8338620917/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304086_s1_s1_21 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (9327539/2500000000 : ℝ)*x 0 + (-2170610229/2500000000 : ℝ)*x 1 + (648411191/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (9327539/2500000000 : ℝ)^133 ≤ (63460712947/100000000000000 : ℝ)^101 := by
    have hnat : (9327539 : ℕ)^133*100000000000000^101 ≤ 63460712947^101*2500000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      9327539 2500000000 63460712947 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2170610229/2500000000 : ℝ)^133 ≤ (41511806258303/50000000000000 : ℝ)^101 := by
    have hnat : (2170610229 : ℕ)^133*50000000000000^101 ≤ 41511806258303^101*2500000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2170610229 2500000000 41511806258303 50000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (648411191/2500000000 : ℝ)^133 ≤ (16912926758117/100000000000000 : ℝ)^101 := by
    have hnat : (648411191 : ℕ)^133*100000000000000^101 ≤ 16912926758117^101*2500000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      648411191 2500000000 16912926758117 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(9327539/2500000000 : ℝ), (-2170610229/2500000000 : ℝ), (648411191/2500000000 : ℝ)] ![(63460712947/100000000000000 : ℝ), (41511806258303/50000000000000 : ℝ), (16912926758117/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(9327539/2500000000 : ℝ)|^133 ≤ (63460712947/100000000000000 : ℝ)^101
        have hw : |(9327539/2500000000 : ℝ)|=(9327539/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2170610229/2500000000 : ℝ)|^133 ≤ (41511806258303/50000000000000 : ℝ)^101
        have hw : |(-2170610229/2500000000 : ℝ)|=(2170610229/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(648411191/2500000000 : ℝ)|^133 ≤ (16912926758117/100000000000000 : ℝ)^101
        have hw : |(648411191/2500000000 : ℝ)|=(648411191/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304086_s1_s1_22 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (4422102971/5000000000 : ℝ)*x 0 + (625718353/5000000000 : ℝ)*x 1 + (191505481/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4422102971/5000000000 : ℝ)^133 ≤ (21266630631931/25000000000000 : ℝ)^101 := by
    have hnat : (4422102971 : ℕ)^133*25000000000000^101 ≤ 21266630631931^101*5000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4422102971 5000000000 21266630631931 25000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (625718353/5000000000 : ℝ)^133 ≤ (3238988698227/50000000000000 : ℝ)^101 := by
    have hnat : (625718353 : ℕ)^133*50000000000000^101 ≤ 3238988698227^101*5000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      625718353 5000000000 3238988698227 50000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (191505481/1250000000 : ℝ)^133 ≤ (2113875013751/25000000000000 : ℝ)^101 := by
    have hnat : (191505481 : ℕ)^133*25000000000000^101 ≤ 2113875013751^101*1250000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      191505481 1250000000 2113875013751 25000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4422102971/5000000000 : ℝ), (625718353/5000000000 : ℝ), (191505481/1250000000 : ℝ)] ![(21266630631931/25000000000000 : ℝ), (3238988698227/50000000000000 : ℝ), (2113875013751/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4422102971/5000000000 : ℝ)|^133 ≤ (21266630631931/25000000000000 : ℝ)^101
        have hw : |(4422102971/5000000000 : ℝ)|=(4422102971/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(625718353/5000000000 : ℝ)|^133 ≤ (3238988698227/50000000000000 : ℝ)^101
        have hw : |(625718353/5000000000 : ℝ)|=(625718353/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(191505481/1250000000 : ℝ)|^133 ≤ (2113875013751/25000000000000 : ℝ)^101
        have hw : |(191505481/1250000000 : ℝ)|=(191505481/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304086_s1_s1_23 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (2156013279/5000000000 : ℝ)*x 0 + (-2779025979/10000000000 : ℝ)*x 1 + (-1441852109/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2156013279/5000000000 : ℝ)^133 ≤ (33032156590329/100000000000000 : ℝ)^101 := by
    have hnat : (2156013279 : ℕ)^133*100000000000000^101 ≤ 33032156590329^101*5000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2156013279 5000000000 33032156590329 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2779025979/10000000000 : ℝ)^133 ≤ (18522523959913/100000000000000 : ℝ)^101 := by
    have hnat : (2779025979 : ℕ)^133*100000000000000^101 ≤ 18522523959913^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2779025979 10000000000 18522523959913 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1441852109/2500000000 : ℝ)^133 ≤ (48445319433561/100000000000000 : ℝ)^101 := by
    have hnat : (1441852109 : ℕ)^133*100000000000000^101 ≤ 48445319433561^101*2500000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1441852109 2500000000 48445319433561 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2156013279/5000000000 : ℝ), (-2779025979/10000000000 : ℝ), (-1441852109/2500000000 : ℝ)] ![(33032156590329/100000000000000 : ℝ), (18522523959913/100000000000000 : ℝ), (48445319433561/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2156013279/5000000000 : ℝ)|^133 ≤ (33032156590329/100000000000000 : ℝ)^101
        have hw : |(2156013279/5000000000 : ℝ)|=(2156013279/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2779025979/10000000000 : ℝ)|^133 ≤ (18522523959913/100000000000000 : ℝ)^101
        have hw : |(-2779025979/10000000000 : ℝ)|=(2779025979/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1441852109/2500000000 : ℝ)|^133 ≤ (48445319433561/100000000000000 : ℝ)^101
        have hw : |(-1441852109/2500000000 : ℝ)|=(1441852109/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304086_s1_s1_27 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (7671145501/10000000000 : ℝ)*x 0 + (-215975951/2500000000 : ℝ)*x 1 + (3541845559/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (7671145501/10000000000 : ℝ)^133 ≤ (1410620807503/2000000000000 : ℝ)^101 := by
    have hnat : (7671145501 : ℕ)^133*2000000000000^101 ≤ 1410620807503^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      7671145501 10000000000 1410620807503 2000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (215975951/2500000000 : ℝ)^133 ≤ (3976526899047/100000000000000 : ℝ)^101 := by
    have hnat : (215975951 : ℕ)^133*100000000000000^101 ≤ 3976526899047^101*2500000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      215975951 2500000000 3976526899047 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3541845559/10000000000 : ℝ)^133 ≤ (12746216360073/50000000000000 : ℝ)^101 := by
    have hnat : (3541845559 : ℕ)^133*50000000000000^101 ≤ 12746216360073^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3541845559 10000000000 12746216360073 50000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(7671145501/10000000000 : ℝ), (-215975951/2500000000 : ℝ), (3541845559/10000000000 : ℝ)] ![(1410620807503/2000000000000 : ℝ), (3976526899047/100000000000000 : ℝ), (12746216360073/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(7671145501/10000000000 : ℝ)|^133 ≤ (1410620807503/2000000000000 : ℝ)^101
        have hw : |(7671145501/10000000000 : ℝ)|=(7671145501/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-215975951/2500000000 : ℝ)|^133 ≤ (3976526899047/100000000000000 : ℝ)^101
        have hw : |(-215975951/2500000000 : ℝ)|=(215975951/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(3541845559/10000000000 : ℝ)|^133 ≤ (12746216360073/50000000000000 : ℝ)^101
        have hw : |(3541845559/10000000000 : ℝ)|=(3541845559/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_c304086_s1 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (18959/12500 : ℝ) (187821/100000 : ℝ) (76617/100000 : ℝ) X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![true, false, true], ![true, false, true]])
    (hprev0 : (0 : ℝ) ≤ ((47113/50000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(47113/50000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-97549/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(-97549/100000 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(96089/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(96089/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((17147/20000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(17147/20000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-93473/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(-93473/100000 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(91621/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(91621/100000 : ℝ)*X 1 2) := by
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
  have main1 : (76617/100000 : ℝ)*P 1 ≤ ((-1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.main 1
    change (76617/100000 : ℝ)*P 1 ≤ ((-1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order1 : 0 ≤ ((1 : ℝ)*(X 0 0+X 2 0)) ∧ ((1 : ℝ)*(X 0 0+X 2 0)) ≤ ((1 : ℝ)*(X 0 2+X 2 2)) ∧ ((1 : ℝ)*(X 0 2+X 2 2)) ≤ ((-1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.ordered 1
    change 0 ≤ ((1 : ℝ)*pair X 1 0) ∧ ((1 : ℝ)*pair X 1 0) ≤ ((1 : ℝ)*pair X 1 2) ∧ ((1 : ℝ)*pair X 1 2) ≤ ((-1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main2 : (76617/100000 : ℝ)*P 2 ≤ ((1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.main 2
    change (76617/100000 : ℝ)*P 2 ≤ ((1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order2 : 0 ≤ ((-1 : ℝ)*(X 0 1+X 1 1)) ∧ ((-1 : ℝ)*(X 0 1+X 1 1)) ≤ ((1 : ℝ)*(X 0 0+X 1 0)) ∧ ((1 : ℝ)*(X 0 0+X 1 0)) ≤ ((1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.ordered 2
    change 0 ≤ ((-1 : ℝ)*pair X 2 1) ∧ ((-1 : ℝ)*pair X 2 1) ≤ ((1 : ℝ)*pair X 2 0) ∧ ((1 : ℝ)*pair X 2 0) ≤ ((1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have base1 : ((1 : ℝ)*N 0+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 0]
  have base7 : ((1 : ℝ)*T) ≤ (187821/100000 : ℝ) := by
    linarith only [f.Tcap]
  have base15 : ((1 : ℝ)*X 1 0+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    linarith only [(f.coord 1 0).2]
  have base33 : ((-1 : ℝ)*N 1+(-1 : ℝ)*N 2+(1 : ℝ)*P 0) ≤ (0 : ℝ) := by
    linarith only [f.Ptriangle 0,f.sum]
  have base40 : ((-1 : ℝ)*X 1 1+(1 : ℝ)*X 1 2+(-1 : ℝ)*X 2 1+(1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order0.2.1]
  have base43 : ((-1 : ℝ)*N 0+(-1 : ℝ)*N 2+(1 : ℝ)*P 1) ≤ (0 : ℝ) := by
    linarith only [f.Ptriangle 1,f.sum]
  have base50 : ((1 : ℝ)*X 0 0+(-1 : ℝ)*X 0 2+(1 : ℝ)*X 2 0+(-1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order1.2.1]
  have base54 : ((-1 : ℝ)*N 2+(1 : ℝ)*P 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    linarith only [f.Ptotal 2]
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
  rcases hprev0 with ⟨ratio_s0_0,ratio_s0_1,ratio_s0_2⟩
  have s1_pow0 : (47113/50000 : ℝ) ^ (33/8 : ℝ) ≤ (78244598301938071967/100000000000000000000 : ℝ) := by
    have hpowers : (47113/50000 : ℝ)^33 ≤ (78244598301938071967/100000000000000000000 : ℝ)^8 := by
      have hnat : (47113 : ℕ)^33*100000000000000000000^8 ≤ 78244598301938071967^8*50000^33 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        47113 50000 78244598301938071967 100000000000000000000 33 8 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (47113/50000 : ℝ)) (X := (78244598301938071967/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have s1_corner0a : (178244598301938071967/100000000000000000000 : ℝ) ≤ (11504094886370643/10000000000000000 : ℝ) ^ (33/8 : ℝ) := by
    have hpowers : (178244598301938071967/100000000000000000000 : ℝ)^8 ≤ (11504094886370643/10000000000000000 : ℝ)^33 := by
      have hnat : (178244598301938071967 : ℕ)^8*10000000000000000^33 ≤ 11504094886370643^33*100000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        178244598301938071967 100000000000000000000 11504094886370643 10000000000000000 8 33 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (11504094886370643/10000000000000000 : ℝ)) (X := (178244598301938071967/100000000000000000000 : ℝ)) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have s1_corner0b : (128244598301938071967/50000000000000000000 : ℝ) ≤ (125651668870809/100000000000000 : ℝ) ^ (33/8 : ℝ) := by
    have hpowers : (128244598301938071967/50000000000000000000 : ℝ)^8 ≤ (125651668870809/100000000000000 : ℝ)^33 := by
      have hnat : (128244598301938071967 : ℕ)^8*100000000000000^33 ≤ 125651668870809^33*50000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        128244598301938071967 50000000000000000000 125651668870809 100000000000000 8 33 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (125651668870809/100000000000000 : ℝ)) (X := (128244598301938071967/50000000000000000000 : ℝ)) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have major_s1_0 : P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0))+(1504094886370643/9422600000000000 : ℝ)*((1 : ℝ)*(X 1 1+X 2 1))+(1061072000710257/9422600000000000 : ℝ)*((1 : ℝ)*(X 1 2+X 2 2)) := by
    have hh := chart_majorant (a := (33/8 : ℝ)) (rho := (47113/50000 : ℝ)) (alpha := (1504094886370643/9422600000000000 : ℝ)) (beta := (1061072000710257/9422600000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s1_pow0,s1_corner0a]) (by linarith only [s1_pow0,s1_corner0b])
      X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![true, false, true], ![true, false, true]] hX 0 (by
        change ((1 : ℝ)*pair X 0 1) ≤ (47113/50000 : ℝ)*((1 : ℝ)*pair X 0 0)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s0_0])
    change lpNorm p (pair X 0) ≤ ((1 : ℝ)*pair X 0 0)+(1504094886370643/9422600000000000 : ℝ)*((1 : ℝ)*pair X 0 1)+(1061072000710257/9422600000000000 : ℝ)*((1 : ℝ)*pair X 0 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s1_pow1 : (97549/100000 : ℝ) ^ (33/8 : ℝ) ≤ (11283768109455594403/12500000000000000000 : ℝ) := by
    have hpowers : (97549/100000 : ℝ)^33 ≤ (11283768109455594403/12500000000000000000 : ℝ)^8 := by
      have hnat : (97549 : ℕ)^33*12500000000000000000^8 ≤ 11283768109455594403^8*100000^33 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        97549 100000 11283768109455594403 12500000000000000000 33 8 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (97549/100000 : ℝ)) (X := (11283768109455594403/12500000000000000000 : ℝ)) (by norm_num) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have s1_corner1a : (23783768109455594403/12500000000000000000 : ℝ) ≤ (11687623632586293/10000000000000000 : ℝ) ^ (33/8 : ℝ) := by
    have hpowers : (23783768109455594403/12500000000000000000 : ℝ)^8 ≤ (11687623632586293/10000000000000000 : ℝ)^33 := by
      have hnat : (23783768109455594403 : ℕ)^8*10000000000000000^33 ≤ 11687623632586293^33*12500000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        23783768109455594403 12500000000000000000 11687623632586293 10000000000000000 8 33 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (11687623632586293/10000000000000000 : ℝ)) (X := (23783768109455594403/12500000000000000000 : ℝ)) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have s1_corner1b : (17533768109455594403/6250000000000000000 : ℝ) ≤ (12841179209420921/10000000000000000 : ℝ) ^ (33/8 : ℝ) := by
    have hpowers : (17533768109455594403/6250000000000000000 : ℝ)^8 ≤ (12841179209420921/10000000000000000 : ℝ)^33 := by
      have hnat : (17533768109455594403 : ℕ)^8*10000000000000000^33 ≤ 12841179209420921^33*6250000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        17533768109455594403 6250000000000000000 12841179209420921 10000000000000000 8 33 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (12841179209420921/10000000000000000 : ℝ)) (X := (17533768109455594403/6250000000000000000 : ℝ)) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have major_s1_1 : P 1 ≤ ((-1 : ℝ)*(X 0 1+X 2 1))+(1687623632586293/9754900000000000 : ℝ)*((1 : ℝ)*(X 0 2+X 2 2))+(288388894208657/2438725000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 2 0)) := by
    have hh := chart_majorant (a := (33/8 : ℝ)) (rho := (97549/100000 : ℝ)) (alpha := (1687623632586293/9754900000000000 : ℝ)) (beta := (288388894208657/2438725000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s1_pow1,s1_corner1a]) (by linarith only [s1_pow1,s1_corner1b])
      X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![true, false, true], ![true, false, true]] hX 1 (by
        change ((1 : ℝ)*pair X 1 2) ≤ (97549/100000 : ℝ)*((-1 : ℝ)*pair X 1 1)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s0_1])
    change lpNorm p (pair X 1) ≤ ((-1 : ℝ)*pair X 1 1)+(1687623632586293/9754900000000000 : ℝ)*((1 : ℝ)*pair X 1 2)+(288388894208657/2438725000000000 : ℝ)*((1 : ℝ)*pair X 1 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s1_pow2 : (96089/100000 : ℝ) ^ (33/8 : ℝ) ≤ (84825983558521701719/100000000000000000000 : ℝ) := by
    have hpowers : (96089/100000 : ℝ)^33 ≤ (84825983558521701719/100000000000000000000 : ℝ)^8 := by
      have hnat : (96089 : ℕ)^33*100000000000000000000^8 ≤ 84825983558521701719^8*100000^33 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        96089 100000 84825983558521701719 100000000000000000000 33 8 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (96089/100000 : ℝ)) (X := (84825983558521701719/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have s1_corner2a : (184825983558521701719/100000000000000000000 : ℝ) ≤ (46422637988361/40000000000000 : ℝ) ^ (33/8 : ℝ) := by
    have hpowers : (184825983558521701719/100000000000000000000 : ℝ)^8 ≤ (46422637988361/40000000000000 : ℝ)^33 := by
      have hnat : (184825983558521701719 : ℕ)^8*40000000000000^33 ≤ 46422637988361^33*100000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        184825983558521701719 100000000000000000000 46422637988361 40000000000000 8 33 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (46422637988361/40000000000000 : ℝ)) (X := (184825983558521701719/100000000000000000000 : ℝ)) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have s1_corner2b : (134825983558521701719/50000000000000000000 : ℝ) ≤ (12718539251418463/10000000000000000 : ℝ) ^ (33/8 : ℝ) := by
    have hpowers : (134825983558521701719/50000000000000000000 : ℝ)^8 ≤ (12718539251418463/10000000000000000 : ℝ)^33 := by
      have hnat : (134825983558521701719 : ℕ)^8*10000000000000000^33 ≤ 12718539251418463^33*50000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        134825983558521701719 50000000000000000000 12718539251418463 10000000000000000 8 33 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (12718539251418463/10000000000000000 : ℝ)) (X := (134825983558521701719/50000000000000000000 : ℝ)) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have major_s1_2 : P 2 ≤ ((1 : ℝ)*(X 0 2+X 1 2))+(17311692691/103600000000 : ℝ)*((1 : ℝ)*(X 0 0+X 1 0))+(1112879754328213/9608900000000000 : ℝ)*((-1 : ℝ)*(X 0 1+X 1 1)) := by
    have hh := chart_majorant (a := (33/8 : ℝ)) (rho := (96089/100000 : ℝ)) (alpha := (17311692691/103600000000 : ℝ)) (beta := (1112879754328213/9608900000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s1_pow2,s1_corner2a]) (by linarith only [s1_pow2,s1_corner2b])
      X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![true, false, true], ![true, false, true]] hX 2 (by
        change ((1 : ℝ)*pair X 2 0) ≤ (96089/100000 : ℝ)*((1 : ℝ)*pair X 2 2)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s0_2])
    change lpNorm p (pair X 2) ≤ ((1 : ℝ)*pair X 2 2)+(17311692691/103600000000 : ℝ)*((1 : ℝ)*pair X 2 0)+(1112879754328213/9608900000000000 : ℝ)*((-1 : ℝ)*pair X 2 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have sp_s1_1 : ((102892973/156250000 : ℝ)*X 1 0+(1570718463/5000000000 : ℝ)*X 1 1+(751649159/2500000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c304086_s1_s1_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_2 : ((6221233861/10000000000 : ℝ)*X 2 0+(-3445790939/10000000000 : ℝ)*X 2 1+(-788649593/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c304086_s1_s1_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_6 : ((144505283/400000000 : ℝ)*X 0 0+(-2420997513/10000000000 : ℝ)*X 0 1+(6645810077/10000000000 : ℝ)*X 0 2+(144505283/400000000 : ℝ)*X 1 0+(-2420997513/10000000000 : ℝ)*X 1 1+(6645810077/10000000000 : ℝ)*X 1 2+(144505283/400000000 : ℝ)*X 2 0+(-2420997513/10000000000 : ℝ)*X 2 1+(6645810077/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c304086_s1_s1_6 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_7 : ((159463259/10000000000 : ℝ)*X 0 0+(-4228127089/5000000000 : ℝ)*X 0 1+(2876520493/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c304086_s1_s1_7 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_8 : ((3393121729/10000000000 : ℝ)*X 1 0+(1397086007/2000000000 : ℝ)*X 1 1+(137053631/625000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c304086_s1_s1_8 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_9 : ((1904640687/2000000000 : ℝ)*X 2 0+(-71501917/10000000000 : ℝ)*X 2 1+(-1192789351/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c304086_s1_s1_9 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_13 : ((735545339/2000000000 : ℝ)*X 0 0+(-1557765541/10000000000 : ℝ)*X 0 1+(1434704919/2000000000 : ℝ)*X 0 2+(735545339/2000000000 : ℝ)*X 1 0+(-1557765541/10000000000 : ℝ)*X 1 1+(1434704919/2000000000 : ℝ)*X 1 2+(735545339/2000000000 : ℝ)*X 2 0+(-1557765541/10000000000 : ℝ)*X 2 1+(1434704919/2000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c304086_s1_s1_13 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_14 : ((20917/10000000000 : ℝ)*X 0 0+(-3725192293/10000000000 : ℝ)*X 0 1+(3927102133/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c304086_s1_s1_14 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_15 : ((8644595697/10000000000 : ℝ)*X 1 0+(1184401301/5000000000 : ℝ)*X 1 1+(298404231/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c304086_s1_s1_15 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_16 : ((7923082653/10000000000 : ℝ)*X 2 0+(-1987213911/10000000000 : ℝ)*X 2 1+(-2306673729/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c304086_s1_s1_16 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_20 : ((2290542279/10000000000 : ℝ)*X 0 0+(-1315559549/10000000000 : ℝ)*X 0 1+(8338620917/10000000000 : ℝ)*X 0 2+(2290542279/10000000000 : ℝ)*X 1 0+(-1315559549/10000000000 : ℝ)*X 1 1+(8338620917/10000000000 : ℝ)*X 1 2+(2290542279/10000000000 : ℝ)*X 2 0+(-1315559549/10000000000 : ℝ)*X 2 1+(8338620917/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c304086_s1_s1_20 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_21 : ((9327539/2500000000 : ℝ)*X 0 0+(-2170610229/2500000000 : ℝ)*X 0 1+(648411191/2500000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c304086_s1_s1_21 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_22 : ((4422102971/5000000000 : ℝ)*X 1 0+(625718353/5000000000 : ℝ)*X 1 1+(191505481/1250000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c304086_s1_s1_22 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_23 : ((2156013279/5000000000 : ℝ)*X 2 0+(-2779025979/10000000000 : ℝ)*X 2 1+(-1441852109/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c304086_s1_s1_23 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_27 : ((7671145501/10000000000 : ℝ)*X 0 0+(-215975951/2500000000 : ℝ)*X 0 1+(3541845559/10000000000 : ℝ)*X 0 2+(7671145501/10000000000 : ℝ)*X 1 0+(-215975951/2500000000 : ℝ)*X 1 1+(3541845559/10000000000 : ℝ)*X 1 2+(7671145501/10000000000 : ℝ)*X 2 0+(-215975951/2500000000 : ℝ)*X 2 1+(3541845559/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c304086_s1_s1_27 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have ratio_s1_0 : (0 : ℝ) ≤ ((17147/20000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(17147/20000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (92841488839790944728439815562407/44160832806929300000000000000000000000 : ℝ) := by norm_num
    linear_combination (43276947/62500000000 : ℝ)*(base1) + (529200640273/1000000000000 : ℝ)*(base7) + (245321094499/1000000000000 : ℝ)*(base43) + (223522263917/250000000000 : ℝ)*(base54) + (216107/200000000000 : ℝ)*(base60) + (323551806799/200000000000 : ℝ)*(major_s1_0) + (171554742437/125000000000 : ℝ)*(major_s1_1) + (90458747291/125000000000 : ℝ)*(major_s1_2) + (312679/12500000000 : ℝ)*(sp_s1_6) + (1592955258277/1000000000000 : ℝ)*(sp_s1_7) + (229697990203/125000000000 : ℝ)*(sp_s1_8) + (698164216177/1000000000000 : ℝ)*(sp_s1_9) + (350505469929/500000000000 : ℝ)*(sp_s1_13) + (119441/12500000000 : ℝ)*(sp_s1_16) + (42664672029/40000000000 : ℝ)*(f.failure) + (229697990203/125000000000 : ℝ)*(f.sum) + (63407181104693081/1263259550000000000000000000000 : ℝ)*base63 + (110261121834081/600556250000000000000000000 : ℝ)*base65 + (1124571962077469/4877450000000000000000000000 : ℝ)*base67 + (187397953077/1295000000000000000000000 : ℝ)*base68 + (213199830490221996321/905408211400000000000000000000000 : ℝ)*base71 + (109953686680987/376904000000000000000000000 : ℝ)*base73 + (1407070805105719/4877450000000000000000000000 : ℝ)*base75 + (370740247166361/1884520000000000000000000000 : ℝ)*base77 + (217836576648818592557/919165207400000000000000000000000 : ℝ)*base78 + (311/500000000000000 : ℝ)*base87 + (311/500000000000000 : ℝ)*base89 + (189/500000000000000 : ℝ)*base90 + hcertificate_margin
  have ratio_s1_1 : (0 : ℝ) ≤ ((-93473/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(-93473/100000 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) := by
    have hcertificate_margin : (0 : ℝ) ≤ (562380665959901823316972808661/59515947179150000000000000000000000 : ℝ) := by norm_num
    linear_combination (116283804727/125000000000 : ℝ)*(base7) + (235169930883/500000000000 : ℝ)*(base33) + (700429/500000000000 : ℝ)*(base40) + (44635904111/40000000000 : ℝ)*(major_s1_0) + (1586237464541/1000000000000 : ℝ)*(major_s1_1) + (1586237464541/1000000000000 : ℝ)*(major_s1_2) + (4350973/125000000000 : ℝ)*(sp_s1_1) + (24071077/500000000000 : ℝ)*(sp_s1_2) + (128537/6250000000 : ℝ)*(sp_s1_13) + (1544223287167/1000000000000 : ℝ)*(sp_s1_14) + (1073831978183/1000000000000 : ℝ)*(sp_s1_15) + (67114705203/62500000000 : ℝ)*(sp_s1_16) + (988041975527/500000000000 : ℝ)*(sp_s1_20) + (8319717/500000000000 : ℝ)*(sp_s1_22) + (522917039579/500000000000 : ℝ)*(f.failure) + (1544223287167/1000000000000 : ℝ)*(f.sum) + (37688037270740517/631629775000000000000000000000 : ℝ)*base62 + (73415759920903/9608900000000000000000000000 : ℝ)*base64 + (334929004500087/9754900000000000000000000000 : ℝ)*base66 + (13013309957/161875000000000000000000 : ℝ)*base68 + (326829863449576215947/905408211400000000000000000000000 : ℝ)*base71 + (116073233796321/376904000000000000000000000 : ℝ)*base72 + (1976788707194053/2438725000000000000000000000 : ℝ)*base74 + (142611834427533/376904000000000000000000000 : ℝ)*base77 + (307375700395602168107/919165207400000000000000000000000 : ℝ)*base78 + (1/1000000000000 : ℝ)*base85 + (2989/6250000000000000 : ℝ)*base86 + (2989/6250000000000000 : ℝ)*base88 + (2989/6250000000000000 : ℝ)*base90 + hcertificate_margin
  have ratio_s1_2 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(91621/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(91621/100000 : ℝ)*X 1 2) := by
    have hcertificate_margin : (0 : ℝ) ≤ (823456729231093133696943482607/119031894358300000000000000000000000 : ℝ) := by norm_num
    linear_combination (26977889167/40000000000 : ℝ)*(base7) + (9884761/1000000000000 : ℝ)*(base15) + (43524542037/500000000000 : ℝ)*(base33) + (169911/1000000000000 : ℝ)*(base40) + (1052443336921/1000000000000 : ℝ)*(base43) + (168347/200000000000 : ℝ)*(base50) + (1526246918437/1000000000000 : ℝ)*(major_s1_0) + (56085266559/100000000000 : ℝ)*(major_s1_1) + (1613296002511/1000000000000 : ℝ)*(major_s1_2) + (5472937/500000000000 : ℝ)*(sp_s1_16) + (672090761/976562500 : ℝ)*(sp_s1_21) + (1653605307351/1000000000000 : ℝ)*(sp_s1_22) + (601160909317/1000000000000 : ℝ)*(sp_s1_23) + (1738121475253/1000000000000 : ℝ)*(sp_s1_27) + (531837123039/500000000000 : ℝ)*(f.failure) + (348132855237/200000000000 : ℝ)*(f.sum) + (38811494348865137/126325955000000000000000000000 : ℝ)*base62 + (2999230311052803/9608900000000000000000000000 : ℝ)*base64 + (26472731199613/48774500000000000000000000 : ℝ)*base67 + (67550815939/129500000000000000000000 : ℝ)*base68 + (189744523563842066521/905408211400000000000000000000000 : ℝ)*base71 + (3346876144641191/9422600000000000000000000000 : ℝ)*base72 + (700296074909137/975490000000000000000000000 : ℝ)*base74 + (3599524993154931/9422600000000000000000000000 : ℝ)*base77 + (185666183931061702201/919165207400000000000000000000000 : ℝ)*base79 + (1/1000000000000 : ℝ)*base83 + (1/1000000000000 : ℝ)*base85 + (2651/6250000000000000 : ℝ)*base87 + (2651/6250000000000000 : ℝ)*base89 + (2651/6250000000000000 : ℝ)*base91 + hcertificate_margin
  exact ⟨ratio_s1_0,ratio_s1_1,ratio_s1_2⟩

end HlawkaSchatten.DiagonalCutoff4

theorem solution (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (18959/12500 : ℝ) (187821/100000 : ℝ) (76617/100000 : ℝ) X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![true, false, true], ![true, false, true]])
    (hprev0 : (0 : ℝ) ≤ ((47113/50000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(47113/50000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-97549/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(-97549/100000 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(96089/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(96089/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((17147/20000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(17147/20000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-93473/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(-93473/100000 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(91621/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(91621/100000 : ℝ)*X 1 2) := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c304086_s1 p hpa hpb X hX hprev0

#print axioms solution
