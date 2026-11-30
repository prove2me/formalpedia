-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c310054_s1
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T22:26:25.437058+00:00
-- url     : https://prove2.me/submissions/c76487bc-25f2-4161-b29c-51b6a331f172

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
theorem collision_support_c310054_s1_s1_0 (p : ℝ) (hpa : (35/8 : ℝ) ≤ p) (hpb : p ≤ (71/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-12640271/500000000 : ℝ)*x 0 + (914582813/2000000000 : ℝ)*x 1 + (-3483309659/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (12640271/500000000 : ℝ)^71 ≤ (433623113163/50000000000000 : ℝ)^55 := by
    have hnat : (12640271 : ℕ)^71*50000000000000^55 ≤ 433623113163^55*500000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      12640271 500000000 433623113163 50000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (914582813/2000000000 : ℝ)^71 ≤ (18210006913319/50000000000000 : ℝ)^55 := by
    have hnat : (914582813 : ℕ)^71*50000000000000^55 ≤ 18210006913319^55*2000000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      914582813 2000000000 18210006913319 50000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3483309659/5000000000 : ℝ)^71 ≤ (31356369968349/50000000000000 : ℝ)^55 := by
    have hnat : (3483309659 : ℕ)^71*50000000000000^55 ≤ 31356369968349^55*5000000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3483309659 5000000000 31356369968349 50000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (71/16 : ℝ)) 71 55 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-12640271/500000000 : ℝ), (914582813/2000000000 : ℝ), (-3483309659/5000000000 : ℝ)] ![(433623113163/50000000000000 : ℝ), (18210006913319/50000000000000 : ℝ), (31356369968349/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-12640271/500000000 : ℝ)|^71 ≤ (433623113163/50000000000000 : ℝ)^55
        have hw : |(-12640271/500000000 : ℝ)|=(12640271/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(914582813/2000000000 : ℝ)|^71 ≤ (18210006913319/50000000000000 : ℝ)^55
        have hw : |(914582813/2000000000 : ℝ)|=(914582813/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-3483309659/5000000000 : ℝ)|^71 ≤ (31356369968349/50000000000000 : ℝ)^55
        have hw : |(-3483309659/5000000000 : ℝ)|=(3483309659/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c310054_s1_s1_1 (p : ℝ) (hpa : (35/8 : ℝ) ≤ p) (hpb : p ≤ (71/16 : ℝ)) (x : Fin 3 → ℝ) :
    (5860977437/10000000000 : ℝ)*x 0 + (-322960327/2000000000 : ℝ)*x 1 + (-989691499/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5860977437/10000000000 : ℝ)^71 ≤ (10034608269201/20000000000000 : ℝ)^55 := by
    have hnat : (5860977437 : ℕ)^71*20000000000000^55 ≤ 10034608269201^55*10000000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5860977437 10000000000 10034608269201 20000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (322960327/2000000000 : ℝ)^71 ≤ (9500661637809/100000000000000 : ℝ)^55 := by
    have hnat : (322960327 : ℕ)^71*100000000000000^55 ≤ 9500661637809^55*2000000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      322960327 2000000000 9500661637809 100000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (989691499/2000000000 : ℝ)^71 ≤ (40326297002063/100000000000000 : ℝ)^55 := by
    have hnat : (989691499 : ℕ)^71*100000000000000^55 ≤ 40326297002063^55*2000000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      989691499 2000000000 40326297002063 100000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (71/16 : ℝ)) 71 55 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5860977437/10000000000 : ℝ), (-322960327/2000000000 : ℝ), (-989691499/2000000000 : ℝ)] ![(10034608269201/20000000000000 : ℝ), (9500661637809/100000000000000 : ℝ), (40326297002063/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5860977437/10000000000 : ℝ)|^71 ≤ (10034608269201/20000000000000 : ℝ)^55
        have hw : |(5860977437/10000000000 : ℝ)|=(5860977437/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-322960327/2000000000 : ℝ)|^71 ≤ (9500661637809/100000000000000 : ℝ)^55
        have hw : |(-322960327/2000000000 : ℝ)|=(322960327/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-989691499/2000000000 : ℝ)|^71 ≤ (40326297002063/100000000000000 : ℝ)^55
        have hw : |(-989691499/2000000000 : ℝ)|=(989691499/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c310054_s1_s1_2 (p : ℝ) (hpa : (35/8 : ℝ) ≤ p) (hpb : p ≤ (71/16 : ℝ)) (x : Fin 3 → ℝ) :
    (5515868081/10000000000 : ℝ)*x 0 + (5459742681/10000000000 : ℝ)*x 1 + (694626937/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5515868081/10000000000 : ℝ)^71 ≤ (23196208370733/50000000000000 : ℝ)^55 := by
    have hnat : (5515868081 : ℕ)^71*50000000000000^55 ≤ 23196208370733^55*10000000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5515868081 10000000000 23196208370733 50000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5459742681/10000000000 : ℝ)^71 ≤ (11445985193093/25000000000000 : ℝ)^55 := by
    have hnat : (5459742681 : ℕ)^71*25000000000000^55 ≤ 11445985193093^55*10000000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5459742681 10000000000 11445985193093 25000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (694626937/5000000000 : ℝ)^71 ≤ (1955910618861/25000000000000 : ℝ)^55 := by
    have hnat : (694626937 : ℕ)^71*25000000000000^55 ≤ 1955910618861^55*5000000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      694626937 5000000000 1955910618861 25000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (71/16 : ℝ)) 71 55 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5515868081/10000000000 : ℝ), (5459742681/10000000000 : ℝ), (694626937/5000000000 : ℝ)] ![(23196208370733/50000000000000 : ℝ), (11445985193093/25000000000000 : ℝ), (1955910618861/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5515868081/10000000000 : ℝ)|^71 ≤ (23196208370733/50000000000000 : ℝ)^55
        have hw : |(5515868081/10000000000 : ℝ)|=(5515868081/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5459742681/10000000000 : ℝ)|^71 ≤ (11445985193093/25000000000000 : ℝ)^55
        have hw : |(5459742681/10000000000 : ℝ)|=(5459742681/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(694626937/5000000000 : ℝ)|^71 ≤ (1955910618861/25000000000000 : ℝ)^55
        have hw : |(694626937/5000000000 : ℝ)|=(694626937/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c310054_s1_s1_7 (p : ℝ) (hpa : (35/8 : ℝ) ≤ p) (hpb : p ≤ (71/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-262473861/10000000000 : ℝ)*x 0 + (47567899/200000000 : ℝ)*x 1 + (-8690491187/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (262473861/10000000000 : ℝ)^71 ≤ (455149245321/50000000000000 : ℝ)^55 := by
    have hnat : (262473861 : ℕ)^71*50000000000000^55 ≤ 455149245321^55*10000000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      262473861 10000000000 455149245321 50000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (47567899/200000000 : ℝ)^71 ≤ (7830857414129/50000000000000 : ℝ)^55 := by
    have hnat : (47567899 : ℕ)^71*50000000000000^55 ≤ 7830857414129^55*200000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      47567899 200000000 7830857414129 50000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (8690491187/10000000000 : ℝ)^71 ≤ (5214249166531/6250000000000 : ℝ)^55 := by
    have hnat : (8690491187 : ℕ)^71*6250000000000^55 ≤ 5214249166531^55*10000000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      8690491187 10000000000 5214249166531 6250000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (71/16 : ℝ)) 71 55 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-262473861/10000000000 : ℝ), (47567899/200000000 : ℝ), (-8690491187/10000000000 : ℝ)] ![(455149245321/50000000000000 : ℝ), (7830857414129/50000000000000 : ℝ), (5214249166531/6250000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-262473861/10000000000 : ℝ)|^71 ≤ (455149245321/50000000000000 : ℝ)^55
        have hw : |(-262473861/10000000000 : ℝ)|=(262473861/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(47567899/200000000 : ℝ)|^71 ≤ (7830857414129/50000000000000 : ℝ)^55
        have hw : |(47567899/200000000 : ℝ)|=(47567899/200000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-8690491187/10000000000 : ℝ)|^71 ≤ (5214249166531/6250000000000 : ℝ)^55
        have hw : |(-8690491187/10000000000 : ℝ)|=(8690491187/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c310054_s1_s1_8 (p : ℝ) (hpa : (35/8 : ℝ) ≤ p) (hpb : p ≤ (71/16 : ℝ)) (x : Fin 3 → ℝ) :
    (127285813/312500000 : ℝ)*x 0 + (-5799951/78125000 : ℝ)*x 1 + (-7175466861/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (127285813/312500000 : ℝ)^71 ≤ (31365705756349/100000000000000 : ℝ)^55 := by
    have hnat : (127285813 : ℕ)^71*100000000000000^55 ≤ 31365705756349^55*312500000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      127285813 312500000 31365705756349 100000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5799951/78125000 : ℝ)^71 ≤ (3484107475391/100000000000000 : ℝ)^55 := by
    have hnat : (5799951 : ℕ)^71*100000000000000^55 ≤ 3484107475391^55*78125000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5799951 78125000 3484107475391 100000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (7175466861/10000000000 : ℝ)^71 ≤ (65150186762953/100000000000000 : ℝ)^55 := by
    have hnat : (7175466861 : ℕ)^71*100000000000000^55 ≤ 65150186762953^55*10000000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      7175466861 10000000000 65150186762953 100000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (71/16 : ℝ)) 71 55 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(127285813/312500000 : ℝ), (-5799951/78125000 : ℝ), (-7175466861/10000000000 : ℝ)] ![(31365705756349/100000000000000 : ℝ), (3484107475391/100000000000000 : ℝ), (65150186762953/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(127285813/312500000 : ℝ)|^71 ≤ (31365705756349/100000000000000 : ℝ)^55
        have hw : |(127285813/312500000 : ℝ)|=(127285813/312500000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-5799951/78125000 : ℝ)|^71 ≤ (3484107475391/100000000000000 : ℝ)^55
        have hw : |(-5799951/78125000 : ℝ)|=(5799951/78125000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-7175466861/10000000000 : ℝ)|^71 ≤ (65150186762953/100000000000000 : ℝ)^55
        have hw : |(-7175466861/10000000000 : ℝ)|=(7175466861/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c310054_s1_s1_9 (p : ℝ) (hpa : (35/8 : ℝ) ≤ p) (hpb : p ≤ (71/16 : ℝ)) (x : Fin 3 → ℝ) :
    (881746787/2500000000 : ℝ)*x 0 + (7802843143/10000000000 : ℝ)*x 1 + (357981299/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (881746787/2500000000 : ℝ)^71 ≤ (3255738862047/12500000000000 : ℝ)^55 := by
    have hnat : (881746787 : ℕ)^71*12500000000000^55 ≤ 3255738862047^55*2500000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      881746787 2500000000 3255738862047 12500000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (7802843143/10000000000 : ℝ)^71 ≤ (18148814742833/25000000000000 : ℝ)^55 := by
    have hnat : (7802843143 : ℕ)^71*25000000000000^55 ≤ 18148814742833^55*10000000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      7802843143 10000000000 18148814742833 25000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (357981299/10000000000 : ℝ)^71 ≤ (679415061197/50000000000000 : ℝ)^55 := by
    have hnat : (357981299 : ℕ)^71*50000000000000^55 ≤ 679415061197^55*10000000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      357981299 10000000000 679415061197 50000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (71/16 : ℝ)) 71 55 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(881746787/2500000000 : ℝ), (7802843143/10000000000 : ℝ), (357981299/10000000000 : ℝ)] ![(3255738862047/12500000000000 : ℝ), (18148814742833/25000000000000 : ℝ), (679415061197/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(881746787/2500000000 : ℝ)|^71 ≤ (3255738862047/12500000000000 : ℝ)^55
        have hw : |(881746787/2500000000 : ℝ)|=(881746787/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(7802843143/10000000000 : ℝ)|^71 ≤ (18148814742833/25000000000000 : ℝ)^55
        have hw : |(7802843143/10000000000 : ℝ)|=(7802843143/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(357981299/10000000000 : ℝ)|^71 ≤ (679415061197/50000000000000 : ℝ)^55
        have hw : |(357981299/10000000000 : ℝ)|=(357981299/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c310054_s1_s1_13 (p : ℝ) (hpa : (35/8 : ℝ) ≤ p) (hpb : p ≤ (71/16 : ℝ)) (x : Fin 3 → ℝ) :
    (3811802109/10000000000 : ℝ)*x 0 + (3750465541/5000000000 : ℝ)*x 1 + (-10464141/200000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (3811802109/10000000000 : ℝ)^71 ≤ (28792366096199/100000000000000 : ℝ)^55 := by
    have hnat : (3811802109 : ℕ)^71*100000000000000^55 ≤ 28792366096199^55*10000000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3811802109 10000000000 28792366096199 100000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3750465541/5000000000 : ℝ)^71 ≤ (68989825167567/100000000000000 : ℝ)^55 := by
    have hnat : (3750465541 : ℕ)^71*100000000000000^55 ≤ 68989825167567^55*5000000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3750465541 5000000000 68989825167567 100000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (10464141/200000000 : ℝ)^71 ≤ (554452178357/25000000000000 : ℝ)^55 := by
    have hnat : (10464141 : ℕ)^71*25000000000000^55 ≤ 554452178357^55*200000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      10464141 200000000 554452178357 25000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (71/16 : ℝ)) 71 55 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(3811802109/10000000000 : ℝ), (3750465541/5000000000 : ℝ), (-10464141/200000000 : ℝ)] ![(28792366096199/100000000000000 : ℝ), (68989825167567/100000000000000 : ℝ), (554452178357/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(3811802109/10000000000 : ℝ)|^71 ≤ (28792366096199/100000000000000 : ℝ)^55
        have hw : |(3811802109/10000000000 : ℝ)|=(3811802109/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3750465541/5000000000 : ℝ)|^71 ≤ (68989825167567/100000000000000 : ℝ)^55
        have hw : |(3750465541/5000000000 : ℝ)|=(3750465541/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-10464141/200000000 : ℝ)|^71 ≤ (554452178357/25000000000000 : ℝ)^55
        have hw : |(-10464141/200000000 : ℝ)|=(10464141/200000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c310054_s1_s1_14 (p : ℝ) (hpa : (35/8 : ℝ) ≤ p) (hpb : p ≤ (71/16 : ℝ)) (x : Fin 3 → ℝ) :
    (210997/10000000000 : ℝ)*x 0 + (128779039/500000000 : ℝ)*x 1 + (-1078376583/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (210997/10000000000 : ℝ)^71 ≤ (92058893/100000000000000 : ℝ)^55 := by
    have hnat : (210997 : ℕ)^71*100000000000000^55 ≤ 92058893^55*10000000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      210997 10000000000 92058893 100000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (128779039/500000000 : ℝ)^71 ≤ (17357749177429/100000000000000 : ℝ)^55 := by
    have hnat : (128779039 : ℕ)^71*100000000000000^55 ≤ 17357749177429^55*500000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      128779039 500000000 17357749177429 100000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1078376583/1250000000 : ℝ)^71 ≤ (82642158755057/100000000000000 : ℝ)^55 := by
    have hnat : (1078376583 : ℕ)^71*100000000000000^55 ≤ 82642158755057^55*1250000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1078376583 1250000000 82642158755057 100000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (71/16 : ℝ)) 71 55 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(210997/10000000000 : ℝ), (128779039/500000000 : ℝ), (-1078376583/1250000000 : ℝ)] ![(92058893/100000000000000 : ℝ), (17357749177429/100000000000000 : ℝ), (82642158755057/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(210997/10000000000 : ℝ)|^71 ≤ (92058893/100000000000000 : ℝ)^55
        have hw : |(210997/10000000000 : ℝ)|=(210997/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(128779039/500000000 : ℝ)|^71 ≤ (17357749177429/100000000000000 : ℝ)^55
        have hw : |(128779039/500000000 : ℝ)|=(128779039/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1078376583/1250000000 : ℝ)|^71 ≤ (82642158755057/100000000000000 : ℝ)^55
        have hw : |(-1078376583/1250000000 : ℝ)|=(1078376583/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c310054_s1_s1_15 (p : ℝ) (hpa : (35/8 : ℝ) ≤ p) (hpb : p ≤ (71/16 : ℝ)) (x : Fin 3 → ℝ) :
    (1655963791/5000000000 : ℝ)*x 0 + (-1002214781/5000000000 : ℝ)*x 1 + (-3514021251/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1655963791/5000000000 : ℝ)^71 ≤ (12007096125251/50000000000000 : ℝ)^55 := by
    have hnat : (1655963791 : ℕ)^71*50000000000000^55 ≤ 12007096125251^55*5000000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1655963791 5000000000 12007096125251 50000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1002214781/5000000000 : ℝ)^71 ≤ (1255837875947/10000000000000 : ℝ)^55 := by
    have hnat : (1002214781 : ℕ)^71*10000000000000^55 ≤ 1255837875947^55*5000000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1002214781 5000000000 1255837875947 10000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3514021251/5000000000 : ℝ)^71 ≤ (31713714491531/50000000000000 : ℝ)^55 := by
    have hnat : (3514021251 : ℕ)^71*50000000000000^55 ≤ 31713714491531^55*5000000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3514021251 5000000000 31713714491531 50000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (71/16 : ℝ)) 71 55 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1655963791/5000000000 : ℝ), (-1002214781/5000000000 : ℝ), (-3514021251/5000000000 : ℝ)] ![(12007096125251/50000000000000 : ℝ), (1255837875947/10000000000000 : ℝ), (31713714491531/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1655963791/5000000000 : ℝ)|^71 ≤ (12007096125251/50000000000000 : ℝ)^55
        have hw : |(1655963791/5000000000 : ℝ)|=(1655963791/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1002214781/5000000000 : ℝ)|^71 ≤ (1255837875947/10000000000000 : ℝ)^55
        have hw : |(-1002214781/5000000000 : ℝ)|=(1002214781/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-3514021251/5000000000 : ℝ)|^71 ≤ (31713714491531/50000000000000 : ℝ)^55
        have hw : |(-3514021251/5000000000 : ℝ)|=(3514021251/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c310054_s1_s1_16 (p : ℝ) (hpa : (35/8 : ℝ) ≤ p) (hpb : p ≤ (71/16 : ℝ)) (x : Fin 3 → ℝ) :
    (3900547531/5000000000 : ℝ)*x 0 + (3159302937/10000000000 : ℝ)*x 1 + (956211103/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (3900547531/5000000000 : ℝ)^71 ≤ (907178310179/1250000000000 : ℝ)^55 := by
    have hnat : (3900547531 : ℕ)^71*1250000000000^55 ≤ 907178310179^55*5000000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3900547531 5000000000 907178310179 1250000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3159302937/10000000000 : ℝ)^71 ≤ (22595284962783/100000000000000 : ℝ)^55 := by
    have hnat : (3159302937 : ℕ)^71*100000000000000^55 ≤ 22595284962783^55*10000000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3159302937 10000000000 22595284962783 100000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (956211103/10000000000 : ℝ)^71 ≤ (4830450207283/100000000000000 : ℝ)^55 := by
    have hnat : (956211103 : ℕ)^71*100000000000000^55 ≤ 4830450207283^55*10000000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      956211103 10000000000 4830450207283 100000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (71/16 : ℝ)) 71 55 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(3900547531/5000000000 : ℝ), (3159302937/10000000000 : ℝ), (956211103/10000000000 : ℝ)] ![(907178310179/1250000000000 : ℝ), (22595284962783/100000000000000 : ℝ), (4830450207283/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(3900547531/5000000000 : ℝ)|^71 ≤ (907178310179/1250000000000 : ℝ)^55
        have hw : |(3900547531/5000000000 : ℝ)|=(3900547531/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3159302937/10000000000 : ℝ)|^71 ≤ (22595284962783/100000000000000 : ℝ)^55
        have hw : |(3159302937/10000000000 : ℝ)|=(3159302937/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(956211103/10000000000 : ℝ)|^71 ≤ (4830450207283/100000000000000 : ℝ)^55
        have hw : |(956211103/10000000000 : ℝ)|=(956211103/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c310054_s1_s1_20 (p : ℝ) (hpa : (35/8 : ℝ) ≤ p) (hpb : p ≤ (71/16 : ℝ)) (x : Fin 3 → ℝ) :
    (719234581/1000000000 : ℝ)*x 0 + (1905662549/5000000000 : ℝ)*x 1 + (-555603783/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (719234581/1000000000 : ℝ)^71 ≤ (65348090980757/100000000000000 : ℝ)^55 := by
    have hnat : (719234581 : ℕ)^71*100000000000000^55 ≤ 65348090980757^55*1000000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      719234581 1000000000 65348090980757 100000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1905662549/5000000000 : ℝ)^71 ≤ (5757542983217/20000000000000 : ℝ)^55 := by
    have hnat : (1905662549 : ℕ)^71*20000000000000^55 ≤ 5757542983217^55*5000000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1905662549 5000000000 5757542983217 20000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (555603783/5000000000 : ℝ)^71 ≤ (2932097044741/50000000000000 : ℝ)^55 := by
    have hnat : (555603783 : ℕ)^71*50000000000000^55 ≤ 2932097044741^55*5000000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      555603783 5000000000 2932097044741 50000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (71/16 : ℝ)) 71 55 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(719234581/1000000000 : ℝ), (1905662549/5000000000 : ℝ), (-555603783/5000000000 : ℝ)] ![(65348090980757/100000000000000 : ℝ), (5757542983217/20000000000000 : ℝ), (2932097044741/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(719234581/1000000000 : ℝ)|^71 ≤ (65348090980757/100000000000000 : ℝ)^55
        have hw : |(719234581/1000000000 : ℝ)|=(719234581/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1905662549/5000000000 : ℝ)|^71 ≤ (5757542983217/20000000000000 : ℝ)^55
        have hw : |(1905662549/5000000000 : ℝ)|=(1905662549/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-555603783/5000000000 : ℝ)|^71 ≤ (2932097044741/50000000000000 : ℝ)^55
        have hw : |(-555603783/5000000000 : ℝ)|=(555603783/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c310054_s1_s1_21 (p : ℝ) (hpa : (35/8 : ℝ) ≤ p) (hpb : p ≤ (71/16 : ℝ)) (x : Fin 3 → ℝ) :
    (13528529/10000000000 : ℝ)*x 0 + (1239877257/2000000000 : ℝ)*x 1 + (-1096611013/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (13528529/10000000000 : ℝ)^71 ≤ (1980182829/10000000000000 : ℝ)^55 := by
    have hnat : (13528529 : ℕ)^71*10000000000000^55 ≤ 1980182829^55*10000000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      13528529 10000000000 1980182829 10000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1239877257/2000000000 : ℝ)^71 ≤ (53943739165837/100000000000000 : ℝ)^55 := by
    have hnat : (1239877257 : ℕ)^71*100000000000000^55 ≤ 53943739165837^55*2000000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1239877257 2000000000 53943739165837 100000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1096611013/2000000000 : ℝ)^71 ≤ (23018229495351/50000000000000 : ℝ)^55 := by
    have hnat : (1096611013 : ℕ)^71*50000000000000^55 ≤ 23018229495351^55*2000000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1096611013 2000000000 23018229495351 50000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (71/16 : ℝ)) 71 55 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(13528529/10000000000 : ℝ), (1239877257/2000000000 : ℝ), (-1096611013/2000000000 : ℝ)] ![(1980182829/10000000000000 : ℝ), (53943739165837/100000000000000 : ℝ), (23018229495351/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(13528529/10000000000 : ℝ)|^71 ≤ (1980182829/10000000000000 : ℝ)^55
        have hw : |(13528529/10000000000 : ℝ)|=(13528529/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1239877257/2000000000 : ℝ)|^71 ≤ (53943739165837/100000000000000 : ℝ)^55
        have hw : |(1239877257/2000000000 : ℝ)|=(1239877257/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1096611013/2000000000 : ℝ)|^71 ≤ (23018229495351/50000000000000 : ℝ)^55
        have hw : |(-1096611013/2000000000 : ℝ)|=(1096611013/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c310054_s1_s1_22 (p : ℝ) (hpa : (35/8 : ℝ) ≤ p) (hpb : p ≤ (71/16 : ℝ)) (x : Fin 3 → ℝ) :
    (388290027/500000000 : ℝ)*x 0 + (-1646632503/10000000000 : ℝ)*x 1 + (-1330600791/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (388290027/500000000 : ℝ)^71 ≤ (72150676629811/100000000000000 : ℝ)^55 := by
    have hnat : (388290027 : ℕ)^71*100000000000000^55 ≤ 72150676629811^55*500000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      388290027 500000000 72150676629811 100000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1646632503/10000000000 : ℝ)^71 ≤ (9743108461111/100000000000000 : ℝ)^55 := by
    have hnat : (1646632503 : ℕ)^71*100000000000000^55 ≤ 9743108461111^55*10000000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1646632503 10000000000 9743108461111 100000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1330600791/5000000000 : ℝ)^71 ≤ (18106214895457/100000000000000 : ℝ)^55 := by
    have hnat : (1330600791 : ℕ)^71*100000000000000^55 ≤ 18106214895457^55*5000000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1330600791 5000000000 18106214895457 100000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (71/16 : ℝ)) 71 55 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(388290027/500000000 : ℝ), (-1646632503/10000000000 : ℝ), (-1330600791/5000000000 : ℝ)] ![(72150676629811/100000000000000 : ℝ), (9743108461111/100000000000000 : ℝ), (18106214895457/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(388290027/500000000 : ℝ)|^71 ≤ (72150676629811/100000000000000 : ℝ)^55
        have hw : |(388290027/500000000 : ℝ)|=(388290027/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1646632503/10000000000 : ℝ)|^71 ≤ (9743108461111/100000000000000 : ℝ)^55
        have hw : |(-1646632503/10000000000 : ℝ)|=(1646632503/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1330600791/5000000000 : ℝ)|^71 ≤ (18106214895457/100000000000000 : ℝ)^55
        have hw : |(-1330600791/5000000000 : ℝ)|=(1330600791/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c310054_s1_s1_23 (p : ℝ) (hpa : (35/8 : ℝ) ≤ p) (hpb : p ≤ (71/16 : ℝ)) (x : Fin 3 → ℝ) :
    (3405367577/10000000000 : ℝ)*x 0 + (6568647431/10000000000 : ℝ)*x 1 + (2532123991/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (3405367577/10000000000 : ℝ)^71 ≤ (24892370150001/100000000000000 : ℝ)^55 := by
    have hnat : (3405367577 : ℕ)^71*100000000000000^55 ≤ 24892370150001^55*10000000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3405367577 10000000000 24892370150001 100000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (6568647431/10000000000 : ℝ)^71 ≤ (29063509231761/50000000000000 : ℝ)^55 := by
    have hnat : (6568647431 : ℕ)^71*50000000000000^55 ≤ 29063509231761^55*10000000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6568647431 10000000000 29063509231761 50000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2532123991/10000000000 : ℝ)^71 ≤ (8490305682229/50000000000000 : ℝ)^55 := by
    have hnat : (2532123991 : ℕ)^71*50000000000000^55 ≤ 8490305682229^55*10000000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2532123991 10000000000 8490305682229 50000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (71/16 : ℝ)) 71 55 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(3405367577/10000000000 : ℝ), (6568647431/10000000000 : ℝ), (2532123991/10000000000 : ℝ)] ![(24892370150001/100000000000000 : ℝ), (29063509231761/50000000000000 : ℝ), (8490305682229/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(3405367577/10000000000 : ℝ)|^71 ≤ (24892370150001/100000000000000 : ℝ)^55
        have hw : |(3405367577/10000000000 : ℝ)|=(3405367577/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(6568647431/10000000000 : ℝ)|^71 ≤ (29063509231761/50000000000000 : ℝ)^55
        have hw : |(6568647431/10000000000 : ℝ)|=(6568647431/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2532123991/10000000000 : ℝ)|^71 ≤ (8490305682229/50000000000000 : ℝ)^55
        have hw : |(2532123991/10000000000 : ℝ)|=(2532123991/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c310054_s1_s1_27 (p : ℝ) (hpa : (35/8 : ℝ) ≤ p) (hpb : p ≤ (71/16 : ℝ)) (x : Fin 3 → ℝ) :
    (7138005153/10000000000 : ℝ)*x 0 + (1800504947/5000000000 : ℝ)*x 1 + (-185764663/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (7138005153/10000000000 : ℝ)^71 ≤ (32355717738011/50000000000000 : ℝ)^55 := by
    have hnat : (7138005153 : ℕ)^71*50000000000000^55 ≤ 32355717738011^55*10000000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      7138005153 10000000000 32355717738011 50000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1800504947/5000000000 : ℝ)^71 ≤ (5350743232913/20000000000000 : ℝ)^55 := by
    have hnat : (1800504947 : ℕ)^71*20000000000000^55 ≤ 5350743232913^55*5000000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1800504947 5000000000 5350743232913 20000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (185764663/1250000000 : ℝ)^71 ≤ (426742417099/5000000000000 : ℝ)^55 := by
    have hnat : (185764663 : ℕ)^71*5000000000000^55 ≤ 426742417099^55*1250000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      185764663 1250000000 426742417099 5000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (71/16 : ℝ)) 71 55 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(7138005153/10000000000 : ℝ), (1800504947/5000000000 : ℝ), (-185764663/1250000000 : ℝ)] ![(32355717738011/50000000000000 : ℝ), (5350743232913/20000000000000 : ℝ), (426742417099/5000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(7138005153/10000000000 : ℝ)|^71 ≤ (32355717738011/50000000000000 : ℝ)^55
        have hw : |(7138005153/10000000000 : ℝ)|=(7138005153/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1800504947/5000000000 : ℝ)|^71 ≤ (5350743232913/20000000000000 : ℝ)^55
        have hw : |(1800504947/5000000000 : ℝ)|=(1800504947/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-185764663/1250000000 : ℝ)|^71 ≤ (426742417099/5000000000000 : ℝ)^55
        have hw : |(-185764663/1250000000 : ℝ)|=(185764663/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_c310054_s1 (p : ℝ) (hpa : (35/8 : ℝ) ≤ p) (hpb : p ≤ (71/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (161793/100000 : ℝ) (18111/10000 : ℝ) (2431/3125 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, false]])
    (hprev0 : (0 : ℝ) ≤ ((10709/12500 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(10709/12500 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(44241/50000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(44241/50000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-15701/20000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-15701/20000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((13847/20000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(13847/20000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(36617/50000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(36617/50000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-60771/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-60771/100000 : ℝ)*X 1 2) := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : RawLinearData _ _ X N P T := raw_linear_data (by linarith : (1 : ℝ) ≤ p) X hX.raw
  have bounds := raw_linear_data_bounds f (by norm_num)
  have main0 : (2431/3125 : ℝ)*P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.main 0
    change (2431/3125 : ℝ)*P 0 ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order0 : 0 ≤ ((1 : ℝ)*(X 1 2+X 2 2)) ∧ ((1 : ℝ)*(X 1 2+X 2 2)) ≤ ((1 : ℝ)*(X 1 1+X 2 1)) ∧ ((1 : ℝ)*(X 1 1+X 2 1)) ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.ordered 0
    change 0 ≤ ((1 : ℝ)*pair X 0 2) ∧ ((1 : ℝ)*pair X 0 2) ≤ ((1 : ℝ)*pair X 0 1) ∧ ((1 : ℝ)*pair X 0 1) ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main1 : (2431/3125 : ℝ)*P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.main 1
    change (2431/3125 : ℝ)*P 1 ≤ ((1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order1 : 0 ≤ ((-1 : ℝ)*(X 0 2+X 2 2)) ∧ ((-1 : ℝ)*(X 0 2+X 2 2)) ≤ ((1 : ℝ)*(X 0 0+X 2 0)) ∧ ((1 : ℝ)*(X 0 0+X 2 0)) ≤ ((1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.ordered 1
    change 0 ≤ ((-1 : ℝ)*pair X 1 2) ∧ ((-1 : ℝ)*pair X 1 2) ≤ ((1 : ℝ)*pair X 1 0) ∧ ((1 : ℝ)*pair X 1 0) ≤ ((1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main2 : (2431/3125 : ℝ)*P 2 ≤ ((-1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.main 2
    change (2431/3125 : ℝ)*P 2 ≤ ((-1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order2 : 0 ≤ ((1 : ℝ)*(X 0 1+X 1 1)) ∧ ((1 : ℝ)*(X 0 1+X 1 1)) ≤ ((1 : ℝ)*(X 0 0+X 1 0)) ∧ ((1 : ℝ)*(X 0 0+X 1 0)) ≤ ((-1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.ordered 2
    change 0 ≤ ((1 : ℝ)*pair X 2 1) ∧ ((1 : ℝ)*pair X 2 1) ≤ ((1 : ℝ)*pair X 2 0) ∧ ((1 : ℝ)*pair X 2 0) ≤ ((-1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have base7 : ((1 : ℝ)*T) ≤ (18111/10000 : ℝ) := by
    linarith only [f.Tcap]
  have base27 : ((1 : ℝ)*X 0 0+(1 : ℝ)*X 1 0+(1 : ℝ)*X 2 0+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    linarith only [(f.column 0).2]
  have base39 : ((-1 : ℝ)*X 1 2+(-1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order0.1]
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
  have s1_pow0 : (10709/12500 : ℝ) ^ (35/8 : ℝ) ≤ (25417932155041787691/50000000000000000000 : ℝ) := by
    have hpowers : (10709/12500 : ℝ)^35 ≤ (25417932155041787691/50000000000000000000 : ℝ)^8 := by
      have hnat : (10709 : ℕ)^35*50000000000000000000^8 ≤ 25417932155041787691^8*12500^35 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        10709 12500 25417932155041787691 50000000000000000000 35 8 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (10709/12500 : ℝ)) (X := (25417932155041787691/50000000000000000000 : ℝ)) (by norm_num) (by norm_num) 35 8 (by norm_num) hpowers
    exact h
  have s1_corner0a : (75417932155041787691/50000000000000000000 : ℝ) ≤ (343282035594217/312500000000000 : ℝ) ^ (35/8 : ℝ) := by
    have hpowers : (75417932155041787691/50000000000000000000 : ℝ)^8 ≤ (343282035594217/312500000000000 : ℝ)^35 := by
      have hnat : (75417932155041787691 : ℕ)^8*312500000000000^35 ≤ 343282035594217^35*50000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        75417932155041787691 50000000000000000000 343282035594217 312500000000000 8 35 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (343282035594217/312500000000000 : ℝ)) (X := (75417932155041787691/50000000000000000000 : ℝ)) (by norm_num) 35 8 (by norm_num) hpowers
    exact h
  have s1_corner0b : (50417932155041787691/25000000000000000000 : ℝ) ≤ (1467381909577501/1250000000000000 : ℝ) ^ (35/8 : ℝ) := by
    have hpowers : (50417932155041787691/25000000000000000000 : ℝ)^8 ≤ (1467381909577501/1250000000000000 : ℝ)^35 := by
      have hnat : (50417932155041787691 : ℕ)^8*1250000000000000^35 ≤ 1467381909577501^35*25000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50417932155041787691 25000000000000000000 1467381909577501 1250000000000000 8 35 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (1467381909577501/1250000000000000 : ℝ)) (X := (50417932155041787691/25000000000000000000 : ℝ)) (by norm_num) 35 8 (by norm_num) hpowers
    exact h
  have major_s1_0 : P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0))+(30782035594217/267725000000000 : ℝ)*((1 : ℝ)*(X 1 1+X 2 1))+(94253767200633/1070900000000000 : ℝ)*((1 : ℝ)*(X 1 2+X 2 2)) := by
    have hh := chart_majorant (a := (35/8 : ℝ)) (rho := (10709/12500 : ℝ)) (alpha := (30782035594217/267725000000000 : ℝ)) (beta := (94253767200633/1070900000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s1_pow0,s1_corner0a]) (by linarith only [s1_pow0,s1_corner0b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, false]] hX 0 (by
        change ((1 : ℝ)*pair X 0 1) ≤ (10709/12500 : ℝ)*((1 : ℝ)*pair X 0 0)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s0_0])
    change lpNorm p (pair X 0) ≤ ((1 : ℝ)*pair X 0 0)+(30782035594217/267725000000000 : ℝ)*((1 : ℝ)*pair X 0 1)+(94253767200633/1070900000000000 : ℝ)*((1 : ℝ)*pair X 0 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s1_pow1 : (44241/50000 : ℝ) ^ (35/8 : ℝ) ≤ (468360551277964277/800000000000000000 : ℝ) := by
    have hpowers : (44241/50000 : ℝ)^35 ≤ (468360551277964277/800000000000000000 : ℝ)^8 := by
      have hnat : (44241 : ℕ)^35*800000000000000000^8 ≤ 468360551277964277^8*50000^35 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        44241 50000 468360551277964277 800000000000000000 35 8 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (44241/50000 : ℝ)) (X := (468360551277964277/800000000000000000 : ℝ)) (by norm_num) (by norm_num) 35 8 (by norm_num) hpowers
    exact h
  have s1_corner1a : (1268360551277964277/800000000000000000 : ℝ) ≤ (11110898941304971/10000000000000000 : ℝ) ^ (35/8 : ℝ) := by
    have hpowers : (1268360551277964277/800000000000000000 : ℝ)^8 ≤ (11110898941304971/10000000000000000 : ℝ)^35 := by
      have hnat : (1268360551277964277 : ℕ)^8*10000000000000000^35 ≤ 11110898941304971^35*800000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1268360551277964277 800000000000000000 11110898941304971 10000000000000000 8 35 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (11110898941304971/10000000000000000 : ℝ)) (X := (1268360551277964277/800000000000000000 : ℝ)) (by norm_num) 35 8 (by norm_num) hpowers
    exact h
  have s1_corner1b : (868360551277964277/400000000000000000 : ℝ) ≤ (11938404983859333/10000000000000000 : ℝ) ^ (35/8 : ℝ) := by
    have hpowers : (868360551277964277/400000000000000000 : ℝ)^8 ≤ (11938404983859333/10000000000000000 : ℝ)^35 := by
      have hnat : (868360551277964277 : ℕ)^8*10000000000000000^35 ≤ 11938404983859333^35*400000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        868360551277964277 400000000000000000 11938404983859333 10000000000000000 8 35 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (11938404983859333/10000000000000000 : ℝ)) (X := (868360551277964277/400000000000000000 : ℝ)) (by norm_num) 35 8 (by norm_num) hpowers
    exact h
  have major_s1_1 : P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1))+(370299647101657/2949400000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 2 0))+(413753021277181/4424100000000000 : ℝ)*((-1 : ℝ)*(X 0 2+X 2 2)) := by
    have hh := chart_majorant (a := (35/8 : ℝ)) (rho := (44241/50000 : ℝ)) (alpha := (370299647101657/2949400000000000 : ℝ)) (beta := (413753021277181/4424100000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s1_pow1,s1_corner1a]) (by linarith only [s1_pow1,s1_corner1b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, false]] hX 1 (by
        change ((1 : ℝ)*pair X 1 0) ≤ (44241/50000 : ℝ)*((1 : ℝ)*pair X 1 1)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s0_1])
    change lpNorm p (pair X 1) ≤ ((1 : ℝ)*pair X 1 1)+(370299647101657/2949400000000000 : ℝ)*((1 : ℝ)*pair X 1 0)+(413753021277181/4424100000000000 : ℝ)*((-1 : ℝ)*pair X 1 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s1_pow2 : (15701/20000 : ℝ) ^ (35/8 : ℝ) ≤ (34687720883029870933/100000000000000000000 : ℝ) := by
    have hpowers : (15701/20000 : ℝ)^35 ≤ (34687720883029870933/100000000000000000000 : ℝ)^8 := by
      have hnat : (15701 : ℕ)^35*100000000000000000000^8 ≤ 34687720883029870933^8*20000^35 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        15701 20000 34687720883029870933 100000000000000000000 35 8 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (15701/20000 : ℝ)) (X := (34687720883029870933/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 35 8 (by norm_num) hpowers
    exact h
  have s1_corner2a : (134687720883029870933/100000000000000000000 : ℝ) ≤ (2676089877682741/2500000000000000 : ℝ) ^ (35/8 : ℝ) := by
    have hpowers : (134687720883029870933/100000000000000000000 : ℝ)^8 ≤ (2676089877682741/2500000000000000 : ℝ)^35 := by
      have hnat : (134687720883029870933 : ℕ)^8*2500000000000000^35 ≤ 2676089877682741^35*100000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        134687720883029870933 100000000000000000000 2676089877682741 2500000000000000 8 35 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2676089877682741/2500000000000000 : ℝ)) (X := (134687720883029870933/100000000000000000000 : ℝ)) (by norm_num) 35 8 (by norm_num) hpowers
    exact h
  have s1_corner2b : (84687720883029870933/50000000000000000000 : ℝ) ≤ (11279988898289931/10000000000000000 : ℝ) ^ (35/8 : ℝ) := by
    have hpowers : (84687720883029870933/50000000000000000000 : ℝ)^8 ≤ (11279988898289931/10000000000000000 : ℝ)^35 := by
      have hnat : (84687720883029870933 : ℕ)^8*10000000000000000^35 ≤ 11279988898289931^35*50000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        84687720883029870933 50000000000000000000 11279988898289931 10000000000000000 8 35 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (11279988898289931/10000000000000000 : ℝ)) (X := (84687720883029870933/50000000000000000000 : ℝ)) (by norm_num) 35 8 (by norm_num) hpowers
    exact h
  have major_s1_2 : P 2 ≤ ((-1 : ℝ)*(X 0 2+X 1 2))+(176089877682741/1962625000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 1 0))+(82232769651281/1121500000000000 : ℝ)*((1 : ℝ)*(X 0 1+X 1 1)) := by
    have hh := chart_majorant (a := (35/8 : ℝ)) (rho := (15701/20000 : ℝ)) (alpha := (176089877682741/1962625000000000 : ℝ)) (beta := (82232769651281/1121500000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s1_pow2,s1_corner2a]) (by linarith only [s1_pow2,s1_corner2b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, false]] hX 2 (by
        change ((1 : ℝ)*pair X 2 0) ≤ (15701/20000 : ℝ)*((-1 : ℝ)*pair X 2 2)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s0_2])
    change lpNorm p (pair X 2) ≤ ((-1 : ℝ)*pair X 2 2)+(176089877682741/1962625000000000 : ℝ)*((1 : ℝ)*pair X 2 0)+(82232769651281/1121500000000000 : ℝ)*((1 : ℝ)*pair X 2 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have sp_s1_0 : ((-12640271/500000000 : ℝ)*X 0 0+(914582813/2000000000 : ℝ)*X 0 1+(-3483309659/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c310054_s1_s1_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_1 : ((5860977437/10000000000 : ℝ)*X 1 0+(-322960327/2000000000 : ℝ)*X 1 1+(-989691499/2000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c310054_s1_s1_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_2 : ((5515868081/10000000000 : ℝ)*X 2 0+(5459742681/10000000000 : ℝ)*X 2 1+(694626937/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c310054_s1_s1_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_7 : ((-262473861/10000000000 : ℝ)*X 0 0+(47567899/200000000 : ℝ)*X 0 1+(-8690491187/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c310054_s1_s1_7 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_8 : ((127285813/312500000 : ℝ)*X 1 0+(-5799951/78125000 : ℝ)*X 1 1+(-7175466861/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c310054_s1_s1_8 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_9 : ((881746787/2500000000 : ℝ)*X 2 0+(7802843143/10000000000 : ℝ)*X 2 1+(357981299/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c310054_s1_s1_9 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_13 : ((3811802109/10000000000 : ℝ)*X 0 0+(3750465541/5000000000 : ℝ)*X 0 1+(-10464141/200000000 : ℝ)*X 0 2+(3811802109/10000000000 : ℝ)*X 1 0+(3750465541/5000000000 : ℝ)*X 1 1+(-10464141/200000000 : ℝ)*X 1 2+(3811802109/10000000000 : ℝ)*X 2 0+(3750465541/5000000000 : ℝ)*X 2 1+(-10464141/200000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c310054_s1_s1_13 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_14 : ((210997/10000000000 : ℝ)*X 0 0+(128779039/500000000 : ℝ)*X 0 1+(-1078376583/1250000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c310054_s1_s1_14 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_15 : ((1655963791/5000000000 : ℝ)*X 1 0+(-1002214781/5000000000 : ℝ)*X 1 1+(-3514021251/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c310054_s1_s1_15 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_16 : ((3900547531/5000000000 : ℝ)*X 2 0+(3159302937/10000000000 : ℝ)*X 2 1+(956211103/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c310054_s1_s1_16 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_20 : ((719234581/1000000000 : ℝ)*X 0 0+(1905662549/5000000000 : ℝ)*X 0 1+(-555603783/5000000000 : ℝ)*X 0 2+(719234581/1000000000 : ℝ)*X 1 0+(1905662549/5000000000 : ℝ)*X 1 1+(-555603783/5000000000 : ℝ)*X 1 2+(719234581/1000000000 : ℝ)*X 2 0+(1905662549/5000000000 : ℝ)*X 2 1+(-555603783/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c310054_s1_s1_20 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_21 : ((13528529/10000000000 : ℝ)*X 0 0+(1239877257/2000000000 : ℝ)*X 0 1+(-1096611013/2000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c310054_s1_s1_21 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_22 : ((388290027/500000000 : ℝ)*X 1 0+(-1646632503/10000000000 : ℝ)*X 1 1+(-1330600791/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c310054_s1_s1_22 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_23 : ((3405367577/10000000000 : ℝ)*X 2 0+(6568647431/10000000000 : ℝ)*X 2 1+(2532123991/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c310054_s1_s1_23 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_27 : ((7138005153/10000000000 : ℝ)*X 0 0+(1800504947/5000000000 : ℝ)*X 0 1+(-185764663/1250000000 : ℝ)*X 0 2+(7138005153/10000000000 : ℝ)*X 1 0+(1800504947/5000000000 : ℝ)*X 1 1+(-185764663/1250000000 : ℝ)*X 1 2+(7138005153/10000000000 : ℝ)*X 2 0+(1800504947/5000000000 : ℝ)*X 2 1+(-185764663/1250000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c310054_s1_s1_27 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have ratio_s1_0 : (0 : ℝ) ≤ ((13847/20000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(13847/20000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (70110137855095681411742823/21017751125000000000000000000000 : ℝ) := by norm_num
    linear_combination (580822791791/1000000000000 : ℝ)*(base7) + (1496450227/1000000000000 : ℝ)*(base39) + (199304898523/1000000000000 : ℝ)*(base60) + (490670105187/250000000000 : ℝ)*(major_s1_0) + (490670105187/250000000000 : ℝ)*(major_s1_1) + (490670105187/250000000000 : ℝ)*(major_s1_2) + (713713/1000000000000 : ℝ)*(sp_s1_0) + (401377/100000000000 : ℝ)*(sp_s1_1) + (2361559004477/1000000000000 : ℝ)*(sp_s1_7) + (590407956079/250000000000 : ℝ)*(sp_s1_8) + (118081708693/50000000000 : ℝ)*(sp_s1_9) + (896951981937/500000000000 : ℝ)*(sp_s1_13) + (76119897/1000000000000 : ℝ)*(sp_s1_14) + (832113/500000000000 : ℝ)*(sp_s1_23) + (1213081172083/1000000000000 : ℝ)*(f.failure) + (1180817919043/500000000000 : ℝ)*(f.sum) + (8986193309638714037/57885661750000000000000000000000 : ℝ)*base63 + (193573345685631/560750000000000000000000000 : ℝ)*base64 + (706944609543237/737350000000000000000000000 : ℝ)*base67 + (28322445260059/981312500000000000000000000 : ℝ)*base69 + (223371917367170819/1501267937500000000000000000000 : ℝ)*base71 + (8532584613603/133862500000000000000000000 : ℝ)*base73 + (70925795240921/737350000000000000000000000 : ℝ)*base74 + (22863897686101/267725000000000000000000000 : ℝ)*base77 + (821676678221638049/3948140575000000000000000000000 : ℝ)*base78 + (1/1000000000000 : ℝ)*base81 + (24819/100000000000000000 : ℝ)*base87 + (24819/100000000000000000 : ℝ)*base89 + (24819/100000000000000000 : ℝ)*base91 + hcertificate_margin
  have ratio_s1_1 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(36617/50000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(36617/50000 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (34791214339344524113858026013/8855679309725000000000000000000000 : ℝ) := by norm_num
    linear_combination (81946801491/100000000000 : ℝ)*(base7) + (116171/1000000000000 : ℝ)*(base39) + (49390701419/1000000000000 : ℝ)*(base60) + (401236921121/200000000000 : ℝ)*(major_s1_0) + (401236921121/200000000000 : ℝ)*(major_s1_1) + (401236921121/200000000000 : ℝ)*(major_s1_2) + (2034513/1000000000000 : ℝ)*(sp_s1_0) + (2776169/1000000000000 : ℝ)*(sp_s1_1) + (6131869/500000000000 : ℝ)*(sp_s1_8) + (284710382681/125000000000 : ℝ)*(sp_s1_14) + (1138835028027/500000000000 : ℝ)*(sp_s1_15) + (2277685095961/1000000000000 : ℝ)*(sp_s1_16) + (2059430552929/1000000000000 : ℝ)*(sp_s1_20) + (7427063/1000000000000 : ℝ)*(sp_s1_27) + (619984982541/500000000000 : ℝ)*(f.failure) + (2277685095961/1000000000000 : ℝ)*(f.sum) + (2561366976637489379/46308529400000000000000000000000 : ℝ)*base62 + (114710156023931/224300000000000000000000000 : ℝ)*base65 + (187816613472197/884820000000000000000000000 : ℝ)*base66 + (8193706203279/98131250000000000000000000 : ℝ)*base69 + (678326707728849539/2402028700000000000000000000000 : ℝ)*base71 + (98063886779961/214180000000000000000000000 : ℝ)*base72 + (250378935781029/589880000000000000000000000 : ℝ)*base75 + (833326769297/4283600000000000000000000 : ℝ)*base77 + (1533080623625548721/4737768690000000000000000000000 : ℝ)*base78 + (6013/50000000000000000 : ℝ)*base87 + (6013/50000000000000000 : ℝ)*base89 + (6013/50000000000000000 : ℝ)*base91 + hcertificate_margin
  have ratio_s1_2 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-60771/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-60771/100000 : ℝ)*X 1 2) := by
    have hcertificate_margin : (0 : ℝ) ≤ (11466530403148641218593803/1501267937500000000000000000000 : ℝ) := by norm_num
    linear_combination (398564483217/500000000000 : ℝ)*(base7) + (611/1562500000 : ℝ)*(base27) + (3239798601/12500000000 : ℝ)*(base39) + (1895084920429/1000000000000 : ℝ)*(major_s1_0) + (1895084920429/1000000000000 : ℝ)*(major_s1_1) + (1895084920429/1000000000000 : ℝ)*(major_s1_2) + (63267/200000000000 : ℝ)*(sp_s1_0) + (647289/62500000000 : ℝ)*(sp_s1_2) + (1026003/100000000000 : ℝ)*(sp_s1_9) + (14824253/200000000000 : ℝ)*(sp_s1_20) + (2137638051197/1000000000000 : ℝ)*(sp_s1_21) + (534409591883/250000000000 : ℝ)*(sp_s1_22) + (1068808875439/500000000000 : ℝ)*(sp_s1_23) + (1968356624451/1000000000000 : ℝ)*(sp_s1_27) + (585651085161/500000000000 : ℝ)*(f.failure) + (534409591883/250000000000 : ℝ)*(f.sum) + (56002402386226904771/231542647000000000000000000000000 : ℝ)*base62 + (357754652698949/1121500000000000000000000000 : ℝ)*base65 + (1934923195306759/4424100000000000000000000000 : ℝ)*base66 + (242220394205953/3925250000000000000000000000 : ℝ)*base69 + (1280361189472311421/12010143500000000000000000000000 : ℝ)*base71 + (127810224337823/1070900000000000000000000000 : ℝ)*base72 + (53150424840433/2949400000000000000000000000 : ℝ)*base75 + (122410790522733/267725000000000000000000000 : ℝ)*base77 + (2083451499590545399/11844421725000000000000000000000 : ℝ)*base79 + (3673/50000000000000000 : ℝ)*base87 + (3673/50000000000000000 : ℝ)*base89 + (3673/50000000000000000 : ℝ)*base91 + hcertificate_margin
  exact ⟨ratio_s1_0,ratio_s1_1,ratio_s1_2⟩

end HlawkaSchatten.DiagonalCutoff4

theorem solution (p : ℝ) (hpa : (35/8 : ℝ) ≤ p) (hpb : p ≤ (71/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (161793/100000 : ℝ) (18111/10000 : ℝ) (2431/3125 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, false]])
    (hprev0 : (0 : ℝ) ≤ ((10709/12500 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(10709/12500 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(44241/50000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(44241/50000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-15701/20000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-15701/20000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((13847/20000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(13847/20000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(36617/50000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(36617/50000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-60771/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-60771/100000 : ℝ)*X 1 2) := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c310054_s1 p hpa hpb X hX hprev0

#print axioms solution
