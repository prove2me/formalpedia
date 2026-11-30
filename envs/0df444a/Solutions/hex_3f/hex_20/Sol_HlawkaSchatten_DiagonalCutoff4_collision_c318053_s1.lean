-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c318053_s1
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-29T01:23:20.821515+00:00
-- url     : https://prove2.me/submissions/9e5f2e57-d183-4e83-95f7-0ecb66fa5650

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
theorem collision_support_c318053_s1_s1_0 (p : ℝ) (hpa : (39/8 : ℝ) ≤ p) (hpb : p ≤ (5 : ℝ)) (x : Fin 3 → ℝ) :
    (-464876309/2500000000 : ℝ)*x 0 + (2558682311/5000000000 : ℝ)*x 1 + (5232908577/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (464876309/2500000000 : ℝ)^5 ≤ (12210874198431/100000000000000 : ℝ)^4 := by
    have hnat : (464876309 : ℕ)^5*100000000000000^4 ≤ 12210874198431^4*2500000000^5 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      464876309 2500000000 12210874198431 100000000000000 5 4 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2558682311/5000000000 : ℝ)^5 ≤ (43282063013991/100000000000000 : ℝ)^4 := by
    have hnat : (2558682311 : ℕ)^5*100000000000000^4 ≤ 43282063013991^4*5000000000^5 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2558682311 5000000000 43282063013991 100000000000000 5 4 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5232908577/10000000000 : ℝ)^5 ≤ (22253531389151/50000000000000 : ℝ)^4 := by
    have hnat : (5232908577 : ℕ)^5*50000000000000^4 ≤ 22253531389151^4*10000000000^5 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5232908577 10000000000 22253531389151 50000000000000 5 4 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (5 : ℝ)) 5 4 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-464876309/2500000000 : ℝ), (2558682311/5000000000 : ℝ), (5232908577/10000000000 : ℝ)] ![(12210874198431/100000000000000 : ℝ), (43282063013991/100000000000000 : ℝ), (22253531389151/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-464876309/2500000000 : ℝ)|^5 ≤ (12210874198431/100000000000000 : ℝ)^4
        have hw : |(-464876309/2500000000 : ℝ)|=(464876309/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2558682311/5000000000 : ℝ)|^5 ≤ (43282063013991/100000000000000 : ℝ)^4
        have hw : |(2558682311/5000000000 : ℝ)|=(2558682311/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5232908577/10000000000 : ℝ)|^5 ≤ (22253531389151/50000000000000 : ℝ)^4
        have hw : |(5232908577/10000000000 : ℝ)|=(5232908577/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c318053_s1_s1_1 (p : ℝ) (hpa : (39/8 : ℝ) ≤ p) (hpb : p ≤ (5 : ℝ)) (x : Fin 3 → ℝ) :
    (560141683/1250000000 : ℝ)*x 0 + (-244729921/2000000000 : ℝ)*x 1 + (3148729797/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (560141683/1250000000 : ℝ)^5 ≤ (36663578266267/100000000000000 : ℝ)^4 := by
    have hnat : (560141683 : ℕ)^5*100000000000000^4 ≤ 36663578266267^4*1250000000^5 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      560141683 1250000000 36663578266267 100000000000000 5 4 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (244729921/2000000000 : ℝ)^5 ≤ (3618606402523/50000000000000 : ℝ)^4 := by
    have hnat : (244729921 : ℕ)^5*50000000000000^4 ≤ 3618606402523^4*2000000000^5 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      244729921 2000000000 3618606402523 50000000000000 5 4 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3148729797/5000000000 : ℝ)^5 ≤ (28049604455737/50000000000000 : ℝ)^4 := by
    have hnat : (3148729797 : ℕ)^5*50000000000000^4 ≤ 28049604455737^4*5000000000^5 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3148729797 5000000000 28049604455737 50000000000000 5 4 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (5 : ℝ)) 5 4 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(560141683/1250000000 : ℝ), (-244729921/2000000000 : ℝ), (3148729797/5000000000 : ℝ)] ![(36663578266267/100000000000000 : ℝ), (3618606402523/50000000000000 : ℝ), (28049604455737/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(560141683/1250000000 : ℝ)|^5 ≤ (36663578266267/100000000000000 : ℝ)^4
        have hw : |(560141683/1250000000 : ℝ)|=(560141683/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-244729921/2000000000 : ℝ)|^5 ≤ (3618606402523/50000000000000 : ℝ)^4
        have hw : |(-244729921/2000000000 : ℝ)|=(244729921/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(3148729797/5000000000 : ℝ)|^5 ≤ (28049604455737/50000000000000 : ℝ)^4
        have hw : |(3148729797/5000000000 : ℝ)|=(3148729797/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c318053_s1_s1_2 (p : ℝ) (hpa : (39/8 : ℝ) ≤ p) (hpb : p ≤ (5 : ℝ)) (x : Fin 3 → ℝ) :
    (4506172629/10000000000 : ℝ)*x 0 + (1576751763/2500000000 : ℝ)*x 1 + (-587176879/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4506172629/10000000000 : ℝ)^5 ≤ (738396751309/2000000000000 : ℝ)^4 := by
    have hnat : (4506172629 : ℕ)^5*2000000000000^4 ≤ 738396751309^4*10000000000^5 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4506172629 10000000000 738396751309 2000000000000 5 4 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1576751763/2500000000 : ℝ)^5 ≤ (56205542722951/100000000000000 : ℝ)^4 := by
    have hnat : (1576751763 : ℕ)^5*100000000000000^4 ≤ 56205542722951^4*2500000000^5 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1576751763 2500000000 56205542722951 100000000000000 5 4 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (587176879/5000000000 : ℝ)^5 ≤ (1718654921503/25000000000000 : ℝ)^4 := by
    have hnat : (587176879 : ℕ)^5*25000000000000^4 ≤ 1718654921503^4*5000000000^5 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      587176879 5000000000 1718654921503 25000000000000 5 4 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (5 : ℝ)) 5 4 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4506172629/10000000000 : ℝ), (1576751763/2500000000 : ℝ), (-587176879/5000000000 : ℝ)] ![(738396751309/2000000000000 : ℝ), (56205542722951/100000000000000 : ℝ), (1718654921503/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4506172629/10000000000 : ℝ)|^5 ≤ (738396751309/2000000000000 : ℝ)^4
        have hw : |(4506172629/10000000000 : ℝ)|=(4506172629/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1576751763/2500000000 : ℝ)|^5 ≤ (56205542722951/100000000000000 : ℝ)^4
        have hw : |(1576751763/2500000000 : ℝ)|=(1576751763/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-587176879/5000000000 : ℝ)|^5 ≤ (1718654921503/25000000000000 : ℝ)^4
        have hw : |(-587176879/5000000000 : ℝ)|=(587176879/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c318053_s1_s1_6 (p : ℝ) (hpa : (39/8 : ℝ) ≤ p) (hpb : p ≤ (5 : ℝ)) (x : Fin 3 → ℝ) :
    (1455913833/2000000000 : ℝ)*x 0 + (2428085843/10000000000 : ℝ)*x 1 + (728117/3200000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1455913833/2000000000 : ℝ)^5 ≤ (33620339933101/50000000000000 : ℝ)^4 := by
    have hnat : (1455913833 : ℕ)^5*50000000000000^4 ≤ 33620339933101^4*2000000000^5 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1455913833 2000000000 33620339933101 50000000000000 5 4 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2428085843/10000000000 : ℝ)^5 ≤ (17044334391543/100000000000000 : ℝ)^4 := by
    have hnat : (2428085843 : ℕ)^5*100000000000000^4 ≤ 17044334391543^4*10000000000^5 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2428085843 10000000000 17044334391543 100000000000000 5 4 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (728117/3200000 : ℝ)^5 ≤ (7857492863157/50000000000000 : ℝ)^4 := by
    have hnat : (728117 : ℕ)^5*50000000000000^4 ≤ 7857492863157^4*3200000^5 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      728117 3200000 7857492863157 50000000000000 5 4 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (5 : ℝ)) 5 4 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1455913833/2000000000 : ℝ), (2428085843/10000000000 : ℝ), (728117/3200000 : ℝ)] ![(33620339933101/50000000000000 : ℝ), (17044334391543/100000000000000 : ℝ), (7857492863157/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1455913833/2000000000 : ℝ)|^5 ≤ (33620339933101/50000000000000 : ℝ)^4
        have hw : |(1455913833/2000000000 : ℝ)|=(1455913833/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2428085843/10000000000 : ℝ)|^5 ≤ (17044334391543/100000000000000 : ℝ)^4
        have hw : |(2428085843/10000000000 : ℝ)|=(2428085843/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(728117/3200000 : ℝ)|^5 ≤ (7857492863157/50000000000000 : ℝ)^4
        have hw : |(728117/3200000 : ℝ)|=(728117/3200000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c318053_s1_s1_7 (p : ℝ) (hpa : (39/8 : ℝ) ≤ p) (hpb : p ≤ (5 : ℝ)) (x : Fin 3 → ℝ) :
    (-106350339/625000000 : ℝ)*x 0 + (163974543/400000000 : ℝ)*x 1 + (6312750857/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (106350339/625000000 : ℝ)^5 ≤ (5464413818191/50000000000000 : ℝ)^4 := by
    have hnat : (106350339 : ℕ)^5*50000000000000^4 ≤ 5464413818191^4*625000000^5 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      106350339 625000000 5464413818191 50000000000000 5 4 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (163974543/400000000 : ℝ)^5 ≤ (1640081960097/5000000000000 : ℝ)^4 := by
    have hnat : (163974543 : ℕ)^5*5000000000000^4 ≤ 1640081960097^4*400000000^5 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      163974543 400000000 1640081960097 5000000000000 5 4 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (6312750857/10000000000 : ℝ)^5 ≤ (56269533142051/100000000000000 : ℝ)^4 := by
    have hnat : (6312750857 : ℕ)^5*100000000000000^4 ≤ 56269533142051^4*10000000000^5 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6312750857 10000000000 56269533142051 100000000000000 5 4 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (5 : ℝ)) 5 4 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-106350339/625000000 : ℝ), (163974543/400000000 : ℝ), (6312750857/10000000000 : ℝ)] ![(5464413818191/50000000000000 : ℝ), (1640081960097/5000000000000 : ℝ), (56269533142051/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-106350339/625000000 : ℝ)|^5 ≤ (5464413818191/50000000000000 : ℝ)^4
        have hw : |(-106350339/625000000 : ℝ)|=(106350339/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(163974543/400000000 : ℝ)|^5 ≤ (1640081960097/5000000000000 : ℝ)^4
        have hw : |(163974543/400000000 : ℝ)|=(163974543/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(6312750857/10000000000 : ℝ)|^5 ≤ (56269533142051/100000000000000 : ℝ)^4
        have hw : |(6312750857/10000000000 : ℝ)|=(6312750857/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c318053_s1_s1_8 (p : ℝ) (hpa : (39/8 : ℝ) ≤ p) (hpb : p ≤ (5 : ℝ)) (x : Fin 3 → ℝ) :
    (3976559071/10000000000 : ℝ)*x 0 + (-71617187/1000000000 : ℝ)*x 1 + (7060177009/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (3976559071/10000000000 : ℝ)^5 ≤ (15788988269659/50000000000000 : ℝ)^4 := by
    have hnat : (3976559071 : ℕ)^5*50000000000000^4 ≤ 15788988269659^4*10000000000^5 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3976559071 10000000000 15788988269659 50000000000000 5 4 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (71617187/1000000000 : ℝ)^5 ≤ (3704858054307/100000000000000 : ℝ)^4 := by
    have hnat : (71617187 : ℕ)^5*100000000000000^4 ≤ 3704858054307^4*1000000000^5 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      71617187 1000000000 3704858054307 100000000000000 5 4 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (7060177009/10000000000 : ℝ)^5 ≤ (12943433079509/20000000000000 : ℝ)^4 := by
    have hnat : (7060177009 : ℕ)^5*20000000000000^4 ≤ 12943433079509^4*10000000000^5 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      7060177009 10000000000 12943433079509 20000000000000 5 4 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (5 : ℝ)) 5 4 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(3976559071/10000000000 : ℝ), (-71617187/1000000000 : ℝ), (7060177009/10000000000 : ℝ)] ![(15788988269659/50000000000000 : ℝ), (3704858054307/100000000000000 : ℝ), (12943433079509/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(3976559071/10000000000 : ℝ)|^5 ≤ (15788988269659/50000000000000 : ℝ)^4
        have hw : |(3976559071/10000000000 : ℝ)|=(3976559071/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-71617187/1000000000 : ℝ)|^5 ≤ (3704858054307/100000000000000 : ℝ)^4
        have hw : |(-71617187/1000000000 : ℝ)|=(71617187/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(7060177009/10000000000 : ℝ)|^5 ≤ (12943433079509/20000000000000 : ℝ)^4
        have hw : |(7060177009/10000000000 : ℝ)|=(7060177009/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c318053_s1_s1_9 (p : ℝ) (hpa : (39/8 : ℝ) ≤ p) (hpb : p ≤ (5 : ℝ)) (x : Fin 3 → ℝ) :
    (1000502911/2500000000 : ℝ)*x 0 + (7294508409/10000000000 : ℝ)*x 1 + (-200815813/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1000502911/2500000000 : ℝ)^5 ≤ (198942674547/625000000000 : ℝ)^4 := by
    have hnat : (1000502911 : ℕ)^5*625000000000^4 ≤ 198942674547^4*2500000000^5 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1000502911 2500000000 198942674547 625000000000 5 4 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (7294508409/10000000000 : ℝ)^5 ≤ (67413214541001/100000000000000 : ℝ)^4 := by
    have hnat : (7294508409 : ℕ)^5*100000000000000^4 ≤ 67413214541001^4*10000000000^5 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      7294508409 10000000000 67413214541001 100000000000000 5 4 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (200815813/10000000000 : ℝ)^5 ≤ (75595750811/10000000000000 : ℝ)^4 := by
    have hnat : (200815813 : ℕ)^5*10000000000000^4 ≤ 75595750811^4*10000000000^5 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      200815813 10000000000 75595750811 10000000000000 5 4 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (5 : ℝ)) 5 4 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1000502911/2500000000 : ℝ), (7294508409/10000000000 : ℝ), (-200815813/10000000000 : ℝ)] ![(198942674547/625000000000 : ℝ), (67413214541001/100000000000000 : ℝ), (75595750811/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1000502911/2500000000 : ℝ)|^5 ≤ (198942674547/625000000000 : ℝ)^4
        have hw : |(1000502911/2500000000 : ℝ)|=(1000502911/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(7294508409/10000000000 : ℝ)|^5 ≤ (67413214541001/100000000000000 : ℝ)^4
        have hw : |(7294508409/10000000000 : ℝ)|=(7294508409/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-200815813/10000000000 : ℝ)|^5 ≤ (75595750811/10000000000000 : ℝ)^4
        have hw : |(-200815813/10000000000 : ℝ)|=(200815813/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c318053_s1_s1_13 (p : ℝ) (hpa : (39/8 : ℝ) ≤ p) (hpb : p ≤ (5 : ℝ)) (x : Fin 3 → ℝ) :
    (423717137/625000000 : ℝ)*x 0 + (2204720189/5000000000 : ℝ)*x 1 + (265683151/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (423717137/625000000 : ℝ)^5 ≤ (61516981117039/100000000000000 : ℝ)^4 := by
    have hnat : (423717137 : ℕ)^5*100000000000000^4 ≤ 61516981117039^4*625000000^5 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      423717137 625000000 61516981117039 100000000000000 5 4 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2204720189/5000000000 : ℝ)^5 ≤ (449147882317/1250000000000 : ℝ)^4 := by
    have hnat : (2204720189 : ℕ)^5*1250000000000^4 ≤ 449147882317^4*5000000000^5 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2204720189 5000000000 449147882317 1250000000000 5 4 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (265683151/5000000000 : ℝ)^5 ≤ (2551188280879/100000000000000 : ℝ)^4 := by
    have hnat : (265683151 : ℕ)^5*100000000000000^4 ≤ 2551188280879^4*5000000000^5 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      265683151 5000000000 2551188280879 100000000000000 5 4 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (5 : ℝ)) 5 4 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(423717137/625000000 : ℝ), (2204720189/5000000000 : ℝ), (265683151/5000000000 : ℝ)] ![(61516981117039/100000000000000 : ℝ), (449147882317/1250000000000 : ℝ), (2551188280879/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(423717137/625000000 : ℝ)|^5 ≤ (61516981117039/100000000000000 : ℝ)^4
        have hw : |(423717137/625000000 : ℝ)|=(423717137/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2204720189/5000000000 : ℝ)|^5 ≤ (449147882317/1250000000000 : ℝ)^4
        have hw : |(2204720189/5000000000 : ℝ)|=(2204720189/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(265683151/5000000000 : ℝ)|^5 ≤ (2551188280879/100000000000000 : ℝ)^4
        have hw : |(265683151/5000000000 : ℝ)|=(265683151/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c318053_s1_s1_14 (p : ℝ) (hpa : (39/8 : ℝ) ≤ p) (hpb : p ≤ (5 : ℝ)) (x : Fin 3 → ℝ) :
    (-811953733/10000000000 : ℝ)*x 0 + (69197007/156250000 : ℝ)*x 1 + (660448093/1000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (811953733/10000000000 : ℝ)^5 ≤ (4334251454041/100000000000000 : ℝ)^4 := by
    have hnat : (811953733 : ℕ)^5*100000000000000^4 ≤ 4334251454041^4*10000000000^5 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      811953733 10000000000 4334251454041 100000000000000 5 4 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (69197007/156250000 : ℝ)^5 ≤ (36127183518383/100000000000000 : ℝ)^4 := by
    have hnat : (69197007 : ℕ)^5*100000000000000^4 ≤ 36127183518383^4*156250000^5 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      69197007 156250000 36127183518383 100000000000000 5 4 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (660448093/1000000000 : ℝ)^5 ≤ (29769282506199/50000000000000 : ℝ)^4 := by
    have hnat : (660448093 : ℕ)^5*50000000000000^4 ≤ 29769282506199^4*1000000000^5 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      660448093 1000000000 29769282506199 50000000000000 5 4 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (5 : ℝ)) 5 4 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-811953733/10000000000 : ℝ), (69197007/156250000 : ℝ), (660448093/1000000000 : ℝ)] ![(4334251454041/100000000000000 : ℝ), (36127183518383/100000000000000 : ℝ), (29769282506199/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-811953733/10000000000 : ℝ)|^5 ≤ (4334251454041/100000000000000 : ℝ)^4
        have hw : |(-811953733/10000000000 : ℝ)|=(811953733/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(69197007/156250000 : ℝ)|^5 ≤ (36127183518383/100000000000000 : ℝ)^4
        have hw : |(69197007/156250000 : ℝ)|=(69197007/156250000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(660448093/1000000000 : ℝ)|^5 ≤ (29769282506199/50000000000000 : ℝ)^4
        have hw : |(660448093/1000000000 : ℝ)|=(660448093/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c318053_s1_s1_15 (p : ℝ) (hpa : (39/8 : ℝ) ≤ p) (hpb : p ≤ (5 : ℝ)) (x : Fin 3 → ℝ) :
    (3372369599/10000000000 : ℝ)*x 0 + (-503156927/5000000000 : ℝ)*x 1 + (1849977459/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (3372369599/10000000000 : ℝ)^5 ≤ (3212395212581/12500000000000 : ℝ)^4 := by
    have hnat : (3372369599 : ℕ)^5*12500000000000^4 ≤ 3212395212581^4*10000000000^5 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3372369599 10000000000 3212395212581 12500000000000 5 4 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (503156927/5000000000 : ℝ)^5 ≤ (5667829987081/100000000000000 : ℝ)^4 := by
    have hnat : (503156927 : ℕ)^5*100000000000000^4 ≤ 5667829987081^4*5000000000^5 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      503156927 5000000000 5667829987081 100000000000000 5 4 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1849977459/2500000000 : ℝ)^5 ≤ (13726601659309/20000000000000 : ℝ)^4 := by
    have hnat : (1849977459 : ℕ)^5*20000000000000^4 ≤ 13726601659309^4*2500000000^5 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1849977459 2500000000 13726601659309 20000000000000 5 4 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (5 : ℝ)) 5 4 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(3372369599/10000000000 : ℝ), (-503156927/5000000000 : ℝ), (1849977459/2500000000 : ℝ)] ![(3212395212581/12500000000000 : ℝ), (5667829987081/100000000000000 : ℝ), (13726601659309/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(3372369599/10000000000 : ℝ)|^5 ≤ (3212395212581/12500000000000 : ℝ)^4
        have hw : |(3372369599/10000000000 : ℝ)|=(3372369599/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-503156927/5000000000 : ℝ)|^5 ≤ (5667829987081/100000000000000 : ℝ)^4
        have hw : |(-503156927/5000000000 : ℝ)|=(503156927/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1849977459/2500000000 : ℝ)|^5 ≤ (13726601659309/20000000000000 : ℝ)^4
        have hw : |(1849977459/2500000000 : ℝ)|=(1849977459/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c318053_s1_s1_16 (p : ℝ) (hpa : (39/8 : ℝ) ≤ p) (hpb : p ≤ (5 : ℝ)) (x : Fin 3 → ℝ) :
    (6074934197/10000000000 : ℝ)*x 0 + (329804699/625000000 : ℝ)*x 1 + (-327395597/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (6074934197/10000000000 : ℝ)^5 ≤ (53632368004413/100000000000000 : ℝ)^4 := by
    have hnat : (6074934197 : ℕ)^5*100000000000000^4 ≤ 53632368004413^4*10000000000^5 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6074934197 10000000000 53632368004413 100000000000000 5 4 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (329804699/625000000 : ℝ)^5 ≤ (44974985002971/100000000000000 : ℝ)^4 := by
    have hnat : (329804699 : ℕ)^5*100000000000000^4 ≤ 44974985002971^4*625000000^5 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      329804699 625000000 44974985002971 100000000000000 5 4 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (327395597/10000000000 : ℝ)^5 ≤ (696323492217/50000000000000 : ℝ)^4 := by
    have hnat : (327395597 : ℕ)^5*50000000000000^4 ≤ 696323492217^4*10000000000^5 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      327395597 10000000000 696323492217 50000000000000 5 4 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (5 : ℝ)) 5 4 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(6074934197/10000000000 : ℝ), (329804699/625000000 : ℝ), (-327395597/10000000000 : ℝ)] ![(53632368004413/100000000000000 : ℝ), (44974985002971/100000000000000 : ℝ), (696323492217/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(6074934197/10000000000 : ℝ)|^5 ≤ (53632368004413/100000000000000 : ℝ)^4
        have hw : |(6074934197/10000000000 : ℝ)|=(6074934197/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(329804699/625000000 : ℝ)|^5 ≤ (44974985002971/100000000000000 : ℝ)^4
        have hw : |(329804699/625000000 : ℝ)|=(329804699/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-327395597/10000000000 : ℝ)|^5 ≤ (696323492217/50000000000000 : ℝ)^4
        have hw : |(-327395597/10000000000 : ℝ)|=(327395597/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c318053_s1_s1_20 (p : ℝ) (hpa : (39/8 : ℝ) ≤ p) (hpb : p ≤ (5 : ℝ)) (x : Fin 3 → ℝ) :
    (8557771067/10000000000 : ℝ)*x 0 + (2132885283/10000000000 : ℝ)*x 1 + (127255129/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (8557771067/10000000000 : ℝ)^5 ≤ (82309664287629/100000000000000 : ℝ)^4 := by
    have hnat : (8557771067 : ℕ)^5*100000000000000^4 ≤ 82309664287629^4*10000000000^5 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      8557771067 10000000000 82309664287629 100000000000000 5 4 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2132885283/10000000000 : ℝ)^5 ≤ (14494704702593/100000000000000 : ℝ)^4 := by
    have hnat : (2132885283 : ℕ)^5*100000000000000^4 ≤ 14494704702593^4*10000000000^5 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2132885283 10000000000 14494704702593 100000000000000 5 4 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (127255129/2000000000 : ℝ)^5 ≤ (399453874409/12500000000000 : ℝ)^4 := by
    have hnat : (127255129 : ℕ)^5*12500000000000^4 ≤ 399453874409^4*2000000000^5 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      127255129 2000000000 399453874409 12500000000000 5 4 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (5 : ℝ)) 5 4 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(8557771067/10000000000 : ℝ), (2132885283/10000000000 : ℝ), (127255129/2000000000 : ℝ)] ![(82309664287629/100000000000000 : ℝ), (14494704702593/100000000000000 : ℝ), (399453874409/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(8557771067/10000000000 : ℝ)|^5 ≤ (82309664287629/100000000000000 : ℝ)^4
        have hw : |(8557771067/10000000000 : ℝ)|=(8557771067/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2132885283/10000000000 : ℝ)|^5 ≤ (14494704702593/100000000000000 : ℝ)^4
        have hw : |(2132885283/10000000000 : ℝ)|=(2132885283/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(127255129/2000000000 : ℝ)|^5 ≤ (399453874409/12500000000000 : ℝ)^4
        have hw : |(127255129/2000000000 : ℝ)|=(127255129/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c318053_s1_s1_21 (p : ℝ) (hpa : (39/8 : ℝ) ≤ p) (hpb : p ≤ (5 : ℝ)) (x : Fin 3 → ℝ) :
    (-787053479/10000000000 : ℝ)*x 0 + (1546042961/2500000000 : ℝ)*x 1 + (38277027/78125000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (787053479/10000000000 : ℝ)^5 ≤ (2084372372031/50000000000000 : ℝ)^4 := by
    have hnat : (787053479 : ℕ)^5*50000000000000^4 ≤ 2084372372031^4*10000000000^5 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      787053479 10000000000 2084372372031 50000000000000 5 4 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1546042961/2500000000 : ℝ)^5 ≤ (6855070876153/12500000000000 : ℝ)^4 := by
    have hnat : (1546042961 : ℕ)^5*12500000000000^4 ≤ 6855070876153^4*2500000000^5 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1546042961 2500000000 6855070876153 12500000000000 5 4 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (38277027/78125000 : ℝ)^5 ≤ (20495344116829/50000000000000 : ℝ)^4 := by
    have hnat : (38277027 : ℕ)^5*50000000000000^4 ≤ 20495344116829^4*78125000^5 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      38277027 78125000 20495344116829 50000000000000 5 4 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (5 : ℝ)) 5 4 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-787053479/10000000000 : ℝ), (1546042961/2500000000 : ℝ), (38277027/78125000 : ℝ)] ![(2084372372031/50000000000000 : ℝ), (6855070876153/12500000000000 : ℝ), (20495344116829/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-787053479/10000000000 : ℝ)|^5 ≤ (2084372372031/50000000000000 : ℝ)^4
        have hw : |(-787053479/10000000000 : ℝ)|=(787053479/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1546042961/2500000000 : ℝ)|^5 ≤ (6855070876153/12500000000000 : ℝ)^4
        have hw : |(1546042961/2500000000 : ℝ)|=(1546042961/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(38277027/78125000 : ℝ)|^5 ≤ (20495344116829/50000000000000 : ℝ)^4
        have hw : |(38277027/78125000 : ℝ)|=(38277027/78125000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c318053_s1_s1_22 (p : ℝ) (hpa : (39/8 : ℝ) ≤ p) (hpb : p ≤ (5 : ℝ)) (x : Fin 3 → ℝ) :
    (12110617/20000000 : ℝ)*x 0 + (-142057421/5000000000 : ℝ)*x 1 + (5318386513/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (12110617/20000000 : ℝ)^5 ≤ (667698430813/1250000000000 : ℝ)^4 := by
    have hnat : (12110617 : ℕ)^5*1250000000000^4 ≤ 667698430813^4*20000000^5 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      12110617 20000000 667698430813 1250000000000 5 4 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (142057421/5000000000 : ℝ)^5 ≤ (1166453423307/100000000000000 : ℝ)^4 := by
    have hnat : (142057421 : ℕ)^5*100000000000000^4 ≤ 1166453423307^4*5000000000^5 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      142057421 5000000000 1166453423307 100000000000000 5 4 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5318386513/10000000000 : ℝ)^5 ≤ (22708836050841/50000000000000 : ℝ)^4 := by
    have hnat : (5318386513 : ℕ)^5*50000000000000^4 ≤ 22708836050841^4*10000000000^5 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5318386513 10000000000 22708836050841 50000000000000 5 4 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (5 : ℝ)) 5 4 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(12110617/20000000 : ℝ), (-142057421/5000000000 : ℝ), (5318386513/10000000000 : ℝ)] ![(667698430813/1250000000000 : ℝ), (1166453423307/100000000000000 : ℝ), (22708836050841/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(12110617/20000000 : ℝ)|^5 ≤ (667698430813/1250000000000 : ℝ)^4
        have hw : |(12110617/20000000 : ℝ)|=(12110617/20000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-142057421/5000000000 : ℝ)|^5 ≤ (1166453423307/100000000000000 : ℝ)^4
        have hw : |(-142057421/5000000000 : ℝ)|=(142057421/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5318386513/10000000000 : ℝ)|^5 ≤ (22708836050841/50000000000000 : ℝ)^4
        have hw : |(5318386513/10000000000 : ℝ)|=(5318386513/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c318053_s1_s1_23 (p : ℝ) (hpa : (39/8 : ℝ) ≤ p) (hpb : p ≤ (5 : ℝ)) (x : Fin 3 → ℝ) :
    (657726831/2000000000 : ℝ)*x 0 + (1874696381/2500000000 : ℝ)*x 1 + (-477920667/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (657726831/2000000000 : ℝ)^5 ≤ (4980803968501/20000000000000 : ℝ)^4 := by
    have hnat : (657726831 : ℕ)^5*20000000000000^4 ≤ 4980803968501^4*2000000000^5 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      657726831 2000000000 4980803968501 20000000000000 5 4 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1874696381/2500000000 : ℝ)^5 ≤ (8722654656599/12500000000000 : ℝ)^4 := by
    have hnat : (1874696381 : ℕ)^5*12500000000000^4 ≤ 8722654656599^4*2500000000^5 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1874696381 2500000000 8722654656599 12500000000000 5 4 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (477920667/5000000000 : ℝ)^5 ≤ (5314742880053/100000000000000 : ℝ)^4 := by
    have hnat : (477920667 : ℕ)^5*100000000000000^4 ≤ 5314742880053^4*5000000000^5 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      477920667 5000000000 5314742880053 100000000000000 5 4 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (5 : ℝ)) 5 4 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(657726831/2000000000 : ℝ), (1874696381/2500000000 : ℝ), (-477920667/5000000000 : ℝ)] ![(4980803968501/20000000000000 : ℝ), (8722654656599/12500000000000 : ℝ), (5314742880053/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(657726831/2000000000 : ℝ)|^5 ≤ (4980803968501/20000000000000 : ℝ)^4
        have hw : |(657726831/2000000000 : ℝ)|=(657726831/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1874696381/2500000000 : ℝ)|^5 ≤ (8722654656599/12500000000000 : ℝ)^4
        have hw : |(1874696381/2500000000 : ℝ)|=(1874696381/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-477920667/5000000000 : ℝ)|^5 ≤ (5314742880053/100000000000000 : ℝ)^4
        have hw : |(-477920667/5000000000 : ℝ)|=(477920667/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c318053_s1_s1_27 (p : ℝ) (hpa : (39/8 : ℝ) ≤ p) (hpb : p ≤ (5 : ℝ)) (x : Fin 3 → ℝ) :
    (8833697611/10000000000 : ℝ)*x 0 + (1287628281/10000000000 : ℝ)*x 1 + (1143066023/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (8833697611/10000000000 : ℝ)^5 ≤ (85640296237209/100000000000000 : ℝ)^4 := by
    have hnat : (8833697611 : ℕ)^5*100000000000000^4 ≤ 85640296237209^4*10000000000^5 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      8833697611 10000000000 85640296237209 100000000000000 5 4 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1287628281/10000000000 : ℝ)^5 ≤ (7713262888159/100000000000000 : ℝ)^4 := by
    have hnat : (1287628281 : ℕ)^5*100000000000000^4 ≤ 7713262888159^4*10000000000^5 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1287628281 10000000000 7713262888159 100000000000000 5 4 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1143066023/10000000000 : ℝ)^5 ≤ (6646440859583/100000000000000 : ℝ)^4 := by
    have hnat : (1143066023 : ℕ)^5*100000000000000^4 ≤ 6646440859583^4*10000000000^5 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1143066023 10000000000 6646440859583 100000000000000 5 4 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (5 : ℝ)) 5 4 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(8833697611/10000000000 : ℝ), (1287628281/10000000000 : ℝ), (1143066023/10000000000 : ℝ)] ![(85640296237209/100000000000000 : ℝ), (7713262888159/100000000000000 : ℝ), (6646440859583/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(8833697611/10000000000 : ℝ)|^5 ≤ (85640296237209/100000000000000 : ℝ)^4
        have hw : |(8833697611/10000000000 : ℝ)|=(8833697611/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1287628281/10000000000 : ℝ)|^5 ≤ (7713262888159/100000000000000 : ℝ)^4
        have hw : |(1287628281/10000000000 : ℝ)|=(1287628281/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1143066023/10000000000 : ℝ)|^5 ≤ (6646440859583/100000000000000 : ℝ)^4
        have hw : |(1143066023/10000000000 : ℝ)|=(1143066023/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_c318053_s1 (p : ℝ) (hpa : (39/8 : ℝ) ≤ p) (hpb : p ≤ (5 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (7299/4000 : ℝ) (34269/20000 : ℝ) (39911/50000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, false, true]])
    (hprev0 : (0 : ℝ) ≤ ((9483/12500 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(9483/12500 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(75883/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(75883/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(14919/20000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(14919/20000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((47077/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(47077/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(53273/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(53273/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(5131/10000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(5131/10000 : ℝ)*X 1 2) := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : RawLinearData _ _ X N P T := raw_linear_data (by linarith : (1 : ℝ) ≤ p) X hX.raw
  have bounds := raw_linear_data_bounds f (by norm_num)
  have main0 : (39911/50000 : ℝ)*P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.main 0
    change (39911/50000 : ℝ)*P 0 ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order0 : 0 ≤ ((1 : ℝ)*(X 1 2+X 2 2)) ∧ ((1 : ℝ)*(X 1 2+X 2 2)) ≤ ((1 : ℝ)*(X 1 1+X 2 1)) ∧ ((1 : ℝ)*(X 1 1+X 2 1)) ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.ordered 0
    change 0 ≤ ((1 : ℝ)*pair X 0 2) ∧ ((1 : ℝ)*pair X 0 2) ≤ ((1 : ℝ)*pair X 0 1) ∧ ((1 : ℝ)*pair X 0 1) ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main1 : (39911/50000 : ℝ)*P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.main 1
    change (39911/50000 : ℝ)*P 1 ≤ ((1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order1 : 0 ≤ ((-1 : ℝ)*(X 0 2+X 2 2)) ∧ ((-1 : ℝ)*(X 0 2+X 2 2)) ≤ ((1 : ℝ)*(X 0 0+X 2 0)) ∧ ((1 : ℝ)*(X 0 0+X 2 0)) ≤ ((1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.ordered 1
    change 0 ≤ ((-1 : ℝ)*pair X 1 2) ∧ ((-1 : ℝ)*pair X 1 2) ≤ ((1 : ℝ)*pair X 1 0) ∧ ((1 : ℝ)*pair X 1 0) ≤ ((1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main2 : (39911/50000 : ℝ)*P 2 ≤ ((1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.main 2
    change (39911/50000 : ℝ)*P 2 ≤ ((1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order2 : 0 ≤ ((-1 : ℝ)*(X 0 1+X 1 1)) ∧ ((-1 : ℝ)*(X 0 1+X 1 1)) ≤ ((1 : ℝ)*(X 0 0+X 1 0)) ∧ ((1 : ℝ)*(X 0 0+X 1 0)) ≤ ((1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.ordered 2
    change 0 ≤ ((-1 : ℝ)*pair X 2 1) ∧ ((-1 : ℝ)*pair X 2 1) ≤ ((1 : ℝ)*pair X 2 0) ∧ ((1 : ℝ)*pair X 2 0) ≤ ((1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have base7 : ((1 : ℝ)*T) ≤ (34269/20000 : ℝ) := by
    linarith only [f.Tcap]
  have base8 : ((-1 : ℝ)*X 0 0+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    linarith only [(f.coord 0 0).1]
  have base11 : ((1 : ℝ)*X 0 1+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    linarith only [(f.coord 0 1).2]
  have base40 : ((-1 : ℝ)*X 1 1+(1 : ℝ)*X 1 2+(-1 : ℝ)*X 2 1+(1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order0.2.1]
  have base49 : ((1 : ℝ)*X 0 2+(1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order1.1]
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
  rcases hprev0 with ⟨ratio_s0_0,ratio_s0_1,ratio_s0_2⟩
  have s1_pow0 : (9483/12500 : ℝ) ^ (39/8 : ℝ) ≤ (26012028463612594921/100000000000000000000 : ℝ) := by
    have hpowers : (9483/12500 : ℝ)^39 ≤ (26012028463612594921/100000000000000000000 : ℝ)^8 := by
      have hnat : (9483 : ℕ)^39*100000000000000000000^8 ≤ 26012028463612594921^8*12500^39 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        9483 12500 26012028463612594921 100000000000000000000 39 8 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (9483/12500 : ℝ)) (X := (26012028463612594921/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 39 8 (by norm_num) hpowers
    exact h
  have s1_corner0a : (126012028463612594921/100000000000000000000 : ℝ) ≤ (2097139544410321/2000000000000000 : ℝ) ^ (39/8 : ℝ) := by
    have hpowers : (126012028463612594921/100000000000000000000 : ℝ)^8 ≤ (2097139544410321/2000000000000000 : ℝ)^39 := by
      have hnat : (126012028463612594921 : ℕ)^8*2000000000000000^39 ≤ 2097139544410321^39*100000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        126012028463612594921 100000000000000000000 2097139544410321 2000000000000000 8 39 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2097139544410321/2000000000000000 : ℝ)) (X := (126012028463612594921/100000000000000000000 : ℝ)) (by norm_num) 39 8 (by norm_num) hpowers
    exact h
  have s1_corner0b : (76012028463612594921/50000000000000000000 : ℝ) ≤ (2724302669462371/2500000000000000 : ℝ) ^ (39/8 : ℝ) := by
    have hpowers : (76012028463612594921/50000000000000000000 : ℝ)^8 ≤ (2724302669462371/2500000000000000 : ℝ)^39 := by
      have hnat : (76012028463612594921 : ℕ)^8*2500000000000000^39 ≤ 2724302669462371^39*50000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        76012028463612594921 50000000000000000000 2724302669462371 2500000000000000 8 39 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2724302669462371/2500000000000000 : ℝ)) (X := (76012028463612594921/50000000000000000000 : ℝ)) (by norm_num) 39 8 (by norm_num) hpowers
    exact h
  have major_s1_0 : P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0))+(97139544410321/1517280000000000 : ℝ)*((1 : ℝ)*(X 1 1+X 2 1))+(411512955797879/7586400000000000 : ℝ)*((1 : ℝ)*(X 1 2+X 2 2)) := by
    have hh := chart_majorant (a := (39/8 : ℝ)) (rho := (9483/12500 : ℝ)) (alpha := (97139544410321/1517280000000000 : ℝ)) (beta := (411512955797879/7586400000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s1_pow0,s1_corner0a]) (by linarith only [s1_pow0,s1_corner0b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, false, true]] hX 0 (by
        change ((1 : ℝ)*pair X 0 1) ≤ (9483/12500 : ℝ)*((1 : ℝ)*pair X 0 0)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s0_0])
    change lpNorm p (pair X 0) ≤ ((1 : ℝ)*pair X 0 0)+(97139544410321/1517280000000000 : ℝ)*((1 : ℝ)*pair X 0 1)+(411512955797879/7586400000000000 : ℝ)*((1 : ℝ)*pair X 0 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s1_pow1 : (75883/100000 : ℝ) ^ (39/8 : ℝ) ≤ (26043802869720339169/100000000000000000000 : ℝ) := by
    have hpowers : (75883/100000 : ℝ)^39 ≤ (26043802869720339169/100000000000000000000 : ℝ)^8 := by
      have hnat : (75883 : ℕ)^39*100000000000000000000^8 ≤ 26043802869720339169^8*100000^39 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        75883 100000 26043802869720339169 100000000000000000000 39 8 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (75883/100000 : ℝ)) (X := (26043802869720339169/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 39 8 (by norm_num) hpowers
    exact h
  have s1_corner1a : (126043802869720339169/100000000000000000000 : ℝ) ≤ (655390001770809/625000000000000 : ℝ) ^ (39/8 : ℝ) := by
    have hpowers : (126043802869720339169/100000000000000000000 : ℝ)^8 ≤ (655390001770809/625000000000000 : ℝ)^39 := by
      have hnat : (126043802869720339169 : ℕ)^8*625000000000000^39 ≤ 655390001770809^39*100000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        126043802869720339169 100000000000000000000 655390001770809 625000000000000 8 39 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (655390001770809/625000000000000 : ℝ)) (X := (126043802869720339169/100000000000000000000 : ℝ)) (by norm_num) 39 8 (by norm_num) hpowers
    exact h
  have s1_corner1b : (76043802869720339169/50000000000000000000 : ℝ) ≤ (5449072464570869/5000000000000000 : ℝ) ^ (39/8 : ℝ) := by
    have hpowers : (76043802869720339169/50000000000000000000 : ℝ)^8 ≤ (5449072464570869/5000000000000000 : ℝ)^39 := by
      have hnat : (76043802869720339169 : ℕ)^8*5000000000000000^39 ≤ 5449072464570869^39*50000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        76043802869720339169 50000000000000000000 5449072464570869 5000000000000000 8 39 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5449072464570869/5000000000000000 : ℝ)) (X := (76043802869720339169/50000000000000000000 : ℝ)) (by norm_num) 39 8 (by norm_num) hpowers
    exact h
  have major_s1_1 : P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1))+(30390001770809/474268750000000 : ℝ)*((1 : ℝ)*(X 0 0+X 2 0))+(205952450404397/3794150000000000 : ℝ)*((-1 : ℝ)*(X 0 2+X 2 2)) := by
    have hh := chart_majorant (a := (39/8 : ℝ)) (rho := (75883/100000 : ℝ)) (alpha := (30390001770809/474268750000000 : ℝ)) (beta := (205952450404397/3794150000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s1_pow1,s1_corner1a]) (by linarith only [s1_pow1,s1_corner1b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, false, true]] hX 1 (by
        change ((1 : ℝ)*pair X 1 0) ≤ (75883/100000 : ℝ)*((1 : ℝ)*pair X 1 1)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s0_1])
    change lpNorm p (pair X 1) ≤ ((1 : ℝ)*pair X 1 1)+(30390001770809/474268750000000 : ℝ)*((1 : ℝ)*pair X 1 0)+(205952450404397/3794150000000000 : ℝ)*((-1 : ℝ)*pair X 1 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s1_pow2 : (14919/20000 : ℝ) ^ (39/8 : ℝ) ≤ (23958513929928880993/100000000000000000000 : ℝ) := by
    have hpowers : (14919/20000 : ℝ)^39 ≤ (23958513929928880993/100000000000000000000 : ℝ)^8 := by
      have hnat : (14919 : ℕ)^39*100000000000000000000^8 ≤ 23958513929928880993^8*20000^39 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        14919 20000 23958513929928880993 100000000000000000000 39 8 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (14919/20000 : ℝ)) (X := (23958513929928880993/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 39 8 (by norm_num) hpowers
    exact h
  have s1_corner2a : (123958513929928880993/100000000000000000000 : ℝ) ≤ (2090083362501977/2000000000000000 : ℝ) ^ (39/8 : ℝ) := by
    have hpowers : (123958513929928880993/100000000000000000000 : ℝ)^8 ≤ (2090083362501977/2000000000000000 : ℝ)^39 := by
      have hnat : (123958513929928880993 : ℕ)^8*2000000000000000^39 ≤ 2090083362501977^39*100000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        123958513929928880993 100000000000000000000 2090083362501977 2000000000000000 8 39 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2090083362501977/2000000000000000 : ℝ)) (X := (123958513929928880993/100000000000000000000 : ℝ)) (by norm_num) 39 8 (by norm_num) hpowers
    exact h
  have s1_corner2b : (73958513929928880993/50000000000000000000 : ℝ) ≤ (1083616283187159/1000000000000000 : ℝ) ^ (39/8 : ℝ) := by
    have hpowers : (73958513929928880993/50000000000000000000 : ℝ)^8 ≤ (1083616283187159/1000000000000000 : ℝ)^39 := by
      have hnat : (73958513929928880993 : ℕ)^8*1000000000000000^39 ≤ 1083616283187159^39*50000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        73958513929928880993 50000000000000000000 1083616283187159 1000000000000000 8 39 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (1083616283187159/1000000000000000 : ℝ)) (X := (73958513929928880993/50000000000000000000 : ℝ)) (by norm_num) 39 8 (by norm_num) hpowers
    exact h
  have major_s1_2 : P 2 ≤ ((1 : ℝ)*(X 0 2+X 1 2))+(30027787500659/497300000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 1 0))+(77149203872341/1491900000000000 : ℝ)*((-1 : ℝ)*(X 0 1+X 1 1)) := by
    have hh := chart_majorant (a := (39/8 : ℝ)) (rho := (14919/20000 : ℝ)) (alpha := (30027787500659/497300000000000 : ℝ)) (beta := (77149203872341/1491900000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s1_pow2,s1_corner2a]) (by linarith only [s1_pow2,s1_corner2b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, false, true]] hX 2 (by
        change ((1 : ℝ)*pair X 2 0) ≤ (14919/20000 : ℝ)*((1 : ℝ)*pair X 2 2)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s0_2])
    change lpNorm p (pair X 2) ≤ ((1 : ℝ)*pair X 2 2)+(30027787500659/497300000000000 : ℝ)*((1 : ℝ)*pair X 2 0)+(77149203872341/1491900000000000 : ℝ)*((-1 : ℝ)*pair X 2 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have sp_s1_0 : ((-464876309/2500000000 : ℝ)*X 0 0+(2558682311/5000000000 : ℝ)*X 0 1+(5232908577/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c318053_s1_s1_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_1 : ((560141683/1250000000 : ℝ)*X 1 0+(-244729921/2000000000 : ℝ)*X 1 1+(3148729797/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c318053_s1_s1_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_2 : ((4506172629/10000000000 : ℝ)*X 2 0+(1576751763/2500000000 : ℝ)*X 2 1+(-587176879/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c318053_s1_s1_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_6 : ((1455913833/2000000000 : ℝ)*X 0 0+(2428085843/10000000000 : ℝ)*X 0 1+(728117/3200000 : ℝ)*X 0 2+(1455913833/2000000000 : ℝ)*X 1 0+(2428085843/10000000000 : ℝ)*X 1 1+(728117/3200000 : ℝ)*X 1 2+(1455913833/2000000000 : ℝ)*X 2 0+(2428085843/10000000000 : ℝ)*X 2 1+(728117/3200000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c318053_s1_s1_6 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_7 : ((-106350339/625000000 : ℝ)*X 0 0+(163974543/400000000 : ℝ)*X 0 1+(6312750857/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c318053_s1_s1_7 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_8 : ((3976559071/10000000000 : ℝ)*X 1 0+(-71617187/1000000000 : ℝ)*X 1 1+(7060177009/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c318053_s1_s1_8 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_9 : ((1000502911/2500000000 : ℝ)*X 2 0+(7294508409/10000000000 : ℝ)*X 2 1+(-200815813/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c318053_s1_s1_9 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_13 : ((423717137/625000000 : ℝ)*X 0 0+(2204720189/5000000000 : ℝ)*X 0 1+(265683151/5000000000 : ℝ)*X 0 2+(423717137/625000000 : ℝ)*X 1 0+(2204720189/5000000000 : ℝ)*X 1 1+(265683151/5000000000 : ℝ)*X 1 2+(423717137/625000000 : ℝ)*X 2 0+(2204720189/5000000000 : ℝ)*X 2 1+(265683151/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c318053_s1_s1_13 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_14 : ((-811953733/10000000000 : ℝ)*X 0 0+(69197007/156250000 : ℝ)*X 0 1+(660448093/1000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c318053_s1_s1_14 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_15 : ((3372369599/10000000000 : ℝ)*X 1 0+(-503156927/5000000000 : ℝ)*X 1 1+(1849977459/2500000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c318053_s1_s1_15 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_16 : ((6074934197/10000000000 : ℝ)*X 2 0+(329804699/625000000 : ℝ)*X 2 1+(-327395597/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c318053_s1_s1_16 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_20 : ((8557771067/10000000000 : ℝ)*X 0 0+(2132885283/10000000000 : ℝ)*X 0 1+(127255129/2000000000 : ℝ)*X 0 2+(8557771067/10000000000 : ℝ)*X 1 0+(2132885283/10000000000 : ℝ)*X 1 1+(127255129/2000000000 : ℝ)*X 1 2+(8557771067/10000000000 : ℝ)*X 2 0+(2132885283/10000000000 : ℝ)*X 2 1+(127255129/2000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c318053_s1_s1_20 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_21 : ((-787053479/10000000000 : ℝ)*X 0 0+(1546042961/2500000000 : ℝ)*X 0 1+(38277027/78125000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c318053_s1_s1_21 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_22 : ((12110617/20000000 : ℝ)*X 1 0+(-142057421/5000000000 : ℝ)*X 1 1+(5318386513/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c318053_s1_s1_22 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_23 : ((657726831/2000000000 : ℝ)*X 2 0+(1874696381/2500000000 : ℝ)*X 2 1+(-477920667/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c318053_s1_s1_23 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_27 : ((8833697611/10000000000 : ℝ)*X 0 0+(1287628281/10000000000 : ℝ)*X 0 1+(1143066023/10000000000 : ℝ)*X 0 2+(8833697611/10000000000 : ℝ)*X 1 0+(1287628281/10000000000 : ℝ)*X 1 1+(1143066023/10000000000 : ℝ)*X 1 2+(8833697611/10000000000 : ℝ)*X 2 0+(1287628281/10000000000 : ℝ)*X 2 1+(1143066023/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c318053_s1_s1_27 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have ratio_s1_0 : (0 : ℝ) ≤ ((47077/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(47077/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (919694831437927035744683726067/238570885719800000000000000000000000 : ℝ) := by norm_num
    linear_combination (515943/1000000000000 : ℝ)*(base8) + (667131/1000000000000 : ℝ)*(base49) + (47059072227/100000000000 : ℝ)*(base59) + (2111739086367/500000000000 : ℝ)*(major_s1_0) + (2111739086367/500000000000 : ℝ)*(major_s1_1) + (2111739086367/500000000000 : ℝ)*(major_s1_2) + (673321/125000000000 : ℝ)*(sp_s1_0) + (578829/250000000000 : ℝ)*(sp_s1_6) + (1533099370219/250000000000 : ℝ)*(sp_s1_7) + (613236716511/100000000000 : ℝ)*(sp_s1_8) + (3066195229571/500000000000 : ℝ)*(sp_s1_9) + (1157274680877/500000000000 : ℝ)*(sp_s1_13) + (36218277/1000000000000 : ℝ)*(sp_s1_15) + (2584849/200000000000 : ℝ)*(sp_s1_23) + (231455167707/100000000000 : ℝ)*(f.failure) + (6132403383387/1000000000000 : ℝ)*(f.sum) + (8052508518736186483/18868307950000000000000000000000 : ℝ)*base63 + (136079597833411/248650000000000000000000000 : ℝ)*base65 + (867704632227031/1897075000000000000000000000 : ℝ)*base67 + (14458987543097/62162500000000000000000000 : ℝ)*base69 + (2354643509865455533/6287861200000000000000000000000 : ℝ)*base71 + (2371244980269/1264400000000000000000000000 : ℝ)*base72 + (908739846573083/3794150000000000000000000000 : ℝ)*base75 + (6868346874033/50576000000000000000000000 : ℝ)*base77 + (30162387990396158609/95946465200000000000000000000000 : ℝ)*base79 + (207/400000000000000 : ℝ)*base86 + (207/400000000000000 : ℝ)*base88 + (207/400000000000000 : ℝ)*base90 + hcertificate_margin
  have ratio_s1_1 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(53273/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(53273/100000 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (154656608596487088151774042577/11928544285990000000000000000000000 : ℝ) := by norm_num
    linear_combination (84053837651/200000000000 : ℝ)*(base7) + (4820933/1000000000000 : ℝ)*(base59) + (1369759822333/500000000000 : ℝ)*(major_s1_0) + (1369759822333/500000000000 : ℝ)*(major_s1_1) + (1369759822333/500000000000 : ℝ)*(major_s1_2) + (213487/125000000000 : ℝ)*(sp_s1_0) + (33953941/1000000000000 : ℝ)*(sp_s1_2) + (64283147/1000000000000 : ℝ)*(sp_s1_7) + (54231433/1000000000000 : ℝ)*(sp_s1_8) + (3737619915819/1000000000000 : ℝ)*(sp_s1_14) + (3737631675431/1000000000000 : ℝ)*(sp_s1_15) + (1868825976461/500000000000 : ℝ)*(sp_s1_16) + (1921517892059/1000000000000 : ℝ)*(sp_s1_20) + (15902507/250000000000 : ℝ)*(sp_s1_27) + (187664039229/125000000000 : ℝ)*(f.failure) + (3737685906863/1000000000000 : ℝ)*(f.sum) + (8893843299986619947/18868307950000000000000000000000 : ℝ)*base63 + (1043023220055617/745950000000000000000000000 : ℝ)*base65 + (2420844959871249/1897075000000000000000000000 : ℝ)*base67 + (102660381111901/124325000000000000000000000 : ℝ)*base69 + (8344053095356423021/18863583600000000000000000000000 : ℝ)*base71 + (135675430211867/3793200000000000000000000000 : ℝ)*base73 + (576309094106249/474268750000000000000000000 : ℝ)*base75 + (597122469562613/758640000000000000000000000 : ℝ)*base77 + (6774798601365075233/287839395600000000000000000000000 : ℝ)*base79 + (1/1000000000000 : ℝ)*base80 + (1/1000000000000 : ℝ)*base83 + (529/500000000000000 : ℝ)*base86 + (529/500000000000000 : ℝ)*base88 + (529/500000000000000 : ℝ)*base90 + hcertificate_margin
  have ratio_s1_2 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(5131/10000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(5131/10000 : ℝ)*X 1 2) := by
    have hcertificate_margin : (0 : ℝ) ≤ (1981504722817283658511061614887/477141771439600000000000000000000000 : ℝ) := by norm_num
    linear_combination (38553159449/100000000000 : ℝ)*(base7) + (534309/200000000000 : ℝ)*(base11) + (6702191601/50000000000 : ℝ)*(base40) + (3365394167/100000000000 : ℝ)*(base59) + (2616907650159/1000000000000 : ℝ)*(major_s1_0) + (2616907650159/1000000000000 : ℝ)*(major_s1_1) + (2616907650159/1000000000000 : ℝ)*(major_s1_2) + (224807/250000000000 : ℝ)*(sp_s1_1) + (1635409/250000000000 : ℝ)*(sp_s1_2) + (5273597/200000000000 : ℝ)*(sp_s1_9) + (1789748209809/500000000000 : ℝ)*(sp_s1_21) + (715899638387/200000000000 : ℝ)*(sp_s1_22) + (1789733090771/500000000000 : ℝ)*(sp_s1_23) + (1819650049161/1000000000000 : ℝ)*(sp_s1_27) + (143411845467/100000000000 : ℝ)*(f.failure) + (3579499091163/1000000000000 : ℝ)*(f.sum) + (16882932005893066879/37736615900000000000000000000000 : ℝ)*base62 + (145186498180837/497300000000000000000000000 : ℝ)*base65 + (347926499572547/948537500000000000000000000 : ℝ)*base66 + (306656031926209/497300000000000000000000000 : ℝ)*base68 + (3272605892752530781/12575722400000000000000000000000 : ℝ)*base71 + (528885046397613/2528800000000000000000000000 : ℝ)*base72 + (2321507909368427/3794150000000000000000000000 : ℝ)*base74 + (90593644358123/505760000000000000000000000 : ℝ)*base76 + (16216396491709447807/191892930400000000000000000000000 : ℝ)*base78 + (33/400000000000000 : ℝ)*base87 + (33/400000000000000 : ℝ)*base89 + (33/400000000000000 : ℝ)*base91 + (1/1000000000000 : ℝ)*base93 + hcertificate_margin
  exact ⟨ratio_s1_0,ratio_s1_1,ratio_s1_2⟩

end HlawkaSchatten.DiagonalCutoff4

theorem solution (p : ℝ) (hpa : (39/8 : ℝ) ≤ p) (hpb : p ≤ (5 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (7299/4000 : ℝ) (34269/20000 : ℝ) (39911/50000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, false, true]])
    (hprev0 : (0 : ℝ) ≤ ((9483/12500 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(9483/12500 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(75883/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(75883/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(14919/20000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(14919/20000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((47077/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(47077/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(53273/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(53273/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(5131/10000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(5131/10000 : ℝ)*X 1 2) := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c318053_s1 p hpa hpb X hX hprev0

#print axioms solution
