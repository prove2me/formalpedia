-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c325054_s1
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-29T02:04:07.036083+00:00
-- url     : https://prove2.me/submissions/10750d68-949b-435c-9b97-dc6e845e985b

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
theorem collision_support_c325054_s1_s1_0 (p : ℝ) (hpa : (85/16 : ℝ) ≤ p) (hpb : p ≤ (87/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-867975751/10000000000 : ℝ)*x 0 + (2277359919/5000000000 : ℝ)*x 1 + (-6306865197/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (867975751/10000000000 : ℝ)^87 ≤ (625472253281/12500000000000 : ℝ)^71 := by
    have hnat : (867975751 : ℕ)^87*12500000000000^71 ≤ 625472253281^71*10000000000^87 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      867975751 10000000000 625472253281 12500000000000 87 71 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2277359919/5000000000 : ℝ)^87 ≤ (38150065155813/100000000000000 : ℝ)^71 := by
    have hnat : (2277359919 : ℕ)^87*100000000000000^71 ≤ 38150065155813^71*5000000000^87 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2277359919 5000000000 38150065155813 100000000000000 87 71 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (6306865197/10000000000 : ℝ)^87 ≤ (28423078402843/50000000000000 : ℝ)^71 := by
    have hnat : (6306865197 : ℕ)^87*50000000000000^71 ≤ 28423078402843^71*10000000000^87 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6306865197 10000000000 28423078402843 50000000000000 87 71 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (87/16 : ℝ)) 87 71 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-867975751/10000000000 : ℝ), (2277359919/5000000000 : ℝ), (-6306865197/10000000000 : ℝ)] ![(625472253281/12500000000000 : ℝ), (38150065155813/100000000000000 : ℝ), (28423078402843/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-867975751/10000000000 : ℝ)|^87 ≤ (625472253281/12500000000000 : ℝ)^71
        have hw : |(-867975751/10000000000 : ℝ)|=(867975751/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2277359919/5000000000 : ℝ)|^87 ≤ (38150065155813/100000000000000 : ℝ)^71
        have hw : |(2277359919/5000000000 : ℝ)|=(2277359919/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-6306865197/10000000000 : ℝ)|^87 ≤ (28423078402843/50000000000000 : ℝ)^71
        have hw : |(-6306865197/10000000000 : ℝ)|=(6306865197/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c325054_s1_s1_1 (p : ℝ) (hpa : (85/16 : ℝ) ≤ p) (hpb : p ≤ (87/16 : ℝ)) (x : Fin 3 → ℝ) :
    (2760287539/5000000000 : ℝ)*x 0 + (-234762623/1250000000 : ℝ)*x 1 + (-4620660123/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2760287539/5000000000 : ℝ)^87 ≤ (48288080493781/100000000000000 : ℝ)^71 := by
    have hnat : (2760287539 : ℕ)^87*100000000000000^71 ≤ 48288080493781^71*5000000000^87 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2760287539 5000000000 48288080493781 100000000000000 87 71 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (234762623/1250000000 : ℝ)^87 ≤ (12883977835097/100000000000000 : ℝ)^71 := by
    have hnat : (234762623 : ℕ)^87*100000000000000^71 ≤ 12883977835097^71*1250000000^87 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      234762623 1250000000 12883977835097 100000000000000 87 71 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4620660123/10000000000 : ℝ)^87 ≤ (4853492706913/12500000000000 : ℝ)^71 := by
    have hnat : (4620660123 : ℕ)^87*12500000000000^71 ≤ 4853492706913^71*10000000000^87 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4620660123 10000000000 4853492706913 12500000000000 87 71 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (87/16 : ℝ)) 87 71 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2760287539/5000000000 : ℝ), (-234762623/1250000000 : ℝ), (-4620660123/10000000000 : ℝ)] ![(48288080493781/100000000000000 : ℝ), (12883977835097/100000000000000 : ℝ), (4853492706913/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2760287539/5000000000 : ℝ)|^87 ≤ (48288080493781/100000000000000 : ℝ)^71
        have hw : |(2760287539/5000000000 : ℝ)|=(2760287539/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-234762623/1250000000 : ℝ)|^87 ≤ (12883977835097/100000000000000 : ℝ)^71
        have hw : |(-234762623/1250000000 : ℝ)|=(234762623/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-4620660123/10000000000 : ℝ)|^87 ≤ (4853492706913/12500000000000 : ℝ)^71
        have hw : |(-4620660123/10000000000 : ℝ)|=(4620660123/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c325054_s1_s1_2 (p : ℝ) (hpa : (85/16 : ℝ) ≤ p) (hpb : p ≤ (87/16 : ℝ)) (x : Fin 3 → ℝ) :
    (40063439/78125000 : ℝ)*x 0 + (5093357521/10000000000 : ℝ)*x 1 + (1788400393/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (40063439/78125000 : ℝ)^87 ≤ (2757253390911/6250000000000 : ℝ)^71 := by
    have hnat : (40063439 : ℕ)^87*6250000000000^71 ≤ 2757253390911^71*78125000^87 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      40063439 78125000 2757253390911 6250000000000 87 71 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5093357521/10000000000 : ℝ)^87 ≤ (10937471628617/25000000000000 : ℝ)^71 := by
    have hnat : (5093357521 : ℕ)^87*25000000000000^71 ≤ 10937471628617^71*10000000000^87 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5093357521 10000000000 10937471628617 25000000000000 87 71 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1788400393/10000000000 : ℝ)^87 ≤ (12134059221723/100000000000000 : ℝ)^71 := by
    have hnat : (1788400393 : ℕ)^87*100000000000000^71 ≤ 12134059221723^71*10000000000^87 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1788400393 10000000000 12134059221723 100000000000000 87 71 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (87/16 : ℝ)) 87 71 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(40063439/78125000 : ℝ), (5093357521/10000000000 : ℝ), (1788400393/10000000000 : ℝ)] ![(2757253390911/6250000000000 : ℝ), (10937471628617/25000000000000 : ℝ), (12134059221723/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(40063439/78125000 : ℝ)|^87 ≤ (2757253390911/6250000000000 : ℝ)^71
        have hw : |(40063439/78125000 : ℝ)|=(40063439/78125000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5093357521/10000000000 : ℝ)|^87 ≤ (10937471628617/25000000000000 : ℝ)^71
        have hw : |(5093357521/10000000000 : ℝ)|=(5093357521/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1788400393/10000000000 : ℝ)|^87 ≤ (12134059221723/100000000000000 : ℝ)^71
        have hw : |(1788400393/10000000000 : ℝ)|=(1788400393/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c325054_s1_s1_6 (p : ℝ) (hpa : (85/16 : ℝ) ≤ p) (hpb : p ≤ (87/16 : ℝ)) (x : Fin 3 → ℝ) :
    (2605305457/5000000000 : ℝ)*x 0 + (1036346827/2000000000 : ℝ)*x 1 + (-156836373/1000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2605305457/5000000000 : ℝ)^87 ≤ (1405849803297/3125000000000 : ℝ)^71 := by
    have hnat : (2605305457 : ℕ)^87*3125000000000^71 ≤ 1405849803297^71*5000000000^87 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2605305457 5000000000 1405849803297 3125000000000 87 71 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1036346827/2000000000 : ℝ)^87 ≤ (11170471415611/25000000000000 : ℝ)^71 := by
    have hnat : (1036346827 : ℕ)^87*25000000000000^71 ≤ 11170471415611^71*2000000000^87 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1036346827 2000000000 11170471415611 25000000000000 87 71 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (156836373/1000000000 : ℝ)^87 ≤ (51654603113/500000000000 : ℝ)^71 := by
    have hnat : (156836373 : ℕ)^87*500000000000^71 ≤ 51654603113^71*1000000000^87 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      156836373 1000000000 51654603113 500000000000 87 71 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (87/16 : ℝ)) 87 71 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2605305457/5000000000 : ℝ), (1036346827/2000000000 : ℝ), (-156836373/1000000000 : ℝ)] ![(1405849803297/3125000000000 : ℝ), (11170471415611/25000000000000 : ℝ), (51654603113/500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2605305457/5000000000 : ℝ)|^87 ≤ (1405849803297/3125000000000 : ℝ)^71
        have hw : |(2605305457/5000000000 : ℝ)|=(2605305457/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1036346827/2000000000 : ℝ)|^87 ≤ (11170471415611/25000000000000 : ℝ)^71
        have hw : |(1036346827/2000000000 : ℝ)|=(1036346827/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-156836373/1000000000 : ℝ)|^87 ≤ (51654603113/500000000000 : ℝ)^71
        have hw : |(-156836373/1000000000 : ℝ)|=(156836373/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c325054_s1_s1_7 (p : ℝ) (hpa : (85/16 : ℝ) ≤ p) (hpb : p ≤ (87/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-187952687/2500000000 : ℝ)*x 0 + (4242562941/10000000000 : ℝ)*x 1 + (-6665536203/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (187952687/2500000000 : ℝ)^87 ≤ (1049004187109/25000000000000 : ℝ)^71 := by
    have hnat : (187952687 : ℕ)^87*25000000000000^71 ≤ 1049004187109^71*2500000000^87 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      187952687 2500000000 1049004187109 25000000000000 87 71 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4242562941/10000000000 : ℝ)^87 ≤ (34971442257933/100000000000000 : ℝ)^71 := by
    have hnat : (4242562941 : ℕ)^87*100000000000000^71 ≤ 34971442257933^71*10000000000^87 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4242562941 10000000000 34971442257933 100000000000000 87 71 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (6665536203/10000000000 : ℝ)^87 ≤ (15208135242611/25000000000000 : ℝ)^71 := by
    have hnat : (6665536203 : ℕ)^87*25000000000000^71 ≤ 15208135242611^71*10000000000^87 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6665536203 10000000000 15208135242611 25000000000000 87 71 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (87/16 : ℝ)) 87 71 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-187952687/2500000000 : ℝ), (4242562941/10000000000 : ℝ), (-6665536203/10000000000 : ℝ)] ![(1049004187109/25000000000000 : ℝ), (34971442257933/100000000000000 : ℝ), (15208135242611/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-187952687/2500000000 : ℝ)|^87 ≤ (1049004187109/25000000000000 : ℝ)^71
        have hw : |(-187952687/2500000000 : ℝ)|=(187952687/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4242562941/10000000000 : ℝ)|^87 ≤ (34971442257933/100000000000000 : ℝ)^71
        have hw : |(4242562941/10000000000 : ℝ)|=(4242562941/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-6665536203/10000000000 : ℝ)|^87 ≤ (15208135242611/25000000000000 : ℝ)^71
        have hw : |(-6665536203/10000000000 : ℝ)|=(6665536203/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c325054_s1_s1_8 (p : ℝ) (hpa : (85/16 : ℝ) ≤ p) (hpb : p ≤ (87/16 : ℝ)) (x : Fin 3 → ℝ) :
    (1311591239/2500000000 : ℝ)*x 0 + (-1005805901/10000000000 : ℝ)*x 1 + (-555339609/1000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1311591239/2500000000 : ℝ)^87 ≤ (45365742060789/100000000000000 : ℝ)^71 := by
    have hnat : (1311591239 : ℕ)^87*100000000000000^71 ≤ 45365742060789^71*2500000000^87 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1311591239 2500000000 45365742060789 100000000000000 87 71 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1005805901/10000000000 : ℝ)^87 ≤ (2997082146023/50000000000000 : ℝ)^71 := by
    have hnat : (1005805901 : ℕ)^87*50000000000000^71 ≤ 2997082146023^71*10000000000^87 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1005805901 10000000000 2997082146023 50000000000000 87 71 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (555339609/1000000000 : ℝ)^87 ≤ (48640093635661/100000000000000 : ℝ)^71 := by
    have hnat : (555339609 : ℕ)^87*100000000000000^71 ≤ 48640093635661^71*1000000000^87 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      555339609 1000000000 48640093635661 100000000000000 87 71 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (87/16 : ℝ)) 87 71 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1311591239/2500000000 : ℝ), (-1005805901/10000000000 : ℝ), (-555339609/1000000000 : ℝ)] ![(45365742060789/100000000000000 : ℝ), (2997082146023/50000000000000 : ℝ), (48640093635661/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1311591239/2500000000 : ℝ)|^87 ≤ (45365742060789/100000000000000 : ℝ)^71
        have hw : |(1311591239/2500000000 : ℝ)|=(1311591239/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1005805901/10000000000 : ℝ)|^87 ≤ (2997082146023/50000000000000 : ℝ)^71
        have hw : |(-1005805901/10000000000 : ℝ)|=(1005805901/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-555339609/1000000000 : ℝ)|^87 ≤ (48640093635661/100000000000000 : ℝ)^71
        have hw : |(-555339609/1000000000 : ℝ)|=(555339609/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c325054_s1_s1_9 (p : ℝ) (hpa : (85/16 : ℝ) ≤ p) (hpb : p ≤ (87/16 : ℝ)) (x : Fin 3 → ℝ) :
    (4801159099/10000000000 : ℝ)*x 0 + (6058312387/10000000000 : ℝ)*x 1 + (8945421/100000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4801159099/10000000000 : ℝ)^87 ≤ (40694598461021/100000000000000 : ℝ)^71 := by
    have hnat : (4801159099 : ℕ)^87*100000000000000^71 ≤ 40694598461021^71*10000000000^87 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4801159099 10000000000 40694598461021 100000000000000 87 71 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (6058312387/10000000000 : ℝ)^87 ≤ (10822663273671/20000000000000 : ℝ)^71 := by
    have hnat : (6058312387 : ℕ)^87*20000000000000^71 ≤ 10822663273671^71*10000000000^87 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6058312387 10000000000 10822663273671 20000000000000 87 71 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (8945421/100000000 : ℝ)^87 ≤ (5192085153569/100000000000000 : ℝ)^71 := by
    have hnat : (8945421 : ℕ)^87*100000000000000^71 ≤ 5192085153569^71*100000000^87 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      8945421 100000000 5192085153569 100000000000000 87 71 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (87/16 : ℝ)) 87 71 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4801159099/10000000000 : ℝ), (6058312387/10000000000 : ℝ), (8945421/100000000 : ℝ)] ![(40694598461021/100000000000000 : ℝ), (10822663273671/20000000000000 : ℝ), (5192085153569/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4801159099/10000000000 : ℝ)|^87 ≤ (40694598461021/100000000000000 : ℝ)^71
        have hw : |(4801159099/10000000000 : ℝ)|=(4801159099/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(6058312387/10000000000 : ℝ)|^87 ≤ (10822663273671/20000000000000 : ℝ)^71
        have hw : |(6058312387/10000000000 : ℝ)|=(6058312387/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(8945421/100000000 : ℝ)|^87 ≤ (5192085153569/100000000000000 : ℝ)^71
        have hw : |(8945421/100000000 : ℝ)|=(8945421/100000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c325054_s1_s1_13 (p : ℝ) (hpa : (85/16 : ℝ) ≤ p) (hpb : p ≤ (87/16 : ℝ)) (x : Fin 3 → ℝ) :
    (1249024383/2500000000 : ℝ)*x 0 + (3027708413/5000000000 : ℝ)*x 1 + (-601106499/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1249024383/2500000000 : ℝ)^87 ≤ (8545682277057/20000000000000 : ℝ)^71 := by
    have hnat : (1249024383 : ℕ)^87*20000000000000^71 ≤ 8545682277057^71*2500000000^87 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1249024383 2500000000 8545682277057 20000000000000 87 71 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3027708413/5000000000 : ℝ)^87 ≤ (27040813166701/50000000000000 : ℝ)^71 := by
    have hnat : (3027708413 : ℕ)^87*50000000000000^71 ≤ 27040813166701^71*5000000000^87 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3027708413 5000000000 27040813166701 50000000000000 87 71 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (601106499/10000000000 : ℝ)^87 ≤ (99686321097/3125000000000 : ℝ)^71 := by
    have hnat : (601106499 : ℕ)^87*3125000000000^71 ≤ 99686321097^71*10000000000^87 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      601106499 10000000000 99686321097 3125000000000 87 71 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (87/16 : ℝ)) 87 71 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1249024383/2500000000 : ℝ), (3027708413/5000000000 : ℝ), (-601106499/10000000000 : ℝ)] ![(8545682277057/20000000000000 : ℝ), (27040813166701/50000000000000 : ℝ), (99686321097/3125000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1249024383/2500000000 : ℝ)|^87 ≤ (8545682277057/20000000000000 : ℝ)^71
        have hw : |(1249024383/2500000000 : ℝ)|=(1249024383/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3027708413/5000000000 : ℝ)|^87 ≤ (27040813166701/50000000000000 : ℝ)^71
        have hw : |(3027708413/5000000000 : ℝ)|=(3027708413/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-601106499/10000000000 : ℝ)|^87 ≤ (99686321097/3125000000000 : ℝ)^71
        have hw : |(-601106499/10000000000 : ℝ)|=(601106499/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c325054_s1_s1_14 (p : ℝ) (hpa : (85/16 : ℝ) ≤ p) (hpb : p ≤ (87/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-145419029/5000000000 : ℝ)*x 0 + (17908207/39062500 : ℝ)*x 1 + (-3305963441/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (145419029/5000000000 : ℝ)^87 ≤ (1310484221537/100000000000000 : ℝ)^71 := by
    have hnat : (145419029 : ℕ)^87*100000000000000^71 ≤ 1310484221537^71*5000000000^87 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      145419029 5000000000 1310484221537 100000000000000 87 71 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (17908207/39062500 : ℝ)^87 ≤ (38455948159189/100000000000000 : ℝ)^71 := by
    have hnat : (17908207 : ℕ)^87*100000000000000^71 ≤ 38455948159189^71*39062500^87 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      17908207 39062500 38455948159189 100000000000000 87 71 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3305963441/5000000000 : ℝ)^87 ≤ (15058391902471/25000000000000 : ℝ)^71 := by
    have hnat : (3305963441 : ℕ)^87*25000000000000^71 ≤ 15058391902471^71*5000000000^87 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3305963441 5000000000 15058391902471 25000000000000 87 71 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (87/16 : ℝ)) 87 71 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-145419029/5000000000 : ℝ), (17908207/39062500 : ℝ), (-3305963441/5000000000 : ℝ)] ![(1310484221537/100000000000000 : ℝ), (38455948159189/100000000000000 : ℝ), (15058391902471/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-145419029/5000000000 : ℝ)|^87 ≤ (1310484221537/100000000000000 : ℝ)^71
        have hw : |(-145419029/5000000000 : ℝ)|=(145419029/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(17908207/39062500 : ℝ)|^87 ≤ (38455948159189/100000000000000 : ℝ)^71
        have hw : |(17908207/39062500 : ℝ)|=(17908207/39062500 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-3305963441/5000000000 : ℝ)|^87 ≤ (15058391902471/25000000000000 : ℝ)^71
        have hw : |(-3305963441/5000000000 : ℝ)|=(3305963441/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c325054_s1_s1_15 (p : ℝ) (hpa : (85/16 : ℝ) ≤ p) (hpb : p ≤ (87/16 : ℝ)) (x : Fin 3 → ℝ) :
    (2458439411/5000000000 : ℝ)*x 0 + (-287382747/2000000000 : ℝ)*x 1 + (-1392540979/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2458439411/5000000000 : ℝ)^87 ≤ (41899716426877/100000000000000 : ℝ)^71 := by
    have hnat : (2458439411 : ℕ)^87*100000000000000^71 ≤ 41899716426877^71*5000000000^87 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2458439411 5000000000 41899716426877 100000000000000 87 71 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (287382747/2000000000 : ℝ)^87 ≤ (371206792647/4000000000000 : ℝ)^71 := by
    have hnat : (287382747 : ℕ)^87*4000000000000^71 ≤ 371206792647^71*2000000000^87 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      287382747 2000000000 371206792647 4000000000000 87 71 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1392540979/2500000000 : ℝ)^87 ≤ (9764022749469/20000000000000 : ℝ)^71 := by
    have hnat : (1392540979 : ℕ)^87*20000000000000^71 ≤ 9764022749469^71*2500000000^87 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1392540979 2500000000 9764022749469 20000000000000 87 71 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (87/16 : ℝ)) 87 71 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2458439411/5000000000 : ℝ), (-287382747/2000000000 : ℝ), (-1392540979/2500000000 : ℝ)] ![(41899716426877/100000000000000 : ℝ), (371206792647/4000000000000 : ℝ), (9764022749469/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2458439411/5000000000 : ℝ)|^87 ≤ (41899716426877/100000000000000 : ℝ)^71
        have hw : |(2458439411/5000000000 : ℝ)|=(2458439411/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-287382747/2000000000 : ℝ)|^87 ≤ (371206792647/4000000000000 : ℝ)^71
        have hw : |(-287382747/2000000000 : ℝ)|=(287382747/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1392540979/2500000000 : ℝ)|^87 ≤ (9764022749469/20000000000000 : ℝ)^71
        have hw : |(-1392540979/2500000000 : ℝ)|=(1392540979/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c325054_s1_s1_16 (p : ℝ) (hpa : (85/16 : ℝ) ≤ p) (hpb : p ≤ (87/16 : ℝ)) (x : Fin 3 → ℝ) :
    (6110273937/10000000000 : ℝ)*x 0 + (2378881169/5000000000 : ℝ)*x 1 + (877774279/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (6110273937/10000000000 : ℝ)^87 ≤ (10936516164947/20000000000000 : ℝ)^71 := by
    have hnat : (6110273937 : ℕ)^87*20000000000000^71 ≤ 10936516164947^71*10000000000^87 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6110273937 10000000000 10936516164947 20000000000000 87 71 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2378881169/5000000000 : ℝ)^87 ≤ (40244336439589/100000000000000 : ℝ)^71 := by
    have hnat : (2378881169 : ℕ)^87*100000000000000^71 ≤ 40244336439589^71*5000000000^87 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2378881169 5000000000 40244336439589 100000000000000 87 71 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (877774279/10000000000 : ℝ)^87 ≤ (5073082720783/100000000000000 : ℝ)^71 := by
    have hnat : (877774279 : ℕ)^87*100000000000000^71 ≤ 5073082720783^71*10000000000^87 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      877774279 10000000000 5073082720783 100000000000000 87 71 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (87/16 : ℝ)) 87 71 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(6110273937/10000000000 : ℝ), (2378881169/5000000000 : ℝ), (877774279/10000000000 : ℝ)] ![(10936516164947/20000000000000 : ℝ), (40244336439589/100000000000000 : ℝ), (5073082720783/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(6110273937/10000000000 : ℝ)|^87 ≤ (10936516164947/20000000000000 : ℝ)^71
        have hw : |(6110273937/10000000000 : ℝ)|=(6110273937/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2378881169/5000000000 : ℝ)|^87 ≤ (40244336439589/100000000000000 : ℝ)^71
        have hw : |(2378881169/5000000000 : ℝ)|=(2378881169/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(877774279/10000000000 : ℝ)|^87 ≤ (5073082720783/100000000000000 : ℝ)^71
        have hw : |(877774279/10000000000 : ℝ)|=(877774279/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c325054_s1_s1_20 (p : ℝ) (hpa : (85/16 : ℝ) ≤ p) (hpb : p ≤ (87/16 : ℝ)) (x : Fin 3 → ℝ) :
    (752659393/1250000000 : ℝ)*x 0 + (4928348481/10000000000 : ℝ)*x 1 + (-30517629/400000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (752659393/1250000000 : ℝ)^87 ≤ (10741645127523/20000000000000 : ℝ)^71 := by
    have hnat : (752659393 : ℕ)^87*20000000000000^71 ≤ 10741645127523^71*1250000000^87 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      752659393 1250000000 10741645127523 20000000000000 87 71 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4928348481/10000000000 : ℝ)^87 ≤ (21009756866937/50000000000000 : ℝ)^71 := by
    have hnat : (4928348481 : ℕ)^87*50000000000000^71 ≤ 21009756866937^71*10000000000^87 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4928348481 10000000000 21009756866937 50000000000000 87 71 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (30517629/400000000 : ℝ)^87 ≤ (1068065155047/25000000000000 : ℝ)^71 := by
    have hnat : (30517629 : ℕ)^87*25000000000000^71 ≤ 1068065155047^71*400000000^87 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      30517629 400000000 1068065155047 25000000000000 87 71 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (87/16 : ℝ)) 87 71 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(752659393/1250000000 : ℝ), (4928348481/10000000000 : ℝ), (-30517629/400000000 : ℝ)] ![(10741645127523/20000000000000 : ℝ), (21009756866937/50000000000000 : ℝ), (1068065155047/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(752659393/1250000000 : ℝ)|^87 ≤ (10741645127523/20000000000000 : ℝ)^71
        have hw : |(752659393/1250000000 : ℝ)|=(752659393/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4928348481/10000000000 : ℝ)|^87 ≤ (21009756866937/50000000000000 : ℝ)^71
        have hw : |(4928348481/10000000000 : ℝ)|=(4928348481/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-30517629/400000000 : ℝ)|^87 ≤ (1068065155047/25000000000000 : ℝ)^71
        have hw : |(-30517629/400000000 : ℝ)|=(30517629/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c325054_s1_s1_21 (p : ℝ) (hpa : (85/16 : ℝ) ≤ p) (hpb : p ≤ (87/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-12375051/1000000000 : ℝ)*x 0 + (2601600893/5000000000 : ℝ)*x 1 + (-1221118359/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (12375051/1000000000 : ℝ)^87 ≤ (28746068147/6250000000000 : ℝ)^71 := by
    have hnat : (12375051 : ℕ)^87*6250000000000^71 ≤ 28746068147^71*1000000000^87 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      12375051 1000000000 28746068147 6250000000000 87 71 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2601600893/5000000000 : ℝ)^87 ≤ (44908822117481/100000000000000 : ℝ)^71 := by
    have hnat : (2601600893 : ℕ)^87*100000000000000^71 ≤ 44908822117481^71*5000000000^87 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2601600893 5000000000 44908822117481 100000000000000 87 71 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1221118359/2000000000 : ℝ)^87 ≤ (27315620386563/50000000000000 : ℝ)^71 := by
    have hnat : (1221118359 : ℕ)^87*50000000000000^71 ≤ 27315620386563^71*2000000000^87 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1221118359 2000000000 27315620386563 50000000000000 87 71 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (87/16 : ℝ)) 87 71 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-12375051/1000000000 : ℝ), (2601600893/5000000000 : ℝ), (-1221118359/2000000000 : ℝ)] ![(28746068147/6250000000000 : ℝ), (44908822117481/100000000000000 : ℝ), (27315620386563/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-12375051/1000000000 : ℝ)|^87 ≤ (28746068147/6250000000000 : ℝ)^71
        have hw : |(-12375051/1000000000 : ℝ)|=(12375051/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2601600893/5000000000 : ℝ)|^87 ≤ (44908822117481/100000000000000 : ℝ)^71
        have hw : |(2601600893/5000000000 : ℝ)|=(2601600893/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1221118359/2000000000 : ℝ)|^87 ≤ (27315620386563/50000000000000 : ℝ)^71
        have hw : |(-1221118359/2000000000 : ℝ)|=(1221118359/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c325054_s1_s1_22 (p : ℝ) (hpa : (85/16 : ℝ) ≤ p) (hpb : p ≤ (87/16 : ℝ)) (x : Fin 3 → ℝ) :
    (50428427/80000000 : ℝ)*x 0 + (-79290099/625000000 : ℝ)*x 1 + (-26672063/62500000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (50428427/80000000 : ℝ)^87 ≤ (11361916269919/20000000000000 : ℝ)^71 := by
    have hnat : (50428427 : ℕ)^87*20000000000000^71 ≤ 11361916269919^71*80000000^87 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      50428427 80000000 11361916269919 20000000000000 87 71 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (79290099/625000000 : ℝ)^87 ≤ (7966626914131/100000000000000 : ℝ)^71 := by
    have hnat : (79290099 : ℕ)^87*100000000000000^71 ≤ 7966626914131^71*625000000^87 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      79290099 625000000 7966626914131 100000000000000 87 71 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (26672063/62500000 : ℝ)^87 ≤ (1408951668651/4000000000000 : ℝ)^71 := by
    have hnat : (26672063 : ℕ)^87*4000000000000^71 ≤ 1408951668651^71*62500000^87 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      26672063 62500000 1408951668651 4000000000000 87 71 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (87/16 : ℝ)) 87 71 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(50428427/80000000 : ℝ), (-79290099/625000000 : ℝ), (-26672063/62500000 : ℝ)] ![(11361916269919/20000000000000 : ℝ), (7966626914131/100000000000000 : ℝ), (1408951668651/4000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(50428427/80000000 : ℝ)|^87 ≤ (11361916269919/20000000000000 : ℝ)^71
        have hw : |(50428427/80000000 : ℝ)|=(50428427/80000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-79290099/625000000 : ℝ)|^87 ≤ (7966626914131/100000000000000 : ℝ)^71
        have hw : |(-79290099/625000000 : ℝ)|=(79290099/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-26672063/62500000 : ℝ)|^87 ≤ (1408951668651/4000000000000 : ℝ)^71
        have hw : |(-26672063/62500000 : ℝ)|=(26672063/62500000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c325054_s1_s1_23 (p : ℝ) (hpa : (85/16 : ℝ) ≤ p) (hpb : p ≤ (87/16 : ℝ)) (x : Fin 3 → ℝ) :
    (2469504191/5000000000 : ℝ)*x 0 + (2628941009/5000000000 : ℝ)*x 1 + (909040959/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2469504191/5000000000 : ℝ)^87 ≤ (42130909699109/100000000000000 : ℝ)^71 := by
    have hnat : (2469504191 : ℕ)^87*100000000000000^71 ≤ 42130909699109^71*5000000000^87 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2469504191 5000000000 42130909699109 100000000000000 87 71 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2628941009/5000000000 : ℝ)^87 ≤ (5685975472367/12500000000000 : ℝ)^71 := by
    have hnat : (2628941009 : ℕ)^87*12500000000000^71 ≤ 5685975472367^71*5000000000^87 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2628941009 5000000000 5685975472367 12500000000000 87 71 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (909040959/5000000000 : ℝ)^87 ≤ (12381286514521/100000000000000 : ℝ)^71 := by
    have hnat : (909040959 : ℕ)^87*100000000000000^71 ≤ 12381286514521^71*5000000000^87 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      909040959 5000000000 12381286514521 100000000000000 87 71 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (87/16 : ℝ)) 87 71 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2469504191/5000000000 : ℝ), (2628941009/5000000000 : ℝ), (909040959/5000000000 : ℝ)] ![(42130909699109/100000000000000 : ℝ), (5685975472367/12500000000000 : ℝ), (12381286514521/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2469504191/5000000000 : ℝ)|^87 ≤ (42130909699109/100000000000000 : ℝ)^71
        have hw : |(2469504191/5000000000 : ℝ)|=(2469504191/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2628941009/5000000000 : ℝ)|^87 ≤ (5685975472367/12500000000000 : ℝ)^71
        have hw : |(2628941009/5000000000 : ℝ)|=(2628941009/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(909040959/5000000000 : ℝ)|^87 ≤ (12381286514521/100000000000000 : ℝ)^71
        have hw : |(909040959/5000000000 : ℝ)|=(909040959/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c325054_s1_s1_27 (p : ℝ) (hpa : (85/16 : ℝ) ≤ p) (hpb : p ≤ (87/16 : ℝ)) (x : Fin 3 → ℝ) :
    (5875403777/10000000000 : ℝ)*x 0 + (4778340641/10000000000 : ℝ)*x 1 + (-598835187/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5875403777/10000000000 : ℝ)^87 ≤ (52118256620749/100000000000000 : ℝ)^71 := by
    have hnat : (5875403777 : ℕ)^87*100000000000000^71 ≤ 52118256620749^71*10000000000^87 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5875403777 10000000000 52118256620749 100000000000000 87 71 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4778340641/10000000000 : ℝ)^87 ≤ (40457731249821/100000000000000 : ℝ)^71 := by
    have hnat : (4778340641 : ℕ)^87*100000000000000^71 ≤ 40457731249821^71*10000000000^87 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4778340641 10000000000 40457731249821 100000000000000 87 71 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (598835187/5000000000 : ℝ)^87 ≤ (1484802422391/20000000000000 : ℝ)^71 := by
    have hnat : (598835187 : ℕ)^87*20000000000000^71 ≤ 1484802422391^71*5000000000^87 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      598835187 5000000000 1484802422391 20000000000000 87 71 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (87/16 : ℝ)) 87 71 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5875403777/10000000000 : ℝ), (4778340641/10000000000 : ℝ), (-598835187/5000000000 : ℝ)] ![(52118256620749/100000000000000 : ℝ), (40457731249821/100000000000000 : ℝ), (1484802422391/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5875403777/10000000000 : ℝ)|^87 ≤ (52118256620749/100000000000000 : ℝ)^71
        have hw : |(5875403777/10000000000 : ℝ)|=(5875403777/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4778340641/10000000000 : ℝ)|^87 ≤ (40457731249821/100000000000000 : ℝ)^71
        have hw : |(4778340641/10000000000 : ℝ)|=(4778340641/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-598835187/5000000000 : ℝ)|^87 ≤ (1484802422391/20000000000000 : ℝ)^71
        have hw : |(-598835187/5000000000 : ℝ)|=(598835187/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_c325054_s1 (p : ℝ) (hpa : (85/16 : ℝ) ≤ p) (hpb : p ≤ (87/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (200939/100000 : ℝ) (33069/20000 : ℝ) (81317/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, false]])
    (hprev0 : (0 : ℝ) ≤ ((16177/25000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(16177/25000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(2729/4000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(2729/4000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-60187/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-60187/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((1403/4000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(1403/4000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(18467/50000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(18467/50000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-2487/10000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-2487/10000 : ℝ)*X 1 2) := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : RawLinearData _ _ X N P T := raw_linear_data (by linarith : (1 : ℝ) ≤ p) X hX.raw
  have bounds := raw_linear_data_bounds f (by norm_num)
  have main0 : (81317/100000 : ℝ)*P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.main 0
    change (81317/100000 : ℝ)*P 0 ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order0 : 0 ≤ ((1 : ℝ)*(X 1 2+X 2 2)) ∧ ((1 : ℝ)*(X 1 2+X 2 2)) ≤ ((1 : ℝ)*(X 1 1+X 2 1)) ∧ ((1 : ℝ)*(X 1 1+X 2 1)) ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.ordered 0
    change 0 ≤ ((1 : ℝ)*pair X 0 2) ∧ ((1 : ℝ)*pair X 0 2) ≤ ((1 : ℝ)*pair X 0 1) ∧ ((1 : ℝ)*pair X 0 1) ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main1 : (81317/100000 : ℝ)*P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.main 1
    change (81317/100000 : ℝ)*P 1 ≤ ((1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order1 : 0 ≤ ((-1 : ℝ)*(X 0 2+X 2 2)) ∧ ((-1 : ℝ)*(X 0 2+X 2 2)) ≤ ((1 : ℝ)*(X 0 0+X 2 0)) ∧ ((1 : ℝ)*(X 0 0+X 2 0)) ≤ ((1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.ordered 1
    change 0 ≤ ((-1 : ℝ)*pair X 1 2) ∧ ((-1 : ℝ)*pair X 1 2) ≤ ((1 : ℝ)*pair X 1 0) ∧ ((1 : ℝ)*pair X 1 0) ≤ ((1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main2 : (81317/100000 : ℝ)*P 2 ≤ ((-1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.main 2
    change (81317/100000 : ℝ)*P 2 ≤ ((-1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order2 : 0 ≤ ((1 : ℝ)*(X 0 1+X 1 1)) ∧ ((1 : ℝ)*(X 0 1+X 1 1)) ≤ ((1 : ℝ)*(X 0 0+X 1 0)) ∧ ((1 : ℝ)*(X 0 0+X 1 0)) ≤ ((-1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.ordered 2
    change 0 ≤ ((1 : ℝ)*pair X 2 1) ∧ ((1 : ℝ)*pair X 2 1) ≤ ((1 : ℝ)*pair X 2 0) ∧ ((1 : ℝ)*pair X 2 0) ≤ ((-1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have base11 : ((1 : ℝ)*X 0 1+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    linarith only [(f.coord 0 1).2]
  have base23 : ((1 : ℝ)*X 2 1+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    linarith only [(f.coord 2 1).2]
  have base39 : ((-1 : ℝ)*X 1 2+(-1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order0.1]
  have base40 : ((-1 : ℝ)*X 1 1+(1 : ℝ)*X 1 2+(-1 : ℝ)*X 2 1+(1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order0.2.1]
  have base49 : ((1 : ℝ)*X 0 2+(1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order1.1]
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
  have s1_pow0 : (16177/25000 : ℝ) ^ (85/16 : ℝ) ≤ (4950901160623440061/50000000000000000000 : ℝ) := by
    have hpowers : (16177/25000 : ℝ)^85 ≤ (4950901160623440061/50000000000000000000 : ℝ)^16 := by
      have hnat : (16177 : ℕ)^85*50000000000000000000^16 ≤ 4950901160623440061^16*25000^85 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        16177 25000 4950901160623440061 50000000000000000000 85 16 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (16177/25000 : ℝ)) (X := (4950901160623440061/50000000000000000000 : ℝ)) (by norm_num) (by norm_num) 85 16 (by norm_num) hpowers
    exact h
  have s1_corner0a : (54950901160623440061/50000000000000000000 : ℝ) ≤ (2035862997571697/2000000000000000 : ℝ) ^ (85/16 : ℝ) := by
    have hpowers : (54950901160623440061/50000000000000000000 : ℝ)^16 ≤ (2035862997571697/2000000000000000 : ℝ)^85 := by
      have hnat : (54950901160623440061 : ℕ)^16*2000000000000000^85 ≤ 2035862997571697^85*50000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        54950901160623440061 50000000000000000000 2035862997571697 2000000000000000 16 85 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2035862997571697/2000000000000000 : ℝ)) (X := (54950901160623440061/50000000000000000000 : ℝ)) (by norm_num) 85 16 (by norm_num) hpowers
    exact h
  have s1_corner0b : (29950901160623440061/25000000000000000000 : ℝ) ≤ (10345960165457019/10000000000000000 : ℝ) ^ (85/16 : ℝ) := by
    have hpowers : (29950901160623440061/25000000000000000000 : ℝ)^16 ≤ (10345960165457019/10000000000000000 : ℝ)^85 := by
      have hnat : (29950901160623440061 : ℕ)^16*10000000000000000^85 ≤ 10345960165457019^85*25000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        29950901160623440061 25000000000000000000 10345960165457019 10000000000000000 16 85 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10345960165457019/10000000000000000 : ℝ)) (X := (29950901160623440061/25000000000000000000 : ℝ)) (by norm_num) 85 16 (by norm_num) hpowers
    exact h
  have major_s1_0 : P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0))+(35862997571697/1294160000000000 : ℝ)*((1 : ℝ)*(X 1 1+X 2 1))+(83322588799267/3235400000000000 : ℝ)*((1 : ℝ)*(X 1 2+X 2 2)) := by
    have hh := chart_majorant (a := (85/16 : ℝ)) (rho := (16177/25000 : ℝ)) (alpha := (35862997571697/1294160000000000 : ℝ)) (beta := (83322588799267/3235400000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s1_pow0,s1_corner0a]) (by linarith only [s1_pow0,s1_corner0b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, false]] hX 0 (by
        change ((1 : ℝ)*pair X 0 1) ≤ (16177/25000 : ℝ)*((1 : ℝ)*pair X 0 0)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s0_0])
    change lpNorm p (pair X 0) ≤ ((1 : ℝ)*pair X 0 0)+(35862997571697/1294160000000000 : ℝ)*((1 : ℝ)*pair X 0 1)+(83322588799267/3235400000000000 : ℝ)*((1 : ℝ)*pair X 0 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s1_pow1 : (2729/4000 : ℝ) ^ (85/16 : ℝ) ≤ (1280929190433261/9765625000000000 : ℝ) := by
    have hpowers : (2729/4000 : ℝ)^85 ≤ (1280929190433261/9765625000000000 : ℝ)^16 := by
      have hnat : (2729 : ℕ)^85*9765625000000000^16 ≤ 1280929190433261^16*4000^85 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2729 4000 1280929190433261 9765625000000000 85 16 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (2729/4000 : ℝ)) (X := (1280929190433261/9765625000000000 : ℝ)) (by norm_num) (by norm_num) 85 16 (by norm_num) hpowers
    exact h
  have s1_corner1a : (11046554190433261/9765625000000000 : ℝ) ≤ (1023471208502717/1000000000000000 : ℝ) ^ (85/16 : ℝ) := by
    have hpowers : (11046554190433261/9765625000000000 : ℝ)^16 ≤ (1023471208502717/1000000000000000 : ℝ)^85 := by
      have hnat : (11046554190433261 : ℕ)^16*1000000000000000^85 ≤ 1023471208502717^85*9765625000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        11046554190433261 9765625000000000 1023471208502717 1000000000000000 16 85 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (1023471208502717/1000000000000000 : ℝ)) (X := (11046554190433261/9765625000000000 : ℝ)) (by norm_num) 85 16 (by norm_num) hpowers
    exact h
  have s1_corner1b : (6163741690433261/4882812500000000 : ℝ) ≤ (10448274876084253/10000000000000000 : ℝ) ^ (85/16 : ℝ) := by
    have hpowers : (6163741690433261/4882812500000000 : ℝ)^16 ≤ (10448274876084253/10000000000000000 : ℝ)^85 := by
      have hnat : (6163741690433261 : ℕ)^16*10000000000000000^85 ≤ 10448274876084253^85*4882812500000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        6163741690433261 4882812500000000 10448274876084253 10000000000000000 16 85 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10448274876084253/10000000000000000 : ℝ)) (X := (6163741690433261/4882812500000000 : ℝ)) (by norm_num) 85 16 (by norm_num) hpowers
    exact h
  have major_s1_1 : P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1))+(23471208502717/682250000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 2 0))+(213562791057083/6822500000000000 : ℝ)*((-1 : ℝ)*(X 0 2+X 2 2)) := by
    have hh := chart_majorant (a := (85/16 : ℝ)) (rho := (2729/4000 : ℝ)) (alpha := (23471208502717/682250000000000 : ℝ)) (beta := (213562791057083/6822500000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s1_pow1,s1_corner1a]) (by linarith only [s1_pow1,s1_corner1b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, false]] hX 1 (by
        change ((1 : ℝ)*pair X 1 0) ≤ (2729/4000 : ℝ)*((1 : ℝ)*pair X 1 1)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s0_1])
    change lpNorm p (pair X 1) ≤ ((1 : ℝ)*pair X 1 1)+(23471208502717/682250000000000 : ℝ)*((1 : ℝ)*pair X 1 0)+(213562791057083/6822500000000000 : ℝ)*((-1 : ℝ)*pair X 1 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s1_pow2 : (60187/100000 : ℝ) ^ (85/16 : ℝ) ≤ (6739195818909394657/100000000000000000000 : ℝ) := by
    have hpowers : (60187/100000 : ℝ)^85 ≤ (6739195818909394657/100000000000000000000 : ℝ)^16 := by
      have hnat : (60187 : ℕ)^85*100000000000000000000^16 ≤ 6739195818909394657^16*100000^85 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        60187 100000 6739195818909394657 100000000000000000000 85 16 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (60187/100000 : ℝ)) (X := (6739195818909394657/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 85 16 (by norm_num) hpowers
    exact h
  have s1_corner2a : (106739195818909394657/100000000000000000000 : ℝ) ≤ (1012352040655881/1000000000000000 : ℝ) ^ (85/16 : ℝ) := by
    have hpowers : (106739195818909394657/100000000000000000000 : ℝ)^16 ≤ (1012352040655881/1000000000000000 : ℝ)^85 := by
      have hnat : (106739195818909394657 : ℕ)^16*1000000000000000^85 ≤ 1012352040655881^85*100000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        106739195818909394657 100000000000000000000 1012352040655881 1000000000000000 16 85 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (1012352040655881/1000000000000000 : ℝ)) (X := (106739195818909394657/100000000000000000000 : ℝ)) (by norm_num) 85 16 (by norm_num) hpowers
    exact h
  have s1_corner2b : (56739195818909394657/50000000000000000000 : ℝ) ≤ (10240863961118291/10000000000000000 : ℝ) ^ (85/16 : ℝ) := by
    have hpowers : (56739195818909394657/50000000000000000000 : ℝ)^16 ≤ (10240863961118291/10000000000000000 : ℝ)^85 := by
      have hnat : (56739195818909394657 : ℕ)^16*10000000000000000^85 ≤ 10240863961118291^85*50000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        56739195818909394657 50000000000000000000 10240863961118291 10000000000000000 16 85 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10240863961118291/10000000000000000 : ℝ)) (X := (56739195818909394657/50000000000000000000 : ℝ)) (by norm_num) 85 16 (by norm_num) hpowers
    exact h
  have major_s1_2 : P 2 ≤ ((-1 : ℝ)*(X 0 2+X 1 2))+(12352040655881/601870000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 1 0))+(117343554559481/6018700000000000 : ℝ)*((1 : ℝ)*(X 0 1+X 1 1)) := by
    have hh := chart_majorant (a := (85/16 : ℝ)) (rho := (60187/100000 : ℝ)) (alpha := (12352040655881/601870000000000 : ℝ)) (beta := (117343554559481/6018700000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s1_pow2,s1_corner2a]) (by linarith only [s1_pow2,s1_corner2b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, false]] hX 2 (by
        change ((1 : ℝ)*pair X 2 0) ≤ (60187/100000 : ℝ)*((-1 : ℝ)*pair X 2 2)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s0_2])
    change lpNorm p (pair X 2) ≤ ((-1 : ℝ)*pair X 2 2)+(12352040655881/601870000000000 : ℝ)*((1 : ℝ)*pair X 2 0)+(117343554559481/6018700000000000 : ℝ)*((1 : ℝ)*pair X 2 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have sp_s1_0 : ((-867975751/10000000000 : ℝ)*X 0 0+(2277359919/5000000000 : ℝ)*X 0 1+(-6306865197/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c325054_s1_s1_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_1 : ((2760287539/5000000000 : ℝ)*X 1 0+(-234762623/1250000000 : ℝ)*X 1 1+(-4620660123/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c325054_s1_s1_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_2 : ((40063439/78125000 : ℝ)*X 2 0+(5093357521/10000000000 : ℝ)*X 2 1+(1788400393/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c325054_s1_s1_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_6 : ((2605305457/5000000000 : ℝ)*X 0 0+(1036346827/2000000000 : ℝ)*X 0 1+(-156836373/1000000000 : ℝ)*X 0 2+(2605305457/5000000000 : ℝ)*X 1 0+(1036346827/2000000000 : ℝ)*X 1 1+(-156836373/1000000000 : ℝ)*X 1 2+(2605305457/5000000000 : ℝ)*X 2 0+(1036346827/2000000000 : ℝ)*X 2 1+(-156836373/1000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c325054_s1_s1_6 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_7 : ((-187952687/2500000000 : ℝ)*X 0 0+(4242562941/10000000000 : ℝ)*X 0 1+(-6665536203/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c325054_s1_s1_7 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_8 : ((1311591239/2500000000 : ℝ)*X 1 0+(-1005805901/10000000000 : ℝ)*X 1 1+(-555339609/1000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c325054_s1_s1_8 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_9 : ((4801159099/10000000000 : ℝ)*X 2 0+(6058312387/10000000000 : ℝ)*X 2 1+(8945421/100000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c325054_s1_s1_9 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_13 : ((1249024383/2500000000 : ℝ)*X 0 0+(3027708413/5000000000 : ℝ)*X 0 1+(-601106499/10000000000 : ℝ)*X 0 2+(1249024383/2500000000 : ℝ)*X 1 0+(3027708413/5000000000 : ℝ)*X 1 1+(-601106499/10000000000 : ℝ)*X 1 2+(1249024383/2500000000 : ℝ)*X 2 0+(3027708413/5000000000 : ℝ)*X 2 1+(-601106499/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c325054_s1_s1_13 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_14 : ((-145419029/5000000000 : ℝ)*X 0 0+(17908207/39062500 : ℝ)*X 0 1+(-3305963441/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c325054_s1_s1_14 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_15 : ((2458439411/5000000000 : ℝ)*X 1 0+(-287382747/2000000000 : ℝ)*X 1 1+(-1392540979/2500000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c325054_s1_s1_15 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_16 : ((6110273937/10000000000 : ℝ)*X 2 0+(2378881169/5000000000 : ℝ)*X 2 1+(877774279/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c325054_s1_s1_16 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_20 : ((752659393/1250000000 : ℝ)*X 0 0+(4928348481/10000000000 : ℝ)*X 0 1+(-30517629/400000000 : ℝ)*X 0 2+(752659393/1250000000 : ℝ)*X 1 0+(4928348481/10000000000 : ℝ)*X 1 1+(-30517629/400000000 : ℝ)*X 1 2+(752659393/1250000000 : ℝ)*X 2 0+(4928348481/10000000000 : ℝ)*X 2 1+(-30517629/400000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c325054_s1_s1_20 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_21 : ((-12375051/1000000000 : ℝ)*X 0 0+(2601600893/5000000000 : ℝ)*X 0 1+(-1221118359/2000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c325054_s1_s1_21 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_22 : ((50428427/80000000 : ℝ)*X 1 0+(-79290099/625000000 : ℝ)*X 1 1+(-26672063/62500000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c325054_s1_s1_22 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_23 : ((2469504191/5000000000 : ℝ)*X 2 0+(2628941009/5000000000 : ℝ)*X 2 1+(909040959/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c325054_s1_s1_23 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_27 : ((5875403777/10000000000 : ℝ)*X 0 0+(4778340641/10000000000 : ℝ)*X 0 1+(-598835187/5000000000 : ℝ)*X 0 2+(5875403777/10000000000 : ℝ)*X 1 0+(4778340641/10000000000 : ℝ)*X 1 1+(-598835187/5000000000 : ℝ)*X 1 2+(5875403777/10000000000 : ℝ)*X 2 0+(4778340641/10000000000 : ℝ)*X 2 1+(-598835187/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c325054_s1_s1_27 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have ratio_s1_0 : (0 : ℝ) ≤ ((1403/4000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(1403/4000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (11202537605905529254051844721189/1660673421981875000000000000000000000 : ℝ) := by norm_num
    linear_combination (373019/50000000000 : ℝ)*(base23) + (14964724421/25000000000 : ℝ)*(base39) + (109850588883/250000000000 : ℝ)*(base60) + (2720249104221/500000000000 : ℝ)*(major_s1_0) + (2720249104221/500000000000 : ℝ)*(major_s1_1) + (2720249104221/500000000000 : ℝ)*(major_s1_2) + (8039743/500000000000 : ℝ)*(sp_s1_6) + (4086718155963/500000000000 : ℝ)*(sp_s1_7) + (255419116131/31250000000 : ℝ)*(sp_s1_8) + (1021678616511/125000000000 : ℝ)*(sp_s1_9) + (2707521137501/1000000000000 : ℝ)*(sp_s1_13) + (20639371/1000000000000 : ℝ)*(sp_s1_14) + (1413597/31250000000 : ℝ)*(sp_s1_15) + (5139707/250000000000 : ℝ)*(sp_s1_23) + (2707537216987/1000000000000 : ℝ)*(f.failure) + (3990945777/488281250 : ℝ)*(f.sum) + (3369141865244058309/20531290375000000000000000000000 : ℝ)*base63 + (415483664529511/3009350000000000000000000000 : ℝ)*base65 + (22827516645121/426406250000000000000000000 : ℝ)*base66 + (47360498693829/60187000000000000000000000 : ℝ)*base69 + (17158146333327609217/194729019800000000000000000000000 : ℝ)*base70 + (1781681900682283/1617700000000000000000000000 : ℝ)*base72 + (189575696313757/341125000000000000000000000 : ℝ)*base75 + (556421492908669/647080000000000000000000000 : ℝ)*base77 + (49522852729304239097/110367582500000000000000000000000 : ℝ)*base78 + (1/1000000000000 : ℝ)*base81 + (49207/100000000000000000 : ℝ)*base86 + (49207/100000000000000000 : ℝ)*base88 + (49207/100000000000000000 : ℝ)*base90 + hcertificate_margin
  have ratio_s1_1 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(18467/50000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(18467/50000 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (250440301558218927207979112616159/13285387375855000000000000000000000000 : ℝ) := by norm_num
    linear_combination (542784416093/1000000000000 : ℝ)*(base39) + (418083/100000000000 : ℝ)*(base49) + (97228159941/1000000000000 : ℝ)*(base60) + (5457878546989/1000000000000 : ℝ)*(major_s1_0) + (5457878546989/1000000000000 : ℝ)*(major_s1_1) + (5457878546989/1000000000000 : ℝ)*(major_s1_2) + (16518157/125000000000 : ℝ)*(sp_s1_0) + (82437383/500000000000 : ℝ)*(sp_s1_8) + (1024922967787/125000000000 : ℝ)*(sp_s1_14) + (8199399159023/1000000000000 : ℝ)*(sp_s1_15) + (8199564033789/1000000000000 : ℝ)*(sp_s1_16) + (2715844230621/1000000000000 : ℝ)*(sp_s1_20) + (48146237/1000000000000 : ℝ)*(sp_s1_21) + (171272979/500000000000 : ℝ)*(sp_s1_27) + (1358093388289/500000000000 : ℝ)*(f.failure) + (8199564033789/1000000000000 : ℝ)*(f.sum) + (1019932148644177443/5132822593750000000000000000000 : ℝ)*base62 + (1527502813730561/6018700000000000000000000000 : ℝ)*base64 + (3141533116812087/6822500000000000000000000000 : ℝ)*base66 + (15543507200161/120374000000000000000000000 : ℝ)*base69 + (216271506331198548353/389458039600000000000000000000000 : ℝ)*base70 + (1221686608704437/3235400000000000000000000000 : ℝ)*base72 + (29500555059281/341125000000000000000000000 : ℝ)*base74 + (2454625954443/1294160000000000000000000000 : ℝ)*base76 + (51308274611543464623/220735165000000000000000000000000 : ℝ)*base78 + (46629/50000000000000000 : ℝ)*base86 + (46629/50000000000000000 : ℝ)*base88 + (46629/50000000000000000 : ℝ)*base90 + (1/1000000000000 : ℝ)*base93 + hcertificate_margin
  have ratio_s1_2 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-2487/10000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-2487/10000 : ℝ)*X 1 2) := by
    have hcertificate_margin : (0 : ℝ) ≤ (33485859052008629880905509790013/2657077475171000000000000000000000000 : ℝ) := by norm_num
    linear_combination (10165139/1000000000000 : ℝ)*(base11) + (500460236331/500000000000 : ℝ)*(base39) + (2521/100000000000 : ℝ)*(base40) + (4568718743129/1000000000000 : ℝ)*(major_s1_0) + (4568718743129/1000000000000 : ℝ)*(major_s1_1) + (4568718743129/1000000000000 : ℝ)*(major_s1_2) + (46769923/1000000000000 : ℝ)*(sp_s1_0) + (197987/25000000000 : ℝ)*(sp_s1_1) + (4790463/31250000000 : ℝ)*(sp_s1_2) + (61037011/1000000000000 : ℝ)*(sp_s1_9) + (1715922981789/250000000000 : ℝ)*(sp_s1_21) + (3431870471369/500000000000 : ℝ)*(sp_s1_22) + (6863534530391/1000000000000 : ℝ)*(sp_s1_23) + (1136842211599/500000000000 : ℝ)*(sp_s1_27) + (1136842211599/500000000000 : ℝ)*(f.failure) + (3431874431109/500000000000 : ℝ)*(f.sum) + (6406065196034990259/41062580750000000000000000000000 : ℝ)*base62 + (2235044382268911/6018700000000000000000000000 : ℝ)*base64 + (2163413665539043/6822500000000000000000000000 : ℝ)*base67 + (223239708048083/601870000000000000000000000 : ℝ)*base68 + (126676620009565702413/389458039600000000000000000000000 : ℝ)*base70 + (658586103333723/3235400000000000000000000000 : ℝ)*base73 + (72056052363383/170562500000000000000000000 : ℝ)*base74 + (759817123186271/1294160000000000000000000000 : ℝ)*base76 + (9749433924806249603/220735165000000000000000000000000 : ℝ)*base78 + (41461/50000000000000000 : ℝ)*base87 + (41461/50000000000000000 : ℝ)*base89 + (41461/50000000000000000 : ℝ)*base91 + hcertificate_margin
  exact ⟨ratio_s1_0,ratio_s1_1,ratio_s1_2⟩

end HlawkaSchatten.DiagonalCutoff4

theorem solution (p : ℝ) (hpa : (85/16 : ℝ) ≤ p) (hpb : p ≤ (87/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (200939/100000 : ℝ) (33069/20000 : ℝ) (81317/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, false]])
    (hprev0 : (0 : ℝ) ≤ ((16177/25000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(16177/25000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(2729/4000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(2729/4000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-60187/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-60187/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((1403/4000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(1403/4000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(18467/50000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(18467/50000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-2487/10000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-2487/10000 : ℝ)*X 1 2) := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c325054_s1 p hpa hpb X hX hprev0

#print axioms solution
