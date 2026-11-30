-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1234_b3
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T16:16:27.533082+00:00
-- url     : https://prove2.me/submissions/6195da88-acda-4f4e-9451-7a811cb3a778

import Theorems.hex_2f.hex_cb.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_majorant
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
theorem frame_box_of_interval_base {p k A d ell u v w rho lo : ℝ}
    (base : ∀ X : Fin 3 → Fin 3 → ℝ, Frame p k A d X →
      (∀ i h, i ≠ h → 0 ≤ pair X i h) →
      (∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i) →
      (∀ i h, i ≠ h → lo*pair X i i ≤ pair X i h) →
      -u ≤ X 0 0 ∧ X 0 0 ≤ -ell ∧ v ≤ X 0 1 ∧ X 0 1 ≤ w)
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p k A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i)
    (hlower : ∀ i h, i ≠ h → lo*pair X i i ≤ pair X i h) :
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
    · intro i j hij
      rw [pair_relabel]
      exact hlower (e i) (e j) (e.injective.ne hij)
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

theorem frame_interval_of_base {p k A d rho lo R L : ℝ}
    (base : ∀ X : Fin 3 → Fin 3 → ℝ, Frame p k A d X →
      (∀ i h, i ≠ h → 0 ≤ pair X i h) →
      (∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i) →
      (∀ i h, i ≠ h → lo*pair X i i ≤ pair X i h) →
      L*pair X 0 0 ≤ pair X 0 1 ∧ pair X 0 1 ≤ R*pair X 0 0)
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p k A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i)
    (hlower : ∀ i h, i ≠ h → lo*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → L*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ R*pair X i i := by
  have permuted (e : Equiv.Perm (Fin 3)) :
      L*pair X (e 0) (e 0) ≤ pair X (e 0) (e 1) ∧
        pair X (e 0) (e 1) ≤ R*pair X (e 0) (e 0) := by
    have hh := base (relabel e X) (frame_relabel hX e)
      (fun i j hij => by rw [pair_relabel];exact hsign (e i) (e j) (e.injective.ne hij))
      (fun i j hij => by rw [pair_relabel];exact hratio (e i) (e j) (e.injective.ne hij))
      (fun i j hij => by rw [pair_relabel];exact hlower (e i) (e j) (e.injective.ne hij))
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


theorem rectangle_pair_majorant {p a lo hi c alpha : ℝ}
    (hp : 1 ≤ p) (ha : 0 < a) (hap : a ≤ p)
    (hlo : 0 ≤ lo) (hlohi : lo < hi) (hhi : hi ≤ 1) (halpha : 0 ≤ alpha)
    (hc : 1 ≤ c+2*alpha*lo)
    (hcorner00 : 1+2*lo^a ≤ (c+2*alpha*lo)^a)
    (hcorner10 : 1+hi^a+lo^a ≤ (c+alpha*(hi+lo))^a)
    (hcorner11 : 1+2*hi^a ≤ (c+2*alpha*hi)^a)
    (X : Fin 3 → Fin 3 → ℝ)
    (hmain : ∀ i, 0 ≤ pair X i i)
    (hlower : ∀ i h, i ≠ h → lo*pair X i i ≤ pair X i h)
    (hupper : ∀ i h, i ≠ h → |pair X i h| ≤ hi*pair X i i)
    (i j l : Fin 3) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    lpNorm p (pair X i) ≤ c*pair X i i+alpha*(pair X i j+pair X i l) := by
  have hh := rectangle_majorant hp ha hap hlo hlohi hhi halpha hc hcorner00 hcorner10 hcorner11
    (hmain i) (hlower i j hij) ((le_abs_self _).trans (hupper i j hij))
    (hlower i l hil) ((le_abs_self _).trans (hupper i l hil))
  have he : lpNorm p (pair X i) =
      (|pair X i i|^p+|pair X i j|^p+|pair X i l|^p)^(1/p) := by
    simp only [lpNorm,Real.norm_eq_abs]
    congr 1
    fin_cases i <;> fin_cases j <;> fin_cases l <;> try contradiction
    all_goals simp [Fin.sum_univ_three] <;> ring
  rw [he]
  exact hh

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
theorem support_rectangle_w1234_box_0 (p : ℝ) (hpa : (4213/1024 : ℝ) ≤ p) (hpb : p ≤ (8427/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (-1999704883/10000000000 : ℝ)*x 0 + (5374964963/10000000000 : ℝ)*x 1 + (5374964797/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1999704883/10000000000 : ℝ)^8427 ≤ (5963601284047/50000000000000 : ℝ)^6379 := by
    have hnat : (1999704883 : ℕ)^8427*50000000000000^6379 ≤ 5963601284047^6379*10000000000^8427 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1999704883 10000000000 5963601284047 50000000000000 8427 6379 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5374964963/10000000000 : ℝ)^8427 ≤ (22018199804739/50000000000000 : ℝ)^6379 := by
    have hnat : (5374964963 : ℕ)^8427*50000000000000^6379 ≤ 22018199804739^6379*10000000000^8427 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5374964963 10000000000 22018199804739 50000000000000 8427 6379 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5374964797/10000000000 : ℝ)^8427 ≤ (44036397812823/100000000000000 : ℝ)^6379 := by
    have hnat : (5374964797 : ℕ)^8427*100000000000000^6379 ≤ 44036397812823^6379*10000000000^8427 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5374964797 10000000000 44036397812823 100000000000000 8427 6379 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8427/2048 : ℝ)) 8427 6379 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1999704883/10000000000 : ℝ), (5374964963/10000000000 : ℝ), (5374964797/10000000000 : ℝ)] ![(5963601284047/50000000000000 : ℝ), (22018199804739/50000000000000 : ℝ), (44036397812823/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1999704883/10000000000 : ℝ)|^8427 ≤ (5963601284047/50000000000000 : ℝ)^6379
        have hw : |(-1999704883/10000000000 : ℝ)|=(1999704883/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5374964963/10000000000 : ℝ)|^8427 ≤ (22018199804739/50000000000000 : ℝ)^6379
        have hw : |(5374964963/10000000000 : ℝ)|=(5374964963/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5374964797/10000000000 : ℝ)|^8427 ≤ (44036397812823/100000000000000 : ℝ)^6379
        have hw : |(5374964797/10000000000 : ℝ)|=(5374964797/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1234_box_1 (p : ℝ) (hpa : (4213/1024 : ℝ) ≤ p) (hpb : p ≤ (8427/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (5296736443/10000000000 : ℝ)*x 0 + (-1053005653/5000000000 : ℝ)*x 1 + (2687482639/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5296736443/10000000000 : ℝ)^8427 ≤ (43191699689569/100000000000000 : ℝ)^6379 := by
    have hnat : (5296736443 : ℕ)^8427*100000000000000^6379 ≤ 43191699689569^6379*10000000000^8427 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5296736443 10000000000 43191699689569 100000000000000 8427 6379 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1053005653/5000000000 : ℝ)^8427 ≤ (3192974319857/25000000000000 : ℝ)^6379 := by
    have hnat : (1053005653 : ℕ)^8427*25000000000000^6379 ≤ 3192974319857^6379*5000000000^8427 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1053005653 5000000000 3192974319857 25000000000000 8427 6379 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2687482639/5000000000 : ℝ)^8427 ≤ (44036403018793/100000000000000 : ℝ)^6379 := by
    have hnat : (2687482639 : ℕ)^8427*100000000000000^6379 ≤ 44036403018793^6379*5000000000^8427 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2687482639 5000000000 44036403018793 100000000000000 8427 6379 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8427/2048 : ℝ)) 8427 6379 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5296736443/10000000000 : ℝ), (-1053005653/5000000000 : ℝ), (2687482639/5000000000 : ℝ)] ![(43191699689569/100000000000000 : ℝ), (3192974319857/25000000000000 : ℝ), (44036403018793/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5296736443/10000000000 : ℝ)|^8427 ≤ (43191699689569/100000000000000 : ℝ)^6379
        have hw : |(5296736443/10000000000 : ℝ)|=(5296736443/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1053005653/5000000000 : ℝ)|^8427 ≤ (3192974319857/25000000000000 : ℝ)^6379
        have hw : |(-1053005653/5000000000 : ℝ)|=(1053005653/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2687482639/5000000000 : ℝ)|^8427 ≤ (44036403018793/100000000000000 : ℝ)^6379
        have hw : |(2687482639/5000000000 : ℝ)|=(2687482639/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1234_box_2 (p : ℝ) (hpa : (4213/1024 : ℝ) ≤ p) (hpb : p ≤ (8427/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (165523051/312500000 : ℝ)*x 0 + (1343741217/2500000000 : ℝ)*x 1 + (-105300513/500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (165523051/312500000 : ℝ)^8427 ≤ (10797928124487/25000000000000 : ℝ)^6379 := by
    have hnat : (165523051 : ℕ)^8427*25000000000000^6379 ≤ 10797928124487^6379*312500000^8427 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      165523051 312500000 10797928124487 25000000000000 8427 6379 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1343741217/2500000000 : ℝ)^8427 ≤ (5504549822659/12500000000000 : ℝ)^6379 := by
    have hnat : (1343741217 : ℕ)^8427*12500000000000^6379 ≤ 5504549822659^6379*2500000000^8427 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1343741217 2500000000 5504549822659 12500000000000 8427 6379 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (105300513/500000000 : ℝ)^8427 ≤ (20435022239/160000000000 : ℝ)^6379 := by
    have hnat : (105300513 : ℕ)^8427*160000000000^6379 ≤ 20435022239^6379*500000000^8427 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      105300513 500000000 20435022239 160000000000 8427 6379 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8427/2048 : ℝ)) 8427 6379 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(165523051/312500000 : ℝ), (1343741217/2500000000 : ℝ), (-105300513/500000000 : ℝ)] ![(10797928124487/25000000000000 : ℝ), (5504549822659/12500000000000 : ℝ), (20435022239/160000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(165523051/312500000 : ℝ)|^8427 ≤ (10797928124487/25000000000000 : ℝ)^6379
        have hw : |(165523051/312500000 : ℝ)|=(165523051/312500000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1343741217/2500000000 : ℝ)|^8427 ≤ (5504549822659/12500000000000 : ℝ)^6379
        have hw : |(1343741217/2500000000 : ℝ)|=(1343741217/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-105300513/500000000 : ℝ)|^8427 ≤ (20435022239/160000000000 : ℝ)^6379
        have hw : |(-105300513/500000000 : ℝ)|=(105300513/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1234_box_3 (p : ℝ) (hpa : (4213/1024 : ℝ) ≤ p) (hpb : p ≤ (8427/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (4458485313/10000000000 : ℝ)*x 0 + (4300614513/10000000000 : ℝ)*x 1 + (4300614501/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4458485313/10000000000 : ℝ)^8427 ≤ (34399943028871/100000000000000 : ℝ)^6379 := by
    have hnat : (4458485313 : ℕ)^8427*100000000000000^6379 ≤ 34399943028871^6379*10000000000^8427 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4458485313 10000000000 34399943028871 100000000000000 8427 6379 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4300614513/10000000000 : ℝ)^8427 ≤ (6560005708403/20000000000000 : ℝ)^6379 := by
    have hnat : (4300614513 : ℕ)^8427*20000000000000^6379 ≤ 6560005708403^6379*10000000000^8427 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4300614513 10000000000 6560005708403 20000000000000 8427 6379 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4300614501/10000000000 : ℝ)^8427 ≤ (3280002842111/10000000000000 : ℝ)^6379 := by
    have hnat : (4300614501 : ℕ)^8427*10000000000000^6379 ≤ 3280002842111^6379*10000000000^8427 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4300614501 10000000000 3280002842111 10000000000000 8427 6379 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8427/2048 : ℝ)) 8427 6379 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4458485313/10000000000 : ℝ), (4300614513/10000000000 : ℝ), (4300614501/10000000000 : ℝ)] ![(34399943028871/100000000000000 : ℝ), (6560005708403/20000000000000 : ℝ), (3280002842111/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4458485313/10000000000 : ℝ)|^8427 ≤ (34399943028871/100000000000000 : ℝ)^6379
        have hw : |(4458485313/10000000000 : ℝ)|=(4458485313/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4300614513/10000000000 : ℝ)|^8427 ≤ (6560005708403/20000000000000 : ℝ)^6379
        have hw : |(4300614513/10000000000 : ℝ)|=(4300614513/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4300614501/10000000000 : ℝ)|^8427 ≤ (3280002842111/10000000000000 : ℝ)^6379
        have hw : |(4300614501/10000000000 : ℝ)|=(4300614501/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1234_box_4 (p : ℝ) (hpa : (4213/1024 : ℝ) ≤ p) (hpb : p ≤ (8427/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (-562246303/2500000000 : ℝ)*x 0 + (1320550167/2500000000 : ℝ)*x 1 + (52822007/100000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (562246303/2500000000 : ℝ)^8427 ≤ (557185298623/4000000000000 : ℝ)^6379 := by
    have hnat : (562246303 : ℕ)^8427*4000000000000^6379 ≤ 557185298623^6379*2500000000^8427 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      562246303 2500000000 557185298623 4000000000000 8427 6379 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1320550167/2500000000 : ℝ)^8427 ≤ (21517591792019/50000000000000 : ℝ)^6379 := by
    have hnat : (1320550167 : ℕ)^8427*50000000000000^6379 ≤ 21517591792019^6379*2500000000^8427 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1320550167 2500000000 21517591792019 50000000000000 8427 6379 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (52822007/100000000 : ℝ)^8427 ≤ (43035183928451/100000000000000 : ℝ)^6379 := by
    have hnat : (52822007 : ℕ)^8427*100000000000000^6379 ≤ 43035183928451^6379*100000000^8427 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      52822007 100000000 43035183928451 100000000000000 8427 6379 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8427/2048 : ℝ)) 8427 6379 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-562246303/2500000000 : ℝ), (1320550167/2500000000 : ℝ), (52822007/100000000 : ℝ)] ![(557185298623/4000000000000 : ℝ), (21517591792019/50000000000000 : ℝ), (43035183928451/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-562246303/2500000000 : ℝ)|^8427 ≤ (557185298623/4000000000000 : ℝ)^6379
        have hw : |(-562246303/2500000000 : ℝ)|=(562246303/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1320550167/2500000000 : ℝ)|^8427 ≤ (21517591792019/50000000000000 : ℝ)^6379
        have hw : |(1320550167/2500000000 : ℝ)|=(1320550167/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(52822007/100000000 : ℝ)|^8427 ≤ (43035183928451/100000000000000 : ℝ)^6379
        have hw : |(52822007/100000000 : ℝ)|=(52822007/100000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1234_box_5 (p : ℝ) (hpa : (4213/1024 : ℝ) ≤ p) (hpb : p ≤ (8427/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (2681070571/5000000000 : ℝ)*x 0 + (-2142763363/10000000000 : ℝ)*x 1 + (5282200651/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2681070571/5000000000 : ℝ)^8427 ≤ (43897657736627/100000000000000 : ℝ)^6379 := by
    have hnat : (2681070571 : ℕ)^8427*100000000000000^6379 ≤ 43897657736627^6379*5000000000^8427 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2681070571 5000000000 43897657736627 100000000000000 8427 6379 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2142763363/10000000000 : ℝ)^8427 ≤ (3266789711151/25000000000000 : ℝ)^6379 := by
    have hnat : (2142763363 : ℕ)^8427*25000000000000^6379 ≤ 3266789711151^6379*10000000000^8427 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2142763363 10000000000 3266789711151 25000000000000 8427 6379 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5282200651/10000000000 : ℝ)^8427 ≤ (43035183401069/100000000000000 : ℝ)^6379 := by
    have hnat : (5282200651 : ℕ)^8427*100000000000000^6379 ≤ 43035183401069^6379*10000000000^8427 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5282200651 10000000000 43035183401069 100000000000000 8427 6379 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8427/2048 : ℝ)) 8427 6379 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2681070571/5000000000 : ℝ), (-2142763363/10000000000 : ℝ), (5282200651/10000000000 : ℝ)] ![(43897657736627/100000000000000 : ℝ), (3266789711151/25000000000000 : ℝ), (43035183401069/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2681070571/5000000000 : ℝ)|^8427 ≤ (43897657736627/100000000000000 : ℝ)^6379
        have hw : |(2681070571/5000000000 : ℝ)|=(2681070571/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2142763363/10000000000 : ℝ)|^8427 ≤ (3266789711151/25000000000000 : ℝ)^6379
        have hw : |(-2142763363/10000000000 : ℝ)|=(2142763363/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5282200651/10000000000 : ℝ)|^8427 ≤ (43035183401069/100000000000000 : ℝ)^6379
        have hw : |(5282200651/10000000000 : ℝ)|=(5282200651/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1234_box_6 (p : ℝ) (hpa : (4213/1024 : ℝ) ≤ p) (hpb : p ≤ (8427/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (5362141109/10000000000 : ℝ)*x 0 + (5282200663/10000000000 : ℝ)*x 1 + (-2142763391/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5362141109/10000000000 : ℝ)^8427 ≤ (8779531475947/20000000000000 : ℝ)^6379 := by
    have hnat : (5362141109 : ℕ)^8427*20000000000000^6379 ≤ 8779531475947^6379*10000000000^8427 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5362141109 10000000000 8779531475947 20000000000000 8427 6379 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5282200663/10000000000 : ℝ)^8427 ≤ (2689698970639/6250000000000 : ℝ)^6379 := by
    have hnat : (5282200663 : ℕ)^8427*6250000000000^6379 ≤ 2689698970639^6379*10000000000^8427 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5282200663 10000000000 2689698970639 6250000000000 8427 6379 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2142763391/10000000000 : ℝ)^8427 ≤ (13067159070177/100000000000000 : ℝ)^6379 := by
    have hnat : (2142763391 : ℕ)^8427*100000000000000^6379 ≤ 13067159070177^6379*10000000000^8427 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2142763391 10000000000 13067159070177 100000000000000 8427 6379 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8427/2048 : ℝ)) 8427 6379 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5362141109/10000000000 : ℝ), (5282200663/10000000000 : ℝ), (-2142763391/10000000000 : ℝ)] ![(8779531475947/20000000000000 : ℝ), (2689698970639/6250000000000 : ℝ), (13067159070177/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5362141109/10000000000 : ℝ)|^8427 ≤ (8779531475947/20000000000000 : ℝ)^6379
        have hw : |(5362141109/10000000000 : ℝ)|=(5362141109/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5282200663/10000000000 : ℝ)|^8427 ≤ (2689698970639/6250000000000 : ℝ)^6379
        have hw : |(5282200663/10000000000 : ℝ)|=(5282200663/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2142763391/10000000000 : ℝ)|^8427 ≤ (13067159070177/100000000000000 : ℝ)^6379
        have hw : |(-2142763391/10000000000 : ℝ)|=(2142763391/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1234_box_7 (p : ℝ) (hpa : (4213/1024 : ℝ) ≤ p) (hpb : p ≤ (8427/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (848972701/2000000000 : ℝ)*x 0 + (4407405303/10000000000 : ℝ)*x 1 + (881481043/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (848972701/2000000000 : ℝ)^8427 ≤ (16119742440017/50000000000000 : ℝ)^6379 := by
    have hnat : (848972701 : ℕ)^8427*50000000000000^6379 ≤ 16119742440017^6379*2000000000^8427 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      848972701 2000000000 16119742440017 50000000000000 8427 6379 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4407405303/10000000000 : ℝ)^8427 ≤ (16940128999409/50000000000000 : ℝ)^6379 := by
    have hnat : (4407405303 : ℕ)^8427*50000000000000^6379 ≤ 16940128999409^6379*10000000000^8427 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4407405303 10000000000 16940128999409 50000000000000 8427 6379 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (881481043/2000000000 : ℝ)^8427 ≤ (33880257105169/100000000000000 : ℝ)^6379 := by
    have hnat : (881481043 : ℕ)^8427*100000000000000^6379 ≤ 33880257105169^6379*2000000000^8427 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      881481043 2000000000 33880257105169 100000000000000 8427 6379 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8427/2048 : ℝ)) 8427 6379 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(848972701/2000000000 : ℝ), (4407405303/10000000000 : ℝ), (881481043/2000000000 : ℝ)] ![(16119742440017/50000000000000 : ℝ), (16940128999409/50000000000000 : ℝ), (33880257105169/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(848972701/2000000000 : ℝ)|^8427 ≤ (16119742440017/50000000000000 : ℝ)^6379
        have hw : |(848972701/2000000000 : ℝ)|=(848972701/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4407405303/10000000000 : ℝ)|^8427 ≤ (16940128999409/50000000000000 : ℝ)^6379
        have hw : |(4407405303/10000000000 : ℝ)|=(4407405303/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(881481043/2000000000 : ℝ)|^8427 ≤ (33880257105169/100000000000000 : ℝ)^6379
        have hw : |(881481043/2000000000 : ℝ)|=(881481043/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1234_box_8 (p : ℝ) (hpa : (4213/1024 : ℝ) ≤ p) (hpb : p ≤ (8427/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (-2196757051/10000000000 : ℝ)*x 0 + (521894023/1000000000 : ℝ)*x 1 + (1346144649/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2196757051/10000000000 : ℝ)^8427 ≤ (1687986182437/12500000000000 : ℝ)^6379 := by
    have hnat : (2196757051 : ℕ)^8427*12500000000000^6379 ≤ 1687986182437^6379*10000000000^8427 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2196757051 10000000000 1687986182437 12500000000000 8427 6379 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (521894023/1000000000 : ℝ)^8427 ≤ (42355630574497/100000000000000 : ℝ)^6379 := by
    have hnat : (521894023 : ℕ)^8427*100000000000000^6379 ≤ 42355630574497^6379*1000000000^8427 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      521894023 1000000000 42355630574497 100000000000000 8427 6379 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1346144649/2500000000 : ℝ)^8427 ≤ (44140479954273/100000000000000 : ℝ)^6379 := by
    have hnat : (1346144649 : ℕ)^8427*100000000000000^6379 ≤ 44140479954273^6379*2500000000^8427 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1346144649 2500000000 44140479954273 100000000000000 8427 6379 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8427/2048 : ℝ)) 8427 6379 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-2196757051/10000000000 : ℝ), (521894023/1000000000 : ℝ), (1346144649/2500000000 : ℝ)] ![(1687986182437/12500000000000 : ℝ), (42355630574497/100000000000000 : ℝ), (44140479954273/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-2196757051/10000000000 : ℝ)|^8427 ≤ (1687986182437/12500000000000 : ℝ)^6379
        have hw : |(-2196757051/10000000000 : ℝ)|=(2196757051/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(521894023/1000000000 : ℝ)|^8427 ≤ (42355630574497/100000000000000 : ℝ)^6379
        have hw : |(521894023/1000000000 : ℝ)|=(521894023/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1346144649/2500000000 : ℝ)|^8427 ≤ (44140479954273/100000000000000 : ℝ)^6379
        have hw : |(1346144649/2500000000 : ℝ)|=(1346144649/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1234_box_9 (p : ℝ) (hpa : (4213/1024 : ℝ) ≤ p) (hpb : p ≤ (8427/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (1322488997/2500000000 : ℝ)*x 0 + (-52553361/250000000 : ℝ)*x 1 + (673072327/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1322488997/2500000000 : ℝ)^8427 ≤ (5389834119377/12500000000000 : ℝ)^6379 := by
    have hnat : (1322488997 : ℕ)^8427*12500000000000^6379 ≤ 5389834119377^6379*2500000000^8427 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1322488997 2500000000 5389834119377 12500000000000 8427 6379 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (52553361/250000000 : ℝ)^8427 ≤ (254816937171/2000000000000 : ℝ)^6379 := by
    have hnat : (52553361 : ℕ)^8427*2000000000000^6379 ≤ 254816937171^6379*250000000^8427 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      52553361 250000000 254816937171 2000000000000 8427 6379 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (673072327/1250000000 : ℝ)^8427 ≤ (22070240085431/50000000000000 : ℝ)^6379 := by
    have hnat : (673072327 : ℕ)^8427*50000000000000^6379 ≤ 22070240085431^6379*1250000000^8427 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      673072327 1250000000 22070240085431 50000000000000 8427 6379 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8427/2048 : ℝ)) 8427 6379 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1322488997/2500000000 : ℝ), (-52553361/250000000 : ℝ), (673072327/1250000000 : ℝ)] ![(5389834119377/12500000000000 : ℝ), (254816937171/2000000000000 : ℝ), (22070240085431/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1322488997/2500000000 : ℝ)|^8427 ≤ (5389834119377/12500000000000 : ℝ)^6379
        have hw : |(1322488997/2500000000 : ℝ)|=(1322488997/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-52553361/250000000 : ℝ)|^8427 ≤ (254816937171/2000000000000 : ℝ)^6379
        have hw : |(-52553361/250000000 : ℝ)|=(52553361/250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(673072327/1250000000 : ℝ)|^8427 ≤ (22070240085431/50000000000000 : ℝ)^6379
        have hw : |(673072327/1250000000 : ℝ)|=(673072327/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1234_box_10 (p : ℝ) (hpa : (4213/1024 : ℝ) ≤ p) (hpb : p ≤ (8427/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (1322488999/2500000000 : ℝ)*x 0 + (1076915719/2000000000 : ℝ)*x 1 + (-2102134457/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1322488999/2500000000 : ℝ)^8427 ≤ (1077966826029/2500000000000 : ℝ)^6379 := by
    have hnat : (1322488999 : ℕ)^8427*2500000000000^6379 ≤ 1077966826029^6379*2500000000^8427 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1322488999 2500000000 1077966826029 2500000000000 8427 6379 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1076915719/2000000000 : ℝ)^8427 ≤ (11035119985861/25000000000000 : ℝ)^6379 := by
    have hnat : (1076915719 : ℕ)^8427*25000000000000^6379 ≤ 11035119985861^6379*2000000000^8427 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1076915719 2000000000 11035119985861 25000000000000 8427 6379 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2102134457/10000000000 : ℝ)^8427 ≤ (6370423497333/50000000000000 : ℝ)^6379 := by
    have hnat : (2102134457 : ℕ)^8427*50000000000000^6379 ≤ 6370423497333^6379*10000000000^8427 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2102134457 10000000000 6370423497333 50000000000000 8427 6379 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8427/2048 : ℝ)) 8427 6379 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1322488999/2500000000 : ℝ), (1076915719/2000000000 : ℝ), (-2102134457/10000000000 : ℝ)] ![(1077966826029/2500000000000 : ℝ), (11035119985861/25000000000000 : ℝ), (6370423497333/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1322488999/2500000000 : ℝ)|^8427 ≤ (1077966826029/2500000000000 : ℝ)^6379
        have hw : |(1322488999/2500000000 : ℝ)|=(1322488999/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1076915719/2000000000 : ℝ)|^8427 ≤ (11035119985861/25000000000000 : ℝ)^6379
        have hw : |(1076915719/2000000000 : ℝ)|=(1076915719/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2102134457/10000000000 : ℝ)|^8427 ≤ (6370423497333/50000000000000 : ℝ)^6379
        have hw : |(-2102134457/10000000000 : ℝ)|=(2102134457/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1234_box_11 (p : ℝ) (hpa : (4213/1024 : ℝ) ≤ p) (hpb : p ≤ (8427/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (1120087509/2500000000 : ℝ)*x 0 + (1072385403/2500000000 : ℝ)*x 1 + (857908317/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1120087509/2500000000 : ℝ)^8427 ≤ (8655744906841/25000000000000 : ℝ)^6379 := by
    have hnat : (1120087509 : ℕ)^8427*25000000000000^6379 ≤ 8655744906841^6379*2500000000^8427 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1120087509 2500000000 8655744906841 25000000000000 8427 6379 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1072385403/2500000000 : ℝ)^8427 ≤ (52301616497/160000000000 : ℝ)^6379 := by
    have hnat : (1072385403 : ℕ)^8427*160000000000^6379 ≤ 52301616497^6379*2500000000^8427 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1072385403 2500000000 52301616497 160000000000 8427 6379 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (857908317/2000000000 : ℝ)^8427 ≤ (32688510038813/100000000000000 : ℝ)^6379 := by
    have hnat : (857908317 : ℕ)^8427*100000000000000^6379 ≤ 32688510038813^6379*2000000000^8427 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      857908317 2000000000 32688510038813 100000000000000 8427 6379 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8427/2048 : ℝ)) 8427 6379 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1120087509/2500000000 : ℝ), (1072385403/2500000000 : ℝ), (857908317/2000000000 : ℝ)] ![(8655744906841/25000000000000 : ℝ), (52301616497/160000000000 : ℝ), (32688510038813/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1120087509/2500000000 : ℝ)|^8427 ≤ (8655744906841/25000000000000 : ℝ)^6379
        have hw : |(1120087509/2500000000 : ℝ)|=(1120087509/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1072385403/2500000000 : ℝ)|^8427 ≤ (52301616497/160000000000 : ℝ)^6379
        have hw : |(1072385403/2500000000 : ℝ)|=(1072385403/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(857908317/2000000000 : ℝ)|^8427 ≤ (32688510038813/100000000000000 : ℝ)^6379
        have hw : |(857908317/2000000000 : ℝ)|=(857908317/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1234_box_12 (p : ℝ) (hpa : (4213/1024 : ℝ) ≤ p) (hpb : p ≤ (8427/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (-1026098659/5000000000 : ℝ)*x 0 + (2718505993/5000000000 : ℝ)*x 1 + (2637061529/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1026098659/5000000000 : ℝ)^8427 ≤ (771409002237/6250000000000 : ℝ)^6379 := by
    have hnat : (1026098659 : ℕ)^8427*6250000000000^6379 ≤ 771409002237^6379*5000000000^8427 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1026098659 5000000000 771409002237 6250000000000 8427 6379 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2718505993/5000000000 : ℝ)^8427 ≤ (1397162171709/3125000000000 : ℝ)^6379 := by
    have hnat : (2718505993 : ℕ)^8427*3125000000000^6379 ≤ 1397162171709^6379*5000000000^8427 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2718505993 5000000000 1397162171709 3125000000000 8427 6379 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2637061529/5000000000 : ℝ)^8427 ≤ (21474133227129/50000000000000 : ℝ)^6379 := by
    have hnat : (2637061529 : ℕ)^8427*50000000000000^6379 ≤ 21474133227129^6379*5000000000^8427 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2637061529 5000000000 21474133227129 50000000000000 8427 6379 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8427/2048 : ℝ)) 8427 6379 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1026098659/5000000000 : ℝ), (2718505993/5000000000 : ℝ), (2637061529/5000000000 : ℝ)] ![(771409002237/6250000000000 : ℝ), (1397162171709/3125000000000 : ℝ), (21474133227129/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1026098659/5000000000 : ℝ)|^8427 ≤ (771409002237/6250000000000 : ℝ)^6379
        have hw : |(-1026098659/5000000000 : ℝ)|=(1026098659/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2718505993/5000000000 : ℝ)|^8427 ≤ (1397162171709/3125000000000 : ℝ)^6379
        have hw : |(2718505993/5000000000 : ℝ)|=(2718505993/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2637061529/5000000000 : ℝ)|^8427 ≤ (21474133227129/50000000000000 : ℝ)^6379
        have hw : |(2637061529/5000000000 : ℝ)|=(2637061529/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1234_box_13 (p : ℝ) (hpa : (4213/1024 : ℝ) ≤ p) (hpb : p ≤ (8427/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (1073566829/2000000000 : ℝ)*x 0 + (-1072953289/5000000000 : ℝ)*x 1 + (2637061943/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1073566829/2000000000 : ℝ)^8427 ≤ (43959237626049/100000000000000 : ℝ)^6379 := by
    have hnat : (1073566829 : ℕ)^8427*100000000000000^6379 ≤ 43959237626049^6379*2000000000^8427 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1073566829 2000000000 43959237626049 100000000000000 8427 6379 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1072953289/5000000000 : ℝ)^8427 ≤ (6546243502811/50000000000000 : ℝ)^6379 := by
    have hnat : (1072953289 : ℕ)^8427*50000000000000^6379 ≤ 6546243502811^6379*5000000000^8427 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1072953289 5000000000 6546243502811 50000000000000 8427 6379 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2637061943/5000000000 : ℝ)^8427 ≤ (42948275361559/100000000000000 : ℝ)^6379 := by
    have hnat : (2637061943 : ℕ)^8427*100000000000000^6379 ≤ 42948275361559^6379*5000000000^8427 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2637061943 5000000000 42948275361559 100000000000000 8427 6379 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8427/2048 : ℝ)) 8427 6379 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1073566829/2000000000 : ℝ), (-1072953289/5000000000 : ℝ), (2637061943/5000000000 : ℝ)] ![(43959237626049/100000000000000 : ℝ), (6546243502811/50000000000000 : ℝ), (42948275361559/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1073566829/2000000000 : ℝ)|^8427 ≤ (43959237626049/100000000000000 : ℝ)^6379
        have hw : |(1073566829/2000000000 : ℝ)|=(1073566829/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1072953289/5000000000 : ℝ)|^8427 ≤ (6546243502811/50000000000000 : ℝ)^6379
        have hw : |(-1072953289/5000000000 : ℝ)|=(1072953289/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2637061943/5000000000 : ℝ)|^8427 ≤ (42948275361559/100000000000000 : ℝ)^6379
        have hw : |(2637061943/5000000000 : ℝ)|=(2637061943/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1234_box_14 (p : ℝ) (hpa : (4213/1024 : ℝ) ≤ p) (hpb : p ≤ (8427/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (1341958649/2500000000 : ℝ)*x 0 + (5274123391/10000000000 : ℝ)*x 1 + (-2145906633/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1341958649/2500000000 : ℝ)^8427 ≤ (21979621252621/50000000000000 : ℝ)^6379 := by
    have hnat : (1341958649 : ℕ)^8427*50000000000000^6379 ≤ 21979621252621^6379*2500000000^8427 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1341958649 2500000000 21979621252621 50000000000000 8427 6379 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5274123391/10000000000 : ℝ)^8427 ≤ (21474135018271/50000000000000 : ℝ)^6379 := by
    have hnat : (5274123391 : ℕ)^8427*50000000000000^6379 ≤ 21474135018271^6379*10000000000^8427 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5274123391 10000000000 21474135018271 50000000000000 8427 6379 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2145906633/10000000000 : ℝ)^8427 ≤ (13092487448919/100000000000000 : ℝ)^6379 := by
    have hnat : (2145906633 : ℕ)^8427*100000000000000^6379 ≤ 13092487448919^6379*10000000000^8427 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2145906633 10000000000 13092487448919 100000000000000 8427 6379 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8427/2048 : ℝ)) 8427 6379 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1341958649/2500000000 : ℝ), (5274123391/10000000000 : ℝ), (-2145906633/10000000000 : ℝ)] ![(21979621252621/50000000000000 : ℝ), (21474135018271/50000000000000 : ℝ), (13092487448919/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1341958649/2500000000 : ℝ)|^8427 ≤ (21979621252621/50000000000000 : ℝ)^6379
        have hw : |(1341958649/2500000000 : ℝ)|=(1341958649/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5274123391/10000000000 : ℝ)|^8427 ≤ (21474135018271/50000000000000 : ℝ)^6379
        have hw : |(5274123391/10000000000 : ℝ)|=(5274123391/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2145906633/10000000000 : ℝ)|^8427 ≤ (13092487448919/100000000000000 : ℝ)^6379
        have hw : |(-2145906633/10000000000 : ℝ)|=(2145906633/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1234_box_15 (p : ℝ) (hpa : (4213/1024 : ℝ) ≤ p) (hpb : p ≤ (8427/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (4226031913/10000000000 : ℝ)*x 0 + (4416698077/10000000000 : ℝ)*x 1 + (4416698661/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4226031913/10000000000 : ℝ)^8427 ≤ (32050676142443/100000000000000 : ℝ)^6379 := by
    have hnat : (4226031913 : ℕ)^8427*100000000000000^6379 ≤ 32050676142443^6379*10000000000^8427 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4226031913 10000000000 32050676142443 100000000000000 8427 6379 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4416698077/10000000000 : ℝ)^8427 ≤ (16987329476403/50000000000000 : ℝ)^6379 := by
    have hnat : (4416698077 : ℕ)^8427*50000000000000^6379 ≤ 16987329476403^6379*10000000000^8427 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4416698077 10000000000 16987329476403 50000000000000 8427 6379 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4416698661/10000000000 : ℝ)^8427 ≤ (6794932977479/20000000000000 : ℝ)^6379 := by
    have hnat : (4416698661 : ℕ)^8427*20000000000000^6379 ≤ 6794932977479^6379*10000000000^8427 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4416698661 10000000000 6794932977479 20000000000000 8427 6379 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8427/2048 : ℝ)) 8427 6379 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4226031913/10000000000 : ℝ), (4416698077/10000000000 : ℝ), (4416698661/10000000000 : ℝ)] ![(32050676142443/100000000000000 : ℝ), (16987329476403/50000000000000 : ℝ), (6794932977479/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4226031913/10000000000 : ℝ)|^8427 ≤ (32050676142443/100000000000000 : ℝ)^6379
        have hw : |(4226031913/10000000000 : ℝ)|=(4226031913/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4416698077/10000000000 : ℝ)|^8427 ≤ (16987329476403/50000000000000 : ℝ)^6379
        have hw : |(4416698077/10000000000 : ℝ)|=(4416698077/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4416698661/10000000000 : ℝ)|^8427 ≤ (6794932977479/20000000000000 : ℝ)^6379
        have hw : |(4416698661/10000000000 : ℝ)|=(4416698661/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1234_box (p A d : ℝ) (hA : A ≤ 3) (hpa : (4213/1024 : ℝ) ≤ p) (hpb : p ≤ (8427/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (151271873/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (141/1000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11469/100000 : ℝ)*pair X i i ≤ pair X i h) :
    -(12449/20000 : ℝ) ≤ X 0 0 ∧ X 0 0 ≤ -(59371/100000 : ℝ) ∧ (16017/20000 : ℝ) ≤ X 0 1 ∧ X 0 1 ≤ (2604/3125 : ℝ) := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (141/1000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (11469/100000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (141/1000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (11469/100000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (141/1000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (11469/100000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (141/1000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (11469/100000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (141/1000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (11469/100000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (141/1000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (11469/100000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hlower 2 1 (by decide)
  have fm0 := f.main 0
  simp only [pair0,pair1,pair2,Pi.add_apply] at fm0
  have fx01 := abs_le.mp (f.maximal 0 1)
  simp only [pair0,pair1,pair2,Pi.add_apply] at fx01
  have fx02 := abs_le.mp (f.maximal 0 2)
  simp only [pair0,pair1,pair2,Pi.add_apply] at fx02
  have fm1 := f.main 1
  simp only [pair0,pair1,pair2,Pi.add_apply] at fm1
  have fx10 := abs_le.mp (f.maximal 1 0)
  simp only [pair0,pair1,pair2,Pi.add_apply] at fx10
  have fx12 := abs_le.mp (f.maximal 1 2)
  simp only [pair0,pair1,pair2,Pi.add_apply] at fx12
  have fm2 := f.main 2
  simp only [pair0,pair1,pair2,Pi.add_apply] at fm2
  have fx20 := abs_le.mp (f.maximal 2 0)
  simp only [pair0,pair1,pair2,Pi.add_apply] at fx20
  have fx21 := abs_le.mp (f.maximal 2 1)
  simp only [pair0,pair1,pair2,Pi.add_apply] at fx21
  have base65 : ((1 : ℝ)*X 0 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 0).2]
  have base66 : ((-1 : ℝ)*X 0 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 0).1]
  have base67 : ((1 : ℝ)*X 0 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 1).2]
  have base68 : ((-1 : ℝ)*X 0 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 1).1]
  have base69 : ((1 : ℝ)*X 0 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 2).2]
  have base70 : ((-1 : ℝ)*X 0 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 2).1]
  have base71 : ((1 : ℝ)*X 1 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 0).2]
  have base72 : ((-1 : ℝ)*X 1 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 0).1]
  have base73 : ((1 : ℝ)*X 1 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 1).2]
  have base74 : ((-1 : ℝ)*X 1 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 1).1]
  have base75 : ((1 : ℝ)*X 1 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 2).2]
  have base76 : ((-1 : ℝ)*X 1 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 2).1]
  have base77 : ((1 : ℝ)*X 2 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 0).2]
  have base78 : ((-1 : ℝ)*X 2 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 0).1]
  have base79 : ((1 : ℝ)*X 2 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 1).2]
  have base80 : ((-1 : ℝ)*X 2 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 1).1]
  have base81 : ((1 : ℝ)*X 2 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 2).2]
  have base82 : ((-1 : ℝ)*X 2 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 2).1]
  have base83 : ((1 : ℝ)*N 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 0).2]
  have base84 : ((-1 : ℝ)*N 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 0).1]
  have base85 : ((1 : ℝ)*N 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 1).2]
  have base86 : ((-1 : ℝ)*N 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 1).1]
  have base87 : ((1 : ℝ)*N 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 2).2]
  have base88 : ((-1 : ℝ)*N 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 2).1]
  have base89 : ((1 : ℝ)*P 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 0).2]
  have base90 : ((-1 : ℝ)*P 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 0).1]
  have base91 : ((1 : ℝ)*P 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 1).2]
  have base92 : ((-1 : ℝ)*P 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 1).1]
  have base93 : ((1 : ℝ)*P 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 2).2]
  have base94 : ((-1 : ℝ)*P 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 2).1]
  have base95 : ((1 : ℝ)*T) ≤ (3 : ℝ) := by
    linarith only [bounds.2.2.2.2]
  have base96 : ((-1 : ℝ)*T) ≤ (3 : ℝ) := by
    linarith only [bounds.2.2.2.1]
  have hpowlo : (11469/100000 : ℝ) ^ (4213/1024 : ℝ) ≤ (13509698532624633/100000000000000000000 : ℝ) := by
    have hpowers : (11469/100000 : ℝ)^4213 ≤ (13509698532624633/100000000000000000000 : ℝ)^1024 := by
      have hnat : (11469 : ℕ)^4213*100000000000000000000^1024 ≤ 13509698532624633^1024*100000^4213 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        11469 100000 13509698532624633 100000000000000000000 4213 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (11469/100000 : ℝ)) (X := (13509698532624633/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 4213 1024 (by norm_num) hpowers
    exact h
  have hpowhi : (141/1000 : ℝ) ^ (4213/1024 : ℝ) ≤ (7899654478636113/25000000000000000000 : ℝ) := by
    have hpowers : (141/1000 : ℝ)^4213 ≤ (7899654478636113/25000000000000000000 : ℝ)^1024 := by
      have hnat : (141 : ℕ)^4213*25000000000000000000^1024 ≤ 7899654478636113^1024*1000^4213 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        141 1000 7899654478636113 25000000000000000000 4213 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (141/1000 : ℝ)) (X := (7899654478636113/25000000000000000000 : ℝ)) (by norm_num) (by norm_num) 4213 1024 (by norm_num) hpowers
    exact h
  have hcorner00 : (50013509698532624633/50000000000000000000 : ℝ) ≤ (2000131331752707/2000000000000000 : ℝ) ^ (4213/1024 : ℝ) := by
    have hpowers : (50013509698532624633/50000000000000000000 : ℝ)^1024 ≤ (2000131331752707/2000000000000000 : ℝ)^4213 := by
      have hnat : (50013509698532624633 : ℕ)^1024*2000000000000000^4213 ≤ 2000131331752707^4213*50000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50013509698532624633 50000000000000000000 2000131331752707 2000000000000000 1024 4213 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2000131331752707/2000000000000000 : ℝ)) (X := (50013509698532624633/50000000000000000000 : ℝ)) (by norm_num) 4213 1024 (by norm_num) hpowers
    exact h
  have hcorner10 : (20009021663289433817/20000000000000000000 : ℝ) ≤ (1000109620299823/1000000000000000 : ℝ) ^ (4213/1024 : ℝ) := by
    have hpowers : (20009021663289433817/20000000000000000000 : ℝ)^1024 ≤ (1000109620299823/1000000000000000 : ℝ)^4213 := by
      have hnat : (20009021663289433817 : ℕ)^1024*1000000000000000^4213 ≤ 1000109620299823^4213*20000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        20009021663289433817 20000000000000000000 1000109620299823 1000000000000000 1024 4213 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (1000109620299823/1000000000000000 : ℝ)) (X := (20009021663289433817/20000000000000000000 : ℝ)) (by norm_num) 4213 1024 (by norm_num) hpowers
    exact h
  have hcorner11 : (12507899654478636113/12500000000000000000 : ℝ) ≤ (400061429889317/400000000000000 : ℝ) ^ (4213/1024 : ℝ) := by
    have hpowers : (12507899654478636113/12500000000000000000 : ℝ)^1024 ≤ (400061429889317/400000000000000 : ℝ)^4213 := by
      have hnat : (12507899654478636113 : ℕ)^1024*400000000000000^4213 ≤ 400061429889317^4213*12500000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        12507899654478636113 12500000000000000000 400061429889317 400000000000000 1024 4213 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (400061429889317/400000000000000 : ℝ)) (X := (12507899654478636113/12500000000000000000 : ℝ)) (by norm_num) 4213 1024 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(13509698532624633/100000000000000000000 : ℝ) ≤ ((350688605380685689/350800000000000000 : ℝ)+2*(87908846939/52620000000000 : ℝ)*(11469/100000 : ℝ))^(4213/1024 : ℝ) := by
    rw [show (350688605380685689/350800000000000000 : ℝ)+2*(87908846939/52620000000000 : ℝ)*(11469/100000 : ℝ)=(2000131331752707/2000000000000000 : ℝ) by norm_num, show 1+2*(13509698532624633/100000000000000000000 : ℝ)=(50013509698532624633/50000000000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(7899654478636113/25000000000000000000 : ℝ)+(13509698532624633/100000000000000000000 : ℝ) ≤ ((350688605380685689/350800000000000000 : ℝ)+(87908846939/52620000000000 : ℝ)*((141/1000 : ℝ)+(11469/100000 : ℝ)))^(4213/1024 : ℝ) := by
    rw [show (350688605380685689/350800000000000000 : ℝ)+(87908846939/52620000000000 : ℝ)*((141/1000 : ℝ)+(11469/100000 : ℝ))=(1000109620299823/1000000000000000 : ℝ) by norm_num, show 1+(7899654478636113/25000000000000000000 : ℝ)+(13509698532624633/100000000000000000000 : ℝ)=(20009021663289433817/20000000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(7899654478636113/25000000000000000000 : ℝ) ≤ ((350688605380685689/350800000000000000 : ℝ)+2*(87908846939/52620000000000 : ℝ)*(141/1000 : ℝ))^(4213/1024 : ℝ) := by
    rw [show (350688605380685689/350800000000000000 : ℝ)+2*(87908846939/52620000000000 : ℝ)*(141/1000 : ℝ)=(400061429889317/400000000000000 : ℝ) by norm_num, show 1+2*(7899654478636113/25000000000000000000 : ℝ)=(12507899654478636113/12500000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (350688605380685689/350800000000000000 : ℝ)*(X 1 0+X 2 0)+(87908846939/52620000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4213/1024 : ℝ)) (lo := (11469/100000 : ℝ)) (hi := (141/1000 : ℝ)) (c := (350688605380685689/350800000000000000 : ℝ)) (alpha := (87908846939/52620000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (350688605380685689/350800000000000000 : ℝ)*(X 0 1+X 2 1)+(87908846939/52620000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4213/1024 : ℝ)) (lo := (11469/100000 : ℝ)) (hi := (141/1000 : ℝ)) (c := (350688605380685689/350800000000000000 : ℝ)) (alpha := (87908846939/52620000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (350688605380685689/350800000000000000 : ℝ)*(X 0 2+X 1 2)+(87908846939/52620000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4213/1024 : ℝ)) (lo := (11469/100000 : ℝ)) (hi := (141/1000 : ℝ)) (c := (350688605380685689/350800000000000000 : ℝ)) (alpha := (87908846939/52620000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-1999704883/10000000000 : ℝ)*X 0 0+(5374964963/10000000000 : ℝ)*X 0 1+(5374964797/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1234_box_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((5296736443/10000000000 : ℝ)*X 1 0+(-1053005653/5000000000 : ℝ)*X 1 1+(2687482639/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1234_box_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((165523051/312500000 : ℝ)*X 2 0+(1343741217/2500000000 : ℝ)*X 2 1+(-105300513/500000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1234_box_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((4458485313/10000000000 : ℝ)*X 0 0+(4300614513/10000000000 : ℝ)*X 0 1+(4300614501/10000000000 : ℝ)*X 0 2+(4458485313/10000000000 : ℝ)*X 1 0+(4300614513/10000000000 : ℝ)*X 1 1+(4300614501/10000000000 : ℝ)*X 1 2+(4458485313/10000000000 : ℝ)*X 2 0+(4300614513/10000000000 : ℝ)*X 2 1+(4300614501/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1234_box_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-562246303/2500000000 : ℝ)*X 0 0+(1320550167/2500000000 : ℝ)*X 0 1+(52822007/100000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1234_box_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((2681070571/5000000000 : ℝ)*X 1 0+(-2142763363/10000000000 : ℝ)*X 1 1+(5282200651/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1234_box_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((5362141109/10000000000 : ℝ)*X 2 0+(5282200663/10000000000 : ℝ)*X 2 1+(-2142763391/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1234_box_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((848972701/2000000000 : ℝ)*X 0 0+(4407405303/10000000000 : ℝ)*X 0 1+(881481043/2000000000 : ℝ)*X 0 2+(848972701/2000000000 : ℝ)*X 1 0+(4407405303/10000000000 : ℝ)*X 1 1+(881481043/2000000000 : ℝ)*X 1 2+(848972701/2000000000 : ℝ)*X 2 0+(4407405303/10000000000 : ℝ)*X 2 1+(881481043/2000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1234_box_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp8 : ((-2196757051/10000000000 : ℝ)*X 0 0+(521894023/1000000000 : ℝ)*X 0 1+(1346144649/2500000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1234_box_8 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp9 : ((1322488997/2500000000 : ℝ)*X 1 0+(-52553361/250000000 : ℝ)*X 1 1+(673072327/1250000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1234_box_9 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp10 : ((1322488999/2500000000 : ℝ)*X 2 0+(1076915719/2000000000 : ℝ)*X 2 1+(-2102134457/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1234_box_10 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp11 : ((1120087509/2500000000 : ℝ)*X 0 0+(1072385403/2500000000 : ℝ)*X 0 1+(857908317/2000000000 : ℝ)*X 0 2+(1120087509/2500000000 : ℝ)*X 1 0+(1072385403/2500000000 : ℝ)*X 1 1+(857908317/2000000000 : ℝ)*X 1 2+(1120087509/2500000000 : ℝ)*X 2 0+(1072385403/2500000000 : ℝ)*X 2 1+(857908317/2000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1234_box_11 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp12 : ((-1026098659/5000000000 : ℝ)*X 0 0+(2718505993/5000000000 : ℝ)*X 0 1+(2637061529/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1234_box_12 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp13 : ((1073566829/2000000000 : ℝ)*X 1 0+(-1072953289/5000000000 : ℝ)*X 1 1+(2637061943/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1234_box_13 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp14 : ((1341958649/2500000000 : ℝ)*X 2 0+(5274123391/10000000000 : ℝ)*X 2 1+(-2145906633/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1234_box_14 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp15 : ((4226031913/10000000000 : ℝ)*X 0 0+(4416698077/10000000000 : ℝ)*X 0 1+(4416698661/10000000000 : ℝ)*X 0 2+(4226031913/10000000000 : ℝ)*X 1 0+(4416698077/10000000000 : ℝ)*X 1 1+(4416698661/10000000000 : ℝ)*X 1 2+(4226031913/10000000000 : ℝ)*X 2 0+(4416698077/10000000000 : ℝ)*X 2 1+(4416698661/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1234_box_15 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  refine ⟨?_,?_,?_,?_⟩
  ·
    have hcertificate_margin : (-12449/20000 : ℝ) ≤ (-5458685655605060244057005419417/8770000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (32754637/100000000000000 : ℝ)*(lower0) + (56021599/100000000000000 : ℝ)*(lower2) + (77934981/100000000000000 : ℝ)*(lower4) + (795129/25000000000000 : ℝ)*(lower5) + (39963804767659/1000000000000 : ℝ)*(major0) + (39963804767659/1000000000000 : ℝ)*(major1) + (1998190238382951/50000000000000 : ℝ)*(major2) + (1418704167/50000000000000 : ℝ)*(sp1) + (3477628961/100000000000000 : ℝ)*(sp2) + (2685827774383997/50000000000000 : ℝ)*(sp4) + (268582635567983/5000000000000 : ℝ)*(sp5) + (5371652071139033/100000000000000 : ℝ)*(sp6) + (1320922960860159/50000000000000 : ℝ)*(sp7) + (1763250043/25000000000000 : ℝ)*(sp15) + (264185297472049/10000000000000 : ℝ)*(f.failure) + (2685827774383997/50000000000000 : ℝ)*(f.sum) + (12248621853599/2631000000000000000000000000 : ℝ)*base66 + (2586855715374749/350800000000000000000000000000 : ℝ)*base68 + (293019049024424717/52620000000000000000000000000000 : ℝ)*base69 + (3143152853249149/350800000000000000000000000000 : ℝ)*base72 + (5945493582281/526200000000000000000000000 : ℝ)*base73 + (89875870778984717/52620000000000000000000000000000 : ℝ)*base75 + (8570840107513847/1052400000000000000000000000000 : ℝ)*base78 + (5804906694133847/1052400000000000000000000000000 : ℝ)*base80 + (3050069963569/2631000000000000000000000000 : ℝ)*base82 + (17377777/1000000000000000000000 : ℝ)*base89 + (17377777/1000000000000000000000 : ℝ)*base91 + (2622223/1000000000000000000000 : ℝ)*base94 + hcertificate_margin
  ·
    have hcertificate_margin : (59371/100000 : ℝ) ≤ (2603519355229378324016466854279/4385000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (88601817/100000000000000 : ℝ)*(upper0) + (1067163/312500000000 : ℝ)*(lower1) + (880771311/100000000000000 : ℝ)*(upper4) + (4062059981975417/100000000000000 : ℝ)*(major0) + (4062059981975417/100000000000000 : ℝ)*(major1) + (2031029990987709/50000000000000 : ℝ)*(major2) + (541904457773389/10000000000000 : ℝ)*(sp0) + (1083792098060479/20000000000000 : ℝ)*(sp1) + (270951581343479/5000000000000 : ℝ)*(sp2) + (671308813282811/25000000000000 : ℝ)*(sp3) + (3259235039/12500000000000 : ℝ)*(sp6) + (35908927691/100000000000000 : ℝ)*(sp7) + (6561508001/50000000000000 : ℝ)*(sp8) + (97210447497/100000000000000 : ℝ)*(sp9) + (335658895257367/12500000000000 : ℝ)*(f.failure) + (1354764425187473/25000000000000 : ℝ)*(f.sum) + (3797070145189/1052400000000000000000000000 : ℝ)*base66 + (223317787527387313/35080000000000000000000000000000 : ℝ)*base67 + (1063975368521999503/52620000000000000000000000000000 : ℝ)*base69 + (106700176310547313/35080000000000000000000000000000 : ℝ)*base71 + (419377360477/42096000000000000000000000 : ℝ)*base74 + (808052660749199503/52620000000000000000000000000000 : ℝ)*base75 + (1132738140546581939/105240000000000000000000000000000 : ℝ)*base77 + (2995293030829541939/105240000000000000000000000000000 : ℝ)*base79 + (3677398413709/657750000000000000000000000 : ℝ)*base81 + (10638391/1250000000000000000000 : ℝ)*base89 + (10638391/1250000000000000000000 : ℝ)*base91 + (1861609/1250000000000000000000 : ℝ)*base94 + (1/100000000000000 : ℝ)*base96 + hcertificate_margin
  ·
    have hcertificate_margin : (16017/20000 : ℝ) ≤ (3511840877942054447107320592747/4385000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (8104843/100000000000000 : ℝ)*(upper0) + (2640597/25000000000000 : ℝ)*(upper1) + (7014997/100000000000000 : ℝ)*(upper2) + (12261749/100000000000000 : ℝ)*(upper3) + (2750417/50000000000000 : ℝ)*(upper4) + (1132229709869041/25000000000000 : ℝ)*(major0) + (1132229709869041/25000000000000 : ℝ)*(major1) + (1132229709869041/25000000000000 : ℝ)*(major2) + (10792440717/100000000000000 : ℝ)*(sp1) + (717972483/50000000000000 : ℝ)*(sp2) + (6037248271294851/100000000000000 : ℝ)*(sp8) + (3018618739427067/50000000000000 : ℝ)*(sp9) + (1207449367069977/20000000000000 : ℝ)*(sp10) + (74847338597377/2500000000000 : ℝ)*(sp11) + (74847338597377/2500000000000 : ℝ)*(f.failure) + (6037248271294851/100000000000000 : ℝ)*(f.sum) + (97602527483747/2631000000000000000000000000 : ℝ)*base65 + (21557619634642747/26310000000000000000000000000000 : ℝ)*base67 + (85226417076217253/26310000000000000000000000000000 : ℝ)*base70 + (65086530589387253/26310000000000000000000000000000 : ℝ)*base72 + (4543148565829/1315500000000000000000000000 : ℝ)*base73 + (573354619160842747/26310000000000000000000000000000 : ℝ)*base75 + (423534416517577253/26310000000000000000000000000000 : ℝ)*base78 + (48490396226587253/26310000000000000000000000000000 : ℝ)*base80 + (8116732595951/2631000000000000000000000000 : ℝ)*base81 + (1677121/250000000000000000000 : ℝ)*base89 + (1677121/250000000000000000000 : ℝ)*base91 + (1677121/250000000000000000000 : ℝ)*base93 + hcertificate_margin
  ·
    have hcertificate_margin : (-2604/3125 : ℝ) ≤ (-7307678080587603108997777717643/8770000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (460913151/100000000000000 : ℝ)*(lower0) + (694338623/100000000000000 : ℝ)*(lower1) + (4482067/4000000000000 : ℝ)*(lower2) + (4564379386641247/100000000000000 : ℝ)*(major0) + (4564379386641247/100000000000000 : ℝ)*(major1) + (142636855832539/3125000000000 : ℝ)*(major2) + (18100515039/50000000000000 : ℝ)*(sp0) + (682291036177/100000000000000 : ℝ)*(sp5) + (971732589763/100000000000000 : ℝ)*(sp6) + (2437629797/10000000000000 : ℝ)*(sp7) + (6139162715769589/100000000000000 : ℝ)*(sp12) + (613851662576349/10000000000000 : ℝ)*(sp13) + (383639199013119/6250000000000 : ℝ)*(sp14) + (1508655383727133/50000000000000 : ℝ)*(sp15) + (1508667571876117/50000000000000 : ℝ)*(f.failure) + (6139198916799667/100000000000000 : ℝ)*(f.sum) + (13384215790193/1754000000000000000000000000 : ℝ)*base66 + (2670630157714917451/105240000000000000000000000000000 : ℝ)*base68 + (9865950048096881/1644375000000000000000000000000 : ℝ)*base70 + (820921775946597451/105240000000000000000000000000000 : ℝ)*base72 + (90881230044499/1754000000000000000000000000 : ℝ)*base74 + (10903228745488753/822187500000000000000000000000 : ℝ)*base76 + (1876494985404457451/105240000000000000000000000000000 : ℝ)*base78 + (8460527975830297451/105240000000000000000000000000000 : ℝ)*base80 + (677521535113/164437500000000000000000000 : ℝ)*base82 + (7442859/5000000000000000000000 : ℝ)*base90 + (7442859/5000000000000000000000 : ℝ)*base92 + (57442859/5000000000000000000000 : ℝ)*base94 + (1/50000000000000 : ℝ)*base95 + hcertificate_margin
theorem rectangle_w1234_box (p A d : ℝ) (hA : A ≤ 3) (hpa : (4213/1024 : ℝ) ≤ p) (hpb : p ≤ (8427/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (151271873/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (141/1000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11469/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(12449/20000 : ℝ) ≤ X j i ∧ X j i ≤ -(59371/100000 : ℝ) else (16017/20000 : ℝ) ≤ X j i ∧ X j i ≤ (2604/3125 : ℝ) := by
  exact frame_box_of_interval_base (base_rectangle_w1234_box p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
theorem rectangle_block_w1234_b3 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4213/1024 : ℝ) ≤ p) (hpb : p ≤ (8427/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (151271873/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (141/1000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11469/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(12449/20000 : ℝ) ≤ X j i ∧ X j i ≤ -(59371/100000 : ℝ) else (16017/20000 : ℝ) ≤ X j i ∧ X j i ≤ (2604/3125 : ℝ) := by
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have h0 := rectangle_w1234_box p A d hA hpa hpb X hX hsign hratio hlower
  exact h0
end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem solution (p A d : ℝ) (hA : A ≤ 3) (hpa : (4213/1024 : ℝ) ≤ p) (hpb : p ≤ (8427/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (151271873/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (141/1000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11469/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(12449/20000 : ℝ) ≤ X j i ∧ X j i ≤ -(59371/100000 : ℝ) else (16017/20000 : ℝ) ≤ X j i ∧ X j i ≤ (2604/3125 : ℝ) := by
  exact HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1234_b3 p A d hA hpa hpb X hX hsign hratio hlower

#print axioms solution
