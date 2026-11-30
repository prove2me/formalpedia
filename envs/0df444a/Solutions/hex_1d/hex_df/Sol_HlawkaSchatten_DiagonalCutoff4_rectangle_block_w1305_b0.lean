-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1305_b0
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T20:37:26.191375+00:00
-- url     : https://prove2.me/submissions/dd3ab88c-933f-41ce-b394-7a44566ce799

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
theorem support_rectangle_w1305_s0_0 (p : ℝ) (hpa : (533/128 : ℝ) ≤ p) (hpb : p ≤ (4265/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-366244633/2000000000 : ℝ)*x 0 + (300652543/500000000 : ℝ)*x 1 + (2401002431/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (366244633/2000000000 : ℝ)^4265 ≤ (5355166854671/50000000000000 : ℝ)^3241 := by
    have hnat : (366244633 : ℕ)^4265*50000000000000^3241 ≤ 5355166854671^3241*2000000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      366244633 2000000000 5355166854671 50000000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (300652543/500000000 : ℝ)^4265 ≤ (51203481522507/100000000000000 : ℝ)^3241 := by
    have hnat : (300652543 : ℕ)^4265*100000000000000^3241 ≤ 51203481522507^3241*500000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      300652543 500000000 51203481522507 100000000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2401002431/5000000000 : ℝ)^4265 ≤ (9521546187671/25000000000000 : ℝ)^3241 := by
    have hnat : (2401002431 : ℕ)^4265*25000000000000^3241 ≤ 9521546187671^3241*5000000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2401002431 5000000000 9521546187671 25000000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4265/1024 : ℝ)) 4265 3241 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-366244633/2000000000 : ℝ), (300652543/500000000 : ℝ), (2401002431/5000000000 : ℝ)] ![(5355166854671/50000000000000 : ℝ), (51203481522507/100000000000000 : ℝ), (9521546187671/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-366244633/2000000000 : ℝ)|^4265 ≤ (5355166854671/50000000000000 : ℝ)^3241
        have hw : |(-366244633/2000000000 : ℝ)|=(366244633/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(300652543/500000000 : ℝ)|^4265 ≤ (51203481522507/100000000000000 : ℝ)^3241
        have hw : |(300652543/500000000 : ℝ)|=(300652543/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2401002431/5000000000 : ℝ)|^4265 ≤ (9521546187671/25000000000000 : ℝ)^3241
        have hw : |(2401002431/5000000000 : ℝ)|=(2401002431/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1305_s0_1 (p : ℝ) (hpa : (533/128 : ℝ) ≤ p) (hpb : p ≤ (4265/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (688244977/1250000000 : ℝ)*x 0 + (-315181163/1250000000 : ℝ)*x 1 + (2401002423/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (688244977/1250000000 : ℝ)^4265 ≤ (45598310531819/100000000000000 : ℝ)^3241 := by
    have hnat : (688244977 : ℕ)^4265*100000000000000^3241 ≤ 45598310531819^3241*1250000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      688244977 1250000000 45598310531819 100000000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (315181163/1250000000 : ℝ)^4265 ≤ (16315504873311/100000000000000 : ℝ)^3241 := by
    have hnat : (315181163 : ℕ)^4265*100000000000000^3241 ≤ 16315504873311^3241*1250000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      315181163 1250000000 16315504873311 100000000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2401002423/5000000000 : ℝ)^4265 ≤ (4760773072961/12500000000000 : ℝ)^3241 := by
    have hnat : (2401002423 : ℕ)^4265*12500000000000^3241 ≤ 4760773072961^3241*5000000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2401002423 5000000000 4760773072961 12500000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4265/1024 : ℝ)) 4265 3241 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(688244977/1250000000 : ℝ), (-315181163/1250000000 : ℝ), (2401002423/5000000000 : ℝ)] ![(45598310531819/100000000000000 : ℝ), (16315504873311/100000000000000 : ℝ), (4760773072961/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(688244977/1250000000 : ℝ)|^4265 ≤ (45598310531819/100000000000000 : ℝ)^3241
        have hw : |(688244977/1250000000 : ℝ)|=(688244977/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-315181163/1250000000 : ℝ)|^4265 ≤ (16315504873311/100000000000000 : ℝ)^3241
        have hw : |(-315181163/1250000000 : ℝ)|=(315181163/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2401002423/5000000000 : ℝ)|^4265 ≤ (4760773072961/12500000000000 : ℝ)^3241
        have hw : |(2401002423/5000000000 : ℝ)|=(2401002423/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1305_s0_2 (p : ℝ) (hpa : (533/128 : ℝ) ≤ p) (hpb : p ≤ (4265/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (2752979869/5000000000 : ℝ)*x 0 + (4802004937/10000000000 : ℝ)*x 1 + (-2521449293/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2752979869/5000000000 : ℝ)^4265 ≤ (22799154840879/50000000000000 : ℝ)^3241 := by
    have hnat : (2752979869 : ℕ)^4265*50000000000000^3241 ≤ 22799154840879^3241*5000000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2752979869 5000000000 22799154840879 50000000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4802004937/10000000000 : ℝ)^4265 ≤ (1523447421339/4000000000000 : ℝ)^3241 := by
    have hnat : (4802004937 : ℕ)^4265*4000000000000^3241 ≤ 1523447421339^3241*10000000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4802004937 10000000000 1523447421339 4000000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2521449293/10000000000 : ℝ)^4265 ≤ (4078876194911/25000000000000 : ℝ)^3241 := by
    have hnat : (2521449293 : ℕ)^4265*25000000000000^3241 ≤ 4078876194911^3241*10000000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2521449293 10000000000 4078876194911 25000000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4265/1024 : ℝ)) 4265 3241 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2752979869/5000000000 : ℝ), (4802004937/10000000000 : ℝ), (-2521449293/10000000000 : ℝ)] ![(22799154840879/50000000000000 : ℝ), (1523447421339/4000000000000 : ℝ), (4078876194911/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2752979869/5000000000 : ℝ)|^4265 ≤ (22799154840879/50000000000000 : ℝ)^3241
        have hw : |(2752979869/5000000000 : ℝ)|=(2752979869/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4802004937/10000000000 : ℝ)|^4265 ≤ (1523447421339/4000000000000 : ℝ)^3241
        have hw : |(4802004937/10000000000 : ℝ)|=(4802004937/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2521449293/10000000000 : ℝ)|^4265 ≤ (4078876194911/25000000000000 : ℝ)^3241
        have hw : |(-2521449293/10000000000 : ℝ)|=(2521449293/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1305_s0_3 (p : ℝ) (hpa : (533/128 : ℝ) ≤ p) (hpb : p ≤ (4265/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (167373597/400000000 : ℝ)*x 0 + (621722433/2000000000 : ℝ)*x 1 + (5609967959/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (167373597/400000000 : ℝ)^4265 ≤ (31774541274271/100000000000000 : ℝ)^3241 := by
    have hnat : (167373597 : ℕ)^4265*100000000000000^3241 ≤ 31774541274271^3241*400000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      167373597 400000000 31774541274271 100000000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (621722433/2000000000 : ℝ)^4265 ≤ (21490276040071/100000000000000 : ℝ)^3241 := by
    have hnat : (621722433 : ℕ)^4265*100000000000000^3241 ≤ 21490276040071^3241*2000000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      621722433 2000000000 21490276040071 100000000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5609967959/10000000000 : ℝ)^4265 ≤ (23367591334823/50000000000000 : ℝ)^3241 := by
    have hnat : (5609967959 : ℕ)^4265*50000000000000^3241 ≤ 23367591334823^3241*10000000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5609967959 10000000000 23367591334823 50000000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4265/1024 : ℝ)) 4265 3241 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(167373597/400000000 : ℝ), (621722433/2000000000 : ℝ), (5609967959/10000000000 : ℝ)] ![(31774541274271/100000000000000 : ℝ), (21490276040071/100000000000000 : ℝ), (23367591334823/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(167373597/400000000 : ℝ)|^4265 ≤ (31774541274271/100000000000000 : ℝ)^3241
        have hw : |(167373597/400000000 : ℝ)|=(167373597/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(621722433/2000000000 : ℝ)|^4265 ≤ (21490276040071/100000000000000 : ℝ)^3241
        have hw : |(621722433/2000000000 : ℝ)|=(621722433/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5609967959/10000000000 : ℝ)|^4265 ≤ (23367591334823/50000000000000 : ℝ)^3241
        have hw : |(5609967959/10000000000 : ℝ)|=(5609967959/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1305_s0_4 (p : ℝ) (hpa : (533/128 : ℝ) ≤ p) (hpb : p ≤ (4265/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-1835877177/10000000000 : ℝ)*x 0 + (193329521/400000000 : ℝ)*x 1 + (5980704799/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1835877177/10000000000 : ℝ)^4265 ≤ (5373084191853/50000000000000 : ℝ)^3241 := by
    have hnat : (1835877177 : ℕ)^4265*50000000000000^3241 ≤ 5373084191853^3241*10000000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1835877177 10000000000 5373084191853 50000000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (193329521/400000000 : ℝ)^4265 ≤ (4801563329197/12500000000000 : ℝ)^3241 := by
    have hnat : (193329521 : ℕ)^4265*12500000000000^3241 ≤ 4801563329197^3241*400000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      193329521 400000000 4801563329197 12500000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5980704799/10000000000 : ℝ)^4265 ≤ (1016826499443/2000000000000 : ℝ)^3241 := by
    have hnat : (5980704799 : ℕ)^4265*2000000000000^3241 ≤ 1016826499443^3241*10000000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5980704799 10000000000 1016826499443 2000000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4265/1024 : ℝ)) 4265 3241 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1835877177/10000000000 : ℝ), (193329521/400000000 : ℝ), (5980704799/10000000000 : ℝ)] ![(5373084191853/50000000000000 : ℝ), (4801563329197/12500000000000 : ℝ), (1016826499443/2000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1835877177/10000000000 : ℝ)|^4265 ≤ (5373084191853/50000000000000 : ℝ)^3241
        have hw : |(-1835877177/10000000000 : ℝ)|=(1835877177/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(193329521/400000000 : ℝ)|^4265 ≤ (4801563329197/12500000000000 : ℝ)^3241
        have hw : |(193329521/400000000 : ℝ)|=(193329521/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5980704799/10000000000 : ℝ)|^4265 ≤ (1016826499443/2000000000000 : ℝ)^3241
        have hw : |(5980704799/10000000000 : ℝ)|=(5980704799/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1305_s0_5 (p : ℝ) (hpa : (533/128 : ℝ) ≤ p) (hpb : p ≤ (4265/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (1294041243/2500000000 : ℝ)*x 0 + (-41960923/312500000 : ℝ)*x 1 + (5980704829/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1294041243/2500000000 : ℝ)^4265 ≤ (328426708761/781250000000 : ℝ)^3241 := by
    have hnat : (1294041243 : ℕ)^4265*781250000000^3241 ≤ 328426708761^3241*2500000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1294041243 2500000000 328426708761 781250000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (41960923/312500000 : ℝ)^4265 ≤ (7120055958827/100000000000000 : ℝ)^3241 := by
    have hnat : (41960923 : ℕ)^4265*100000000000000^3241 ≤ 7120055958827^3241*312500000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      41960923 312500000 7120055958827 100000000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5980704829/10000000000 : ℝ)^4265 ≤ (6355165663469/12500000000000 : ℝ)^3241 := by
    have hnat : (5980704829 : ℕ)^4265*12500000000000^3241 ≤ 6355165663469^3241*10000000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5980704829 10000000000 6355165663469 12500000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4265/1024 : ℝ)) 4265 3241 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1294041243/2500000000 : ℝ), (-41960923/312500000 : ℝ), (5980704829/10000000000 : ℝ)] ![(328426708761/781250000000 : ℝ), (7120055958827/100000000000000 : ℝ), (6355165663469/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1294041243/2500000000 : ℝ)|^4265 ≤ (328426708761/781250000000 : ℝ)^3241
        have hw : |(1294041243/2500000000 : ℝ)|=(1294041243/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-41960923/312500000 : ℝ)|^4265 ≤ (7120055958827/100000000000000 : ℝ)^3241
        have hw : |(-41960923/312500000 : ℝ)|=(41960923/312500000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5980704829/10000000000 : ℝ)|^4265 ≤ (6355165663469/12500000000000 : ℝ)^3241
        have hw : |(5980704829/10000000000 : ℝ)|=(5980704829/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1305_s0_6 (p : ℝ) (hpa : (533/128 : ℝ) ≤ p) (hpb : p ≤ (4265/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (207046601/400000000 : ℝ)*x 0 + (5980704769/10000000000 : ℝ)*x 1 + (-1342749549/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (207046601/400000000 : ℝ)^4265 ≤ (42038619287851/100000000000000 : ℝ)^3241 := by
    have hnat : (207046601 : ℕ)^4265*100000000000000^3241 ≤ 42038619287851^3241*400000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      207046601 400000000 42038619287851 100000000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5980704769/10000000000 : ℝ)^4265 ≤ (50841324636547/100000000000000 : ℝ)^3241 := by
    have hnat : (5980704769 : ℕ)^4265*100000000000000^3241 ≤ 50841324636547^3241*10000000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5980704769 10000000000 50841324636547 100000000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1342749549/10000000000 : ℝ)^4265 ≤ (7120056049541/100000000000000 : ℝ)^3241 := by
    have hnat : (1342749549 : ℕ)^4265*100000000000000^3241 ≤ 7120056049541^3241*10000000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1342749549 10000000000 7120056049541 100000000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4265/1024 : ℝ)) 4265 3241 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(207046601/400000000 : ℝ), (5980704769/10000000000 : ℝ), (-1342749549/10000000000 : ℝ)] ![(42038619287851/100000000000000 : ℝ), (50841324636547/100000000000000 : ℝ), (7120056049541/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(207046601/400000000 : ℝ)|^4265 ≤ (42038619287851/100000000000000 : ℝ)^3241
        have hw : |(207046601/400000000 : ℝ)|=(207046601/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5980704769/10000000000 : ℝ)|^4265 ≤ (50841324636547/100000000000000 : ℝ)^3241
        have hw : |(5980704769/10000000000 : ℝ)|=(5980704769/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1342749549/10000000000 : ℝ)|^4265 ≤ (7120056049541/100000000000000 : ℝ)^3241
        have hw : |(-1342749549/10000000000 : ℝ)|=(1342749549/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1305_s0_7 (p : ℝ) (hpa : (533/128 : ℝ) ≤ p) (hpb : p ≤ (4265/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (2096976121/5000000000 : ℝ)*x 0 + (1109091509/2000000000 : ℝ)*x 1 + (3175421269/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2096976121/5000000000 : ℝ)^4265 ≤ (31870631213043/100000000000000 : ℝ)^3241 := by
    have hnat : (2096976121 : ℕ)^4265*100000000000000^3241 ≤ 31870631213043^3241*5000000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2096976121 5000000000 31870631213043 100000000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1109091509/2000000000 : ℝ)^4265 ≤ (46029252641379/100000000000000 : ℝ)^3241 := by
    have hnat : (1109091509 : ℕ)^4265*100000000000000^3241 ≤ 46029252641379^3241*2000000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1109091509 2000000000 46029252641379 100000000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3175421269/10000000000 : ℝ)^4265 ≤ (690628628931/3125000000000 : ℝ)^3241 := by
    have hnat : (3175421269 : ℕ)^4265*3125000000000^3241 ≤ 690628628931^3241*10000000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3175421269 10000000000 690628628931 3125000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4265/1024 : ℝ)) 4265 3241 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2096976121/5000000000 : ℝ), (1109091509/2000000000 : ℝ), (3175421269/10000000000 : ℝ)] ![(31870631213043/100000000000000 : ℝ), (46029252641379/100000000000000 : ℝ), (690628628931/3125000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2096976121/5000000000 : ℝ)|^4265 ≤ (31870631213043/100000000000000 : ℝ)^3241
        have hw : |(2096976121/5000000000 : ℝ)|=(2096976121/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1109091509/2000000000 : ℝ)|^4265 ≤ (46029252641379/100000000000000 : ℝ)^3241
        have hw : |(1109091509/2000000000 : ℝ)|=(1109091509/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(3175421269/10000000000 : ℝ)|^4265 ≤ (690628628931/3125000000000 : ℝ)^3241
        have hw : |(3175421269/10000000000 : ℝ)|=(3175421269/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1305_s0 (p A d : ℝ) (hA : A ≤ 3) (hpa : (533/128 : ℝ) ≤ p) (hpb : p ≤ (4265/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (153272553/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2/5 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (0 : ℝ)*pair X i i ≤ pair X i h) :
    (1133/100000 : ℝ)*pair X 0 0 ≤ pair X 0 1 ∧ pair X 0 1 ≤ (1357/5000 : ℝ)*pair X 0 0 := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (2/5 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (0 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (2/5 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (0 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (2/5 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (0 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (2/5 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (0 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (2/5 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (0 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (2/5 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (0 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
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
  have base1 : ((1 : ℝ)*N 0+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 0]
  have base19 : ((1 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    linarith only [(f.coord 1 2).2]
  have base23 : ((1 : ℝ)*X 2 1+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    linarith only [(f.coord 2 1).2]
  have base32 : ((1 : ℝ)*X 0 1+(1 : ℝ)*X 1 1+(1 : ℝ)*X 2 1+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    linarith only [(f.column 1).2]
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
  have hpowlo : (0 : ℝ) ^ (533/128 : ℝ) ≤ (0 : ℝ) := by
    have hpowers : (0 : ℝ)^533 ≤ (0 : ℝ)^128 := by
      have hnat : (0 : ℕ)^533*1^128 ≤ 0^128*1^533 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        0 1 0 1 533 128 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (0 : ℝ)) (X := (0 : ℝ)) (by norm_num) (by norm_num) 533 128 (by norm_num) hpowers
    exact h
  have hpowhi : (2/5 : ℝ) ^ (533/128 : ℝ) ≤ (2202687730302187681/100000000000000000000 : ℝ) := by
    have hpowers : (2/5 : ℝ)^533 ≤ (2202687730302187681/100000000000000000000 : ℝ)^128 := by
      have hnat : (2 : ℕ)^533*100000000000000000000^128 ≤ 2202687730302187681^128*5^533 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2 5 2202687730302187681 100000000000000000000 533 128 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (2/5 : ℝ)) (X := (2202687730302187681/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 533 128 (by norm_num) hpowers
    exact h
  have hcorner00 : (1 : ℝ) ≤ (1 : ℝ) ^ (533/128 : ℝ) := by
    have hpowers : (1 : ℝ)^128 ≤ (1 : ℝ)^533 := by
      have hnat : (1 : ℕ)^128*1^533 ≤ 1^533*1^128 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1 1 1 1 128 533 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (1 : ℝ)) (X := (1 : ℝ)) (by norm_num) 533 128 (by norm_num) hpowers
    exact h
  have hcorner10 : (102202687730302187681/100000000000000000000 : ℝ) ≤ (502623026224229/500000000000000 : ℝ) ^ (533/128 : ℝ) := by
    have hpowers : (102202687730302187681/100000000000000000000 : ℝ)^128 ≤ (502623026224229/500000000000000 : ℝ)^533 := by
      have hnat : (102202687730302187681 : ℕ)^128*500000000000000^533 ≤ 502623026224229^533*100000000000000000000^128 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        102202687730302187681 100000000000000000000 502623026224229 500000000000000 128 533 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (502623026224229/500000000000000 : ℝ)) (X := (102202687730302187681/100000000000000000000 : ℝ)) (by norm_num) 533 128 (by norm_num) hpowers
    exact h
  have hcorner11 : (52202687730302187681/50000000000000000000 : ℝ) ≤ (252623026224229/250000000000000 : ℝ) ^ (533/128 : ℝ) := by
    have hpowers : (52202687730302187681/50000000000000000000 : ℝ)^128 ≤ (252623026224229/250000000000000 : ℝ)^533 := by
      have hnat : (52202687730302187681 : ℕ)^128*250000000000000^533 ≤ 252623026224229^533*50000000000000000000^128 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        52202687730302187681 50000000000000000000 252623026224229 250000000000000 128 533 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (252623026224229/250000000000000 : ℝ)) (X := (52202687730302187681/50000000000000000000 : ℝ)) (by norm_num) 533 128 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(0 : ℝ) ≤ ((1 : ℝ)+2*(2623026224229/200000000000000 : ℝ)*(0 : ℝ))^(533/128 : ℝ) := by
    rw [show (1 : ℝ)+2*(2623026224229/200000000000000 : ℝ)*(0 : ℝ)=(1 : ℝ) by norm_num, show 1+2*(0 : ℝ)=(1 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(2202687730302187681/100000000000000000000 : ℝ)+(0 : ℝ) ≤ ((1 : ℝ)+(2623026224229/200000000000000 : ℝ)*((2/5 : ℝ)+(0 : ℝ)))^(533/128 : ℝ) := by
    rw [show (1 : ℝ)+(2623026224229/200000000000000 : ℝ)*((2/5 : ℝ)+(0 : ℝ))=(502623026224229/500000000000000 : ℝ) by norm_num, show 1+(2202687730302187681/100000000000000000000 : ℝ)+(0 : ℝ)=(102202687730302187681/100000000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(2202687730302187681/100000000000000000000 : ℝ) ≤ ((1 : ℝ)+2*(2623026224229/200000000000000 : ℝ)*(2/5 : ℝ))^(533/128 : ℝ) := by
    rw [show (1 : ℝ)+2*(2623026224229/200000000000000 : ℝ)*(2/5 : ℝ)=(252623026224229/250000000000000 : ℝ) by norm_num, show 1+2*(2202687730302187681/100000000000000000000 : ℝ)=(52202687730302187681/50000000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (1 : ℝ)*(X 1 0+X 2 0)+(2623026224229/200000000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (533/128 : ℝ)) (lo := (0 : ℝ)) (hi := (2/5 : ℝ)) (c := (1 : ℝ)) (alpha := (2623026224229/200000000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (1 : ℝ)*(X 0 1+X 2 1)+(2623026224229/200000000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (533/128 : ℝ)) (lo := (0 : ℝ)) (hi := (2/5 : ℝ)) (c := (1 : ℝ)) (alpha := (2623026224229/200000000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (1 : ℝ)*(X 0 2+X 1 2)+(2623026224229/200000000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (533/128 : ℝ)) (lo := (0 : ℝ)) (hi := (2/5 : ℝ)) (c := (1 : ℝ)) (alpha := (2623026224229/200000000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-366244633/2000000000 : ℝ)*X 0 0+(300652543/500000000 : ℝ)*X 0 1+(2401002431/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1305_s0_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((688244977/1250000000 : ℝ)*X 1 0+(-315181163/1250000000 : ℝ)*X 1 1+(2401002423/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1305_s0_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((2752979869/5000000000 : ℝ)*X 2 0+(4802004937/10000000000 : ℝ)*X 2 1+(-2521449293/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1305_s0_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((167373597/400000000 : ℝ)*X 0 0+(621722433/2000000000 : ℝ)*X 0 1+(5609967959/10000000000 : ℝ)*X 0 2+(167373597/400000000 : ℝ)*X 1 0+(621722433/2000000000 : ℝ)*X 1 1+(5609967959/10000000000 : ℝ)*X 1 2+(167373597/400000000 : ℝ)*X 2 0+(621722433/2000000000 : ℝ)*X 2 1+(5609967959/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1305_s0_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-1835877177/10000000000 : ℝ)*X 0 0+(193329521/400000000 : ℝ)*X 0 1+(5980704799/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1305_s0_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((1294041243/2500000000 : ℝ)*X 1 0+(-41960923/312500000 : ℝ)*X 1 1+(5980704829/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1305_s0_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((207046601/400000000 : ℝ)*X 2 0+(5980704769/10000000000 : ℝ)*X 2 1+(-1342749549/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1305_s0_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((2096976121/5000000000 : ℝ)*X 0 0+(1109091509/2000000000 : ℝ)*X 0 1+(3175421269/10000000000 : ℝ)*X 0 2+(2096976121/5000000000 : ℝ)*X 1 0+(1109091509/2000000000 : ℝ)*X 1 1+(3175421269/10000000000 : ℝ)*X 1 2+(2096976121/5000000000 : ℝ)*X 2 0+(1109091509/2000000000 : ℝ)*X 2 1+(3175421269/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1305_s0_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  simp only [pair0,Pi.add_apply]
  constructor
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (2015978962520877908367/500000000000000000000000000 : ℝ) := by norm_num
    linear_combination (1045299/2000000000000 : ℝ)*(base1) + (198775719/20000000000000 : ℝ)*(base19) + (98218081/10000000000000 : ℝ)*(base23) + (115742217/100000000000000 : ℝ)*(upper3) + (114729689/100000000000000 : ℝ)*(upper5) + (30638123020453/5000000000000 : ℝ)*(major0) + (30638123020453/5000000000000 : ℝ)*(major1) + (30638123020453/5000000000000 : ℝ)*(major2) + (165147099524877/20000000000000 : ℝ)*(sp0) + (103217203542701/12500000000000 : ℝ)*(sp1) + (412868820019697/50000000000000 : ℝ)*(sp2) + (49973076746531/12500000000000 : ℝ)*(sp3) + (3176860769/100000000000000 : ℝ)*(sp4) + (299592423/20000000000000 : ℝ)*(sp7) + (199893082099657/50000000000000 : ℝ)*(f.failure) + (206434655555051/25000000000000 : ℝ)*(f.sum) + (342998359737/500000000000000000000000000 : ℝ)*base65 + (3538664235737/1000000000000000000000000000 : ℝ)*base67 + (182215087737/1000000000000000000000000000 : ℝ)*base69 + (5284993797737/1000000000000000000000000000 : ℝ)*base71 + (592399274237/500000000000000000000000000 : ℝ)*base73 + (4755673020737/1000000000000000000000000000 : ℝ)*base75 + (1555899153737/1000000000000000000000000000 : ℝ)*base77 + (281061617263/1000000000000000000000000000 : ℝ)*base80 + (876957506763/500000000000000000000000000 : ℝ)*base82 + (1/100000000000000 : ℝ)*base86 + (28814321/5000000000000000000000 : ℝ)*base89 + (28814321/5000000000000000000000 : ℝ)*base91 + (28814321/5000000000000000000000 : ℝ)*base93 + (1/100000000000000 : ℝ)*base96 + hcertificate_margin
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (8849477924187507375483/1250000000000000000000000000 : ℝ) := by norm_num
    linear_combination (26182271/1562500000000 : ℝ)*(base19) + (423961649/25000000000000 : ℝ)*(base23) + (354759/400000000000 : ℝ)*(base32) + (235728281/100000000000000 : ℝ)*(upper3) + (173736987/100000000000000 : ℝ)*(upper5) + (161677393235447/25000000000000 : ℝ)*(major0) + (161677393235447/25000000000000 : ℝ)*(major1) + (161677393235447/25000000000000 : ℝ)*(major2) + (747239401/20000000000000 : ℝ)*(sp1) + (3912892951/100000000000000 : ℝ)*(sp2) + (54467784067431/6250000000000 : ℝ)*(sp4) + (871479133216547/100000000000000 : ℝ)*(sp5) + (17429578726787/2000000000000 : ℝ)*(sp6) + (10548356903221/2500000000000 : ℝ)*(sp7) + (42193436481859/10000000000000 : ℝ)*(f.failure) + (54467784067431/6250000000000 : ℝ)*(f.sum) + (4890156325363/2500000000000000000000000000 : ℝ)*base65 + (52098822045363/5000000000000000000000000000 : ℝ)*base67 + (38504813725363/5000000000000000000000000000 : ℝ)*base69 + (51507402825363/5000000000000000000000000000 : ℝ)*base71 + (10224935325363/2500000000000000000000000000 : ℝ)*base73 + (11377464780363/5000000000000000000000000000 : ℝ)*base75 + (22259913705363/5000000000000000000000000000 : ℝ)*base77 + (2950627860363/5000000000000000000000000000 : ℝ)*base79 + (10027385127863/2500000000000000000000000000 : ℝ)*base81 + (1/100000000000000 : ℝ)*base87 + (12883973/1000000000000000000000 : ℝ)*base90 + (12883973/1000000000000000000000 : ℝ)*base92 + (12883973/1000000000000000000000 : ℝ)*base94 + hcertificate_margin
theorem rectangle_w1305_s0 (p A d : ℝ) (hA : A ≤ 3) (hpa : (533/128 : ℝ) ≤ p) (hpb : p ≤ (4265/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (153272553/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2/5 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (0 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (1133/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (1357/5000 : ℝ)*pair X i i := by
  exact frame_interval_of_base (base_rectangle_w1305_s0 p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 40000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle HlawkaSchatten.DiagonalCutoff6
theorem support_rectangle_w1305_s1_0 (p : ℝ) (hpa : (533/128 : ℝ) ≤ p) (hpb : p ≤ (4265/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-404276791/2000000000 : ℝ)*x 0 + (1131829057/2000000000 : ℝ)*x 1 + (201366413/400000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (404276791/2000000000 : ℝ)^4265 ≤ (12197399846283/100000000000000 : ℝ)^3241 := by
    have hnat : (404276791 : ℕ)^4265*100000000000000^3241 ≤ 12197399846283^3241*2000000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      404276791 2000000000 12197399846283 100000000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1131829057/2000000000 : ℝ)^4265 ≤ (47275051543749/100000000000000 : ℝ)^3241 := by
    have hnat : (1131829057 : ℕ)^4265*100000000000000^3241 ≤ 47275051543749^3241*2000000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1131829057 2000000000 47275051543749 100000000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (201366413/400000000 : ℝ)^4265 ≤ (20263774301123/50000000000000 : ℝ)^3241 := by
    have hnat : (201366413 : ℕ)^4265*50000000000000^3241 ≤ 20263774301123^3241*400000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      201366413 400000000 20263774301123 50000000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4265/1024 : ℝ)) 4265 3241 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-404276791/2000000000 : ℝ), (1131829057/2000000000 : ℝ), (201366413/400000000 : ℝ)] ![(12197399846283/100000000000000 : ℝ), (47275051543749/100000000000000 : ℝ), (20263774301123/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-404276791/2000000000 : ℝ)|^4265 ≤ (12197399846283/100000000000000 : ℝ)^3241
        have hw : |(-404276791/2000000000 : ℝ)|=(404276791/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1131829057/2000000000 : ℝ)|^4265 ≤ (47275051543749/100000000000000 : ℝ)^3241
        have hw : |(1131829057/2000000000 : ℝ)|=(1131829057/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(201366413/400000000 : ℝ)|^4265 ≤ (20263774301123/50000000000000 : ℝ)^3241
        have hw : |(201366413/400000000 : ℝ)|=(201366413/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1305_s1_1 (p : ℝ) (hpa : (533/128 : ℝ) ≤ p) (hpb : p ≤ (4265/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (2704803879/5000000000 : ℝ)*x 0 + (-2355973107/10000000000 : ℝ)*x 1 + (2517080281/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2704803879/5000000000 : ℝ)^4265 ≤ (22275579420437/50000000000000 : ℝ)^3241 := by
    have hnat : (2704803879 : ℕ)^4265*50000000000000^3241 ≤ 22275579420437^3241*5000000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2704803879 5000000000 22275579420437 50000000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2355973107/10000000000 : ℝ)^4265 ≤ (1492129003583/10000000000000 : ℝ)^3241 := by
    have hnat : (2355973107 : ℕ)^4265*10000000000000^3241 ≤ 1492129003583^3241*10000000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2355973107 10000000000 1492129003583 10000000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2517080281/5000000000 : ℝ)^4265 ≤ (40527551113043/100000000000000 : ℝ)^3241 := by
    have hnat : (2517080281 : ℕ)^4265*100000000000000^3241 ≤ 40527551113043^3241*5000000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2517080281 5000000000 40527551113043 100000000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4265/1024 : ℝ)) 4265 3241 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2704803879/5000000000 : ℝ), (-2355973107/10000000000 : ℝ), (2517080281/5000000000 : ℝ)] ![(22275579420437/50000000000000 : ℝ), (1492129003583/10000000000000 : ℝ), (40527551113043/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2704803879/5000000000 : ℝ)|^4265 ≤ (22275579420437/50000000000000 : ℝ)^3241
        have hw : |(2704803879/5000000000 : ℝ)|=(2704803879/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2355973107/10000000000 : ℝ)|^4265 ≤ (1492129003583/10000000000000 : ℝ)^3241
        have hw : |(-2355973107/10000000000 : ℝ)|=(2355973107/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2517080281/5000000000 : ℝ)|^4265 ≤ (40527551113043/100000000000000 : ℝ)^3241
        have hw : |(2517080281/5000000000 : ℝ)|=(2517080281/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1305_s1_2 (p : ℝ) (hpa : (533/128 : ℝ) ≤ p) (hpb : p ≤ (4265/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5409608047/10000000000 : ℝ)*x 0 + (5034160099/10000000000 : ℝ)*x 1 + (-2355973319/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5409608047/10000000000 : ℝ)^4265 ≤ (44551161972941/100000000000000 : ℝ)^3241 := by
    have hnat : (5409608047 : ℕ)^4265*100000000000000^3241 ≤ 44551161972941^3241*10000000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5409608047 10000000000 44551161972941 100000000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5034160099/10000000000 : ℝ)^4265 ≤ (2532971637999/6250000000000 : ℝ)^3241 := by
    have hnat : (5034160099 : ℕ)^4265*6250000000000^3241 ≤ 2532971637999^3241*10000000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5034160099 10000000000 2532971637999 6250000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2355973319/10000000000 : ℝ)^4265 ≤ (14921291802729/100000000000000 : ℝ)^3241 := by
    have hnat : (2355973319 : ℕ)^4265*100000000000000^3241 ≤ 14921291802729^3241*10000000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2355973319 10000000000 14921291802729 100000000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4265/1024 : ℝ)) 4265 3241 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5409608047/10000000000 : ℝ), (5034160099/10000000000 : ℝ), (-2355973319/10000000000 : ℝ)] ![(44551161972941/100000000000000 : ℝ), (2532971637999/6250000000000 : ℝ), (14921291802729/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5409608047/10000000000 : ℝ)|^4265 ≤ (44551161972941/100000000000000 : ℝ)^3241
        have hw : |(5409608047/10000000000 : ℝ)|=(5409608047/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5034160099/10000000000 : ℝ)|^4265 ≤ (2532971637999/6250000000000 : ℝ)^3241
        have hw : |(5034160099/10000000000 : ℝ)|=(5034160099/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2355973319/10000000000 : ℝ)|^4265 ≤ (14921291802729/100000000000000 : ℝ)^3241
        have hw : |(-2355973319/10000000000 : ℝ)|=(2355973319/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1305_s1_3 (p : ℝ) (hpa : (533/128 : ℝ) ≤ p) (hpb : p ≤ (4265/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (4298858193/10000000000 : ℝ)*x 0 + (3699059571/10000000000 : ℝ)*x 1 + (2494967657/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4298858193/10000000000 : ℝ)^4265 ≤ (32923830170481/100000000000000 : ℝ)^3241 := by
    have hnat : (4298858193 : ℕ)^4265*100000000000000^3241 ≤ 32923830170481^3241*10000000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4298858193 10000000000 32923830170481 100000000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3699059571/10000000000 : ℝ)^4265 ≤ (27016493041623/100000000000000 : ℝ)^3241 := by
    have hnat : (3699059571 : ℕ)^4265*100000000000000^3241 ≤ 27016493041623^3241*10000000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3699059571 10000000000 27016493041623 100000000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2494967657/5000000000 : ℝ)^4265 ≤ (4005967677627/10000000000000 : ℝ)^3241 := by
    have hnat : (2494967657 : ℕ)^4265*10000000000000^3241 ≤ 4005967677627^3241*5000000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2494967657 5000000000 4005967677627 10000000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4265/1024 : ℝ)) 4265 3241 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4298858193/10000000000 : ℝ), (3699059571/10000000000 : ℝ), (2494967657/5000000000 : ℝ)] ![(32923830170481/100000000000000 : ℝ), (27016493041623/100000000000000 : ℝ), (4005967677627/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4298858193/10000000000 : ℝ)|^4265 ≤ (32923830170481/100000000000000 : ℝ)^3241
        have hw : |(4298858193/10000000000 : ℝ)|=(4298858193/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3699059571/10000000000 : ℝ)|^4265 ≤ (27016493041623/100000000000000 : ℝ)^3241
        have hw : |(3699059571/10000000000 : ℝ)|=(3699059571/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2494967657/5000000000 : ℝ)|^4265 ≤ (4005967677627/10000000000000 : ℝ)^3241
        have hw : |(2494967657/5000000000 : ℝ)|=(2494967657/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1305_s1_4 (p : ℝ) (hpa : (533/128 : ℝ) ≤ p) (hpb : p ≤ (4265/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-2021993349/10000000000 : ℝ)*x 0 + (201689139/400000000 : ℝ)*x 1 + (5650925943/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2021993349/10000000000 : ℝ)^4265 ≤ (12202239087903/100000000000000 : ℝ)^3241 := by
    have hnat : (2021993349 : ℕ)^4265*100000000000000^3241 ≤ 12202239087903^3241*10000000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2021993349 10000000000 12202239087903 100000000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (201689139/400000000 : ℝ)^4265 ≤ (40613044871433/100000000000000 : ℝ)^3241 := by
    have hnat : (201689139 : ℕ)^4265*100000000000000^3241 ≤ 40613044871433^3241*400000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      201689139 400000000 40613044871433 100000000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5650925943/10000000000 : ℝ)^4265 ≤ (4718471602713/10000000000000 : ℝ)^3241 := by
    have hnat : (5650925943 : ℕ)^4265*10000000000000^3241 ≤ 4718471602713^3241*10000000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5650925943 10000000000 4718471602713 10000000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4265/1024 : ℝ)) 4265 3241 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-2021993349/10000000000 : ℝ), (201689139/400000000 : ℝ), (5650925943/10000000000 : ℝ)] ![(12202239087903/100000000000000 : ℝ), (40613044871433/100000000000000 : ℝ), (4718471602713/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-2021993349/10000000000 : ℝ)|^4265 ≤ (12202239087903/100000000000000 : ℝ)^3241
        have hw : |(-2021993349/10000000000 : ℝ)|=(2021993349/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(201689139/400000000 : ℝ)|^4265 ≤ (40613044871433/100000000000000 : ℝ)^3241
        have hw : |(201689139/400000000 : ℝ)|=(201689139/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5650925943/10000000000 : ℝ)|^4265 ≤ (4718471602713/10000000000000 : ℝ)^3241
        have hw : |(5650925943/10000000000 : ℝ)|=(5650925943/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1305_s1_5 (p : ℝ) (hpa : (533/128 : ℝ) ≤ p) (hpb : p ≤ (4265/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (2623973469/5000000000 : ℝ)*x 0 + (-1739206841/10000000000 : ℝ)*x 1 + (565092673/1000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2623973469/5000000000 : ℝ)^4265 ≤ (21403735670791/50000000000000 : ℝ)^3241 := by
    have hnat : (2623973469 : ℕ)^4265*50000000000000^3241 ≤ 21403735670791^3241*5000000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2623973469 5000000000 21403735670791 50000000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1739206841/10000000000 : ℝ)^4265 ≤ (5003901981819/50000000000000 : ℝ)^3241 := by
    have hnat : (1739206841 : ℕ)^4265*50000000000000^3241 ≤ 5003901981819^3241*10000000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1739206841 10000000000 5003901981819 50000000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (565092673/1000000000 : ℝ)^4265 ≤ (11796181168687/25000000000000 : ℝ)^3241 := by
    have hnat : (565092673 : ℕ)^4265*25000000000000^3241 ≤ 11796181168687^3241*1000000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      565092673 1000000000 11796181168687 25000000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4265/1024 : ℝ)) 4265 3241 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2623973469/5000000000 : ℝ), (-1739206841/10000000000 : ℝ), (565092673/1000000000 : ℝ)] ![(21403735670791/50000000000000 : ℝ), (5003901981819/50000000000000 : ℝ), (11796181168687/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2623973469/5000000000 : ℝ)|^4265 ≤ (21403735670791/50000000000000 : ℝ)^3241
        have hw : |(2623973469/5000000000 : ℝ)|=(2623973469/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1739206841/10000000000 : ℝ)|^4265 ≤ (5003901981819/50000000000000 : ℝ)^3241
        have hw : |(-1739206841/10000000000 : ℝ)|=(1739206841/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(565092673/1000000000 : ℝ)|^4265 ≤ (11796181168687/25000000000000 : ℝ)^3241
        have hw : |(565092673/1000000000 : ℝ)|=(565092673/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1305_s1_6 (p : ℝ) (hpa : (533/128 : ℝ) ≤ p) (hpb : p ≤ (4265/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (262397343/500000000 : ℝ)*x 0 + (1130185263/2000000000 : ℝ)*x 1 + (-347841511/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (262397343/500000000 : ℝ)^4265 ≤ (42807470504313/100000000000000 : ℝ)^3241 := by
    have hnat : (262397343 : ℕ)^4265*100000000000000^3241 ≤ 42807470504313^3241*500000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      262397343 500000000 42807470504313 100000000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1130185263/2000000000 : ℝ)^4265 ≤ (9436944022939/20000000000000 : ℝ)^3241 := by
    have hnat : (1130185263 : ℕ)^4265*20000000000000^3241 ≤ 9436944022939^3241*2000000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1130185263 2000000000 9436944022939 20000000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (347841511/2000000000 : ℝ)^4265 ≤ (10007809370257/100000000000000 : ℝ)^3241 := by
    have hnat : (347841511 : ℕ)^4265*100000000000000^3241 ≤ 10007809370257^3241*2000000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      347841511 2000000000 10007809370257 100000000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4265/1024 : ℝ)) 4265 3241 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(262397343/500000000 : ℝ), (1130185263/2000000000 : ℝ), (-347841511/2000000000 : ℝ)] ![(42807470504313/100000000000000 : ℝ), (9436944022939/20000000000000 : ℝ), (10007809370257/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(262397343/500000000 : ℝ)|^4265 ≤ (42807470504313/100000000000000 : ℝ)^3241
        have hw : |(262397343/500000000 : ℝ)|=(262397343/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1130185263/2000000000 : ℝ)|^4265 ≤ (9436944022939/20000000000000 : ℝ)^3241
        have hw : |(1130185263/2000000000 : ℝ)|=(1130185263/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-347841511/2000000000 : ℝ)|^4265 ≤ (10007809370257/100000000000000 : ℝ)^3241
        have hw : |(-347841511/2000000000 : ℝ)|=(347841511/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1305_s1_7 (p : ℝ) (hpa : (533/128 : ℝ) ≤ p) (hpb : p ≤ (4265/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (4300115889/10000000000 : ℝ)*x 0 + (4973271519/10000000000 : ℝ)*x 1 + (3716035461/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4300115889/10000000000 : ℝ)^4265 ≤ (16468253242239/50000000000000 : ℝ)^3241 := by
    have hnat : (4300115889 : ℕ)^4265*50000000000000^3241 ≤ 16468253242239^3241*10000000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4300115889 10000000000 16468253242239 50000000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4973271519/10000000000 : ℝ)^4265 ≤ (39883723607251/100000000000000 : ℝ)^3241 := by
    have hnat : (4973271519 : ℕ)^4265*100000000000000^3241 ≤ 39883723607251^3241*10000000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4973271519 10000000000 39883723607251 100000000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3716035461/10000000000 : ℝ)^4265 ≤ (13589884947369/50000000000000 : ℝ)^3241 := by
    have hnat : (3716035461 : ℕ)^4265*50000000000000^3241 ≤ 13589884947369^3241*10000000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3716035461 10000000000 13589884947369 50000000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4265/1024 : ℝ)) 4265 3241 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4300115889/10000000000 : ℝ), (4973271519/10000000000 : ℝ), (3716035461/10000000000 : ℝ)] ![(16468253242239/50000000000000 : ℝ), (39883723607251/100000000000000 : ℝ), (13589884947369/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4300115889/10000000000 : ℝ)|^4265 ≤ (16468253242239/50000000000000 : ℝ)^3241
        have hw : |(4300115889/10000000000 : ℝ)|=(4300115889/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4973271519/10000000000 : ℝ)|^4265 ≤ (39883723607251/100000000000000 : ℝ)^3241
        have hw : |(4973271519/10000000000 : ℝ)|=(4973271519/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(3716035461/10000000000 : ℝ)|^4265 ≤ (13589884947369/50000000000000 : ℝ)^3241
        have hw : |(3716035461/10000000000 : ℝ)|=(3716035461/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1305_s1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (533/128 : ℝ) ≤ p) (hpb : p ≤ (4265/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (153272553/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (1357/5000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (1133/100000 : ℝ)*pair X i i ≤ pair X i h) :
    (6537/100000 : ℝ)*pair X 0 0 ≤ pair X 0 1 ∧ pair X 0 1 ≤ (19747/100000 : ℝ)*pair X 0 0 := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (1357/5000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (1133/100000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (1357/5000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (1133/100000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (1357/5000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (1133/100000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (1357/5000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (1133/100000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (1357/5000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (1133/100000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (1357/5000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (1133/100000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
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
  have base1 : ((1 : ℝ)*N 0+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 0]
  have base19 : ((1 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    linarith only [(f.coord 1 2).2]
  have base23 : ((1 : ℝ)*X 2 1+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    linarith only [(f.coord 2 1).2]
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
  have hpowlo : (1133/100000 : ℝ) ^ (533/128 : ℝ) ≤ (197529399161/25000000000000000000 : ℝ) := by
    have hpowers : (1133/100000 : ℝ)^533 ≤ (197529399161/25000000000000000000 : ℝ)^128 := by
      have hnat : (1133 : ℕ)^533*25000000000000000000^128 ≤ 197529399161^128*100000^533 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1133 100000 197529399161 25000000000000000000 533 128 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (1133/100000 : ℝ)) (X := (197529399161/25000000000000000000 : ℝ)) (by norm_num) (by norm_num) 533 128 (by norm_num) hpowers
    exact h
  have hpowhi : (1357/5000 : ℝ) ^ (533/128 : ℝ) ≤ (87608447411880623/20000000000000000000 : ℝ) := by
    have hpowers : (1357/5000 : ℝ)^533 ≤ (87608447411880623/20000000000000000000 : ℝ)^128 := by
      have hnat : (1357 : ℕ)^533*20000000000000000000^128 ≤ 87608447411880623^128*5000^533 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1357 5000 87608447411880623 20000000000000000000 533 128 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (1357/5000 : ℝ)) (X := (87608447411880623/20000000000000000000 : ℝ)) (by norm_num) (by norm_num) 533 128 (by norm_num) hpowers
    exact h
  have hcorner00 : (12500000197529399161/12500000000000000000 : ℝ) ≤ (10000000037949363/10000000000000000 : ℝ) ^ (533/128 : ℝ) := by
    have hpowers : (12500000197529399161/12500000000000000000 : ℝ)^128 ≤ (10000000037949363/10000000000000000 : ℝ)^533 := by
      have hnat : (12500000197529399161 : ℕ)^128*10000000000000000^533 ≤ 10000000037949363^533*12500000000000000000^128 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        12500000197529399161 12500000000000000000 10000000037949363 10000000000000000 128 533 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10000000037949363/10000000000000000 : ℝ)) (X := (12500000197529399161/12500000000000000000 : ℝ)) (by norm_num) 533 128 (by norm_num) hpowers
    exact h
  have hcorner10 : (100438043027176999759/100000000000000000000 : ℝ) ≤ (1001050214516181/1000000000000000 : ℝ) ^ (533/128 : ℝ) := by
    have hpowers : (100438043027176999759/100000000000000000000 : ℝ)^128 ≤ (1001050214516181/1000000000000000 : ℝ)^533 := by
      have hnat : (100438043027176999759 : ℕ)^128*1000000000000000^533 ≤ 1001050214516181^533*100000000000000000000^128 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        100438043027176999759 100000000000000000000 1001050214516181 1000000000000000 128 533 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (1001050214516181/1000000000000000 : ℝ)) (X := (100438043027176999759/100000000000000000000 : ℝ)) (by norm_num) 533 128 (by norm_num) hpowers
    exact h
  have hcorner11 : (10087608447411880623/10000000000000000000 : ℝ) ≤ (10021004252374257/10000000000000000 : ℝ) ^ (533/128 : ℝ) := by
    have hpowers : (10087608447411880623/10000000000000000000 : ℝ)^128 ≤ (10021004252374257/10000000000000000 : ℝ)^533 := by
      have hnat : (10087608447411880623 : ℕ)^128*10000000000000000^533 ≤ 10021004252374257^533*10000000000000000000^128 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        10087608447411880623 10000000000000000000 10021004252374257 10000000000000000 128 533 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10021004252374257/10000000000000000 : ℝ)) (X := (10087608447411880623/10000000000000000000 : ℝ)) (by norm_num) 533 128 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(197529399161/25000000000000000000 : ℝ) ≤ ((86682067737335226213/86690000000000000000 : ℝ)+2*(3500702404149/866900000000000 : ℝ)*(1133/100000 : ℝ))^(533/128 : ℝ) := by
    rw [show (86682067737335226213/86690000000000000000 : ℝ)+2*(3500702404149/866900000000000 : ℝ)*(1133/100000 : ℝ)=(10000000037949363/10000000000000000 : ℝ) by norm_num, show 1+2*(197529399161/25000000000000000000 : ℝ)=(12500000197529399161/12500000000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(87608447411880623/20000000000000000000 : ℝ)+(197529399161/25000000000000000000 : ℝ) ≤ ((86682067737335226213/86690000000000000000 : ℝ)+(3500702404149/866900000000000 : ℝ)*((1357/5000 : ℝ)+(1133/100000 : ℝ)))^(533/128 : ℝ) := by
    rw [show (86682067737335226213/86690000000000000000 : ℝ)+(3500702404149/866900000000000 : ℝ)*((1357/5000 : ℝ)+(1133/100000 : ℝ))=(1001050214516181/1000000000000000 : ℝ) by norm_num, show 1+(87608447411880623/20000000000000000000 : ℝ)+(197529399161/25000000000000000000 : ℝ)=(100438043027176999759/100000000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(87608447411880623/20000000000000000000 : ℝ) ≤ ((86682067737335226213/86690000000000000000 : ℝ)+2*(3500702404149/866900000000000 : ℝ)*(1357/5000 : ℝ))^(533/128 : ℝ) := by
    rw [show (86682067737335226213/86690000000000000000 : ℝ)+2*(3500702404149/866900000000000 : ℝ)*(1357/5000 : ℝ)=(10021004252374257/10000000000000000 : ℝ) by norm_num, show 1+2*(87608447411880623/20000000000000000000 : ℝ)=(10087608447411880623/10000000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (86682067737335226213/86690000000000000000 : ℝ)*(X 1 0+X 2 0)+(3500702404149/866900000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (533/128 : ℝ)) (lo := (1133/100000 : ℝ)) (hi := (1357/5000 : ℝ)) (c := (86682067737335226213/86690000000000000000 : ℝ)) (alpha := (3500702404149/866900000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (86682067737335226213/86690000000000000000 : ℝ)*(X 0 1+X 2 1)+(3500702404149/866900000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (533/128 : ℝ)) (lo := (1133/100000 : ℝ)) (hi := (1357/5000 : ℝ)) (c := (86682067737335226213/86690000000000000000 : ℝ)) (alpha := (3500702404149/866900000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (86682067737335226213/86690000000000000000 : ℝ)*(X 0 2+X 1 2)+(3500702404149/866900000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (533/128 : ℝ)) (lo := (1133/100000 : ℝ)) (hi := (1357/5000 : ℝ)) (c := (86682067737335226213/86690000000000000000 : ℝ)) (alpha := (3500702404149/866900000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-404276791/2000000000 : ℝ)*X 0 0+(1131829057/2000000000 : ℝ)*X 0 1+(201366413/400000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1305_s1_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((2704803879/5000000000 : ℝ)*X 1 0+(-2355973107/10000000000 : ℝ)*X 1 1+(2517080281/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1305_s1_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((5409608047/10000000000 : ℝ)*X 2 0+(5034160099/10000000000 : ℝ)*X 2 1+(-2355973319/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1305_s1_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((4298858193/10000000000 : ℝ)*X 0 0+(3699059571/10000000000 : ℝ)*X 0 1+(2494967657/5000000000 : ℝ)*X 0 2+(4298858193/10000000000 : ℝ)*X 1 0+(3699059571/10000000000 : ℝ)*X 1 1+(2494967657/5000000000 : ℝ)*X 1 2+(4298858193/10000000000 : ℝ)*X 2 0+(3699059571/10000000000 : ℝ)*X 2 1+(2494967657/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1305_s1_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-2021993349/10000000000 : ℝ)*X 0 0+(201689139/400000000 : ℝ)*X 0 1+(5650925943/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1305_s1_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((2623973469/5000000000 : ℝ)*X 1 0+(-1739206841/10000000000 : ℝ)*X 1 1+(565092673/1000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1305_s1_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((262397343/500000000 : ℝ)*X 2 0+(1130185263/2000000000 : ℝ)*X 2 1+(-347841511/2000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1305_s1_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((4300115889/10000000000 : ℝ)*X 0 0+(4973271519/10000000000 : ℝ)*X 0 1+(3716035461/10000000000 : ℝ)*X 0 2+(4300115889/10000000000 : ℝ)*X 1 0+(4973271519/10000000000 : ℝ)*X 1 1+(3716035461/10000000000 : ℝ)*X 1 2+(4300115889/10000000000 : ℝ)*X 2 0+(4973271519/10000000000 : ℝ)*X 2 1+(3716035461/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1305_s1_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  simp only [pair0,Pi.add_apply]
  constructor
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (5465482849135931717379442077/1083625000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (51581303/100000000000000 : ℝ)*(base1) + (804713203/100000000000000 : ℝ)*(base19) + (445096619/50000000000000 : ℝ)*(base23) + (72492969/50000000000000 : ℝ)*(upper3) + (20663083/25000000000000 : ℝ)*(upper5) + (296839987976519/25000000000000 : ℝ)*(major0) + (296839987976519/25000000000000 : ℝ)*(major1) + (296839987976519/25000000000000 : ℝ)*(major2) + (400010801012979/25000000000000 : ℝ)*(sp0) + (1600046669917727/100000000000000 : ℝ)*(sp1) + (400011646109423/25000000000000 : ℝ)*(sp2) + (193667458840977/25000000000000 : ℝ)*(sp3) + (4322160317/100000000000000 : ℝ)*(sp4) + (2374112563/100000000000000 : ℝ)*(sp7) + (387336130528887/50000000000000 : ℝ)*(f.failure) + (160004747463093/10000000000000 : ℝ)*(f.sum) + (30076064859357/21672500000000000000000000000 : ℝ)*base65 + (16713946971805392547/2167250000000000000000000000000000 : ℝ)*base67 + (12740768754896892547/2167250000000000000000000000000000 : ℝ)*base69 + (15492401395837142547/2167250000000000000000000000000000 : ℝ)*base71 + (1583763959993/338632812500000000000000000 : ℝ)*base73 + (5935070734930142547/2167250000000000000000000000000000 : ℝ)*base75 + (10264167680986642547/2167250000000000000000000000000000 : ℝ)*base77 + (3279144991796142547/2167250000000000000000000000000000 : ℝ)*base79 + (193831075860409/43345000000000000000000000000 : ℝ)*base81 + (49261489/5000000000000000000000 : ℝ)*base90 + (49261489/5000000000000000000000 : ℝ)*base92 + (49261489/5000000000000000000000 : ℝ)*base94 + hcertificate_margin
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (10850873563201436388890751147/1083625000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (955920849/50000000000000 : ℝ)*(base19) + (1873181811/100000000000000 : ℝ)*(base23) + (732163/6250000000000 : ℝ)*(upper2) + (299814717/100000000000000 : ℝ)*(upper3) + (209541943/100000000000000 : ℝ)*(upper5) + (609561794330427/50000000000000 : ℝ)*(major0) + (609561794330427/50000000000000 : ℝ)*(major1) + (609561794330427/50000000000000 : ℝ)*(major2) + (10716405177/100000000000000 : ℝ)*(sp1) + (9529399089/100000000000000 : ℝ)*(sp2) + (1642850952494131/100000000000000 : ℝ)*(sp4) + (1642838324247257/100000000000000 : ℝ)*(sp5) + (1642839549913231/100000000000000 : ℝ)*(sp6) + (397697945522201/50000000000000 : ℝ)*(sp7) + (397697945522201/50000000000000 : ℝ)*(f.failure) + (1642850952494131/100000000000000 : ℝ)*(f.sum) + (88307452041109/43345000000000000000000000000 : ℝ)*base66 + (7726864179402682951/4334500000000000000000000000000000 : ℝ)*base67 + (11631758915578682951/4334500000000000000000000000000000 : ℝ)*base69 + (9617795235531182951/4334500000000000000000000000000000 : ℝ)*base71 + (6613648663339/10836250000000000000000000000 : ℝ)*base73 + (8971717068730817049/4334500000000000000000000000000000 : ℝ)*base76 + (1255844232651682951/4334500000000000000000000000000000 : ℝ)*base77 + (30627140124493182951/4334500000000000000000000000000000 : ℝ)*base79 + (35450142584347/5418125000000000000000000000 : ℝ)*base81 + (1/100000000000000 : ℝ)*base85 + (34550847/5000000000000000000000 : ℝ)*base90 + (34550847/5000000000000000000000 : ℝ)*base92 + (34550847/5000000000000000000000 : ℝ)*base94 + hcertificate_margin
theorem rectangle_w1305_s1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (533/128 : ℝ) ≤ p) (hpb : p ≤ (4265/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (153272553/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (1357/5000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (1133/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (6537/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (19747/100000 : ℝ)*pair X i i := by
  exact frame_interval_of_base (base_rectangle_w1305_s1 p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 40000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle HlawkaSchatten.DiagonalCutoff6
theorem support_rectangle_w1305_s2_0 (p : ℝ) (hpa : (533/128 : ℝ) ≤ p) (hpb : p ≤ (4265/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-20648619/100000000 : ℝ)*x 0 + (686290811/1250000000 : ℝ)*x 1 + (5175187873/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (20648619/100000000 : ℝ)^4265 ≤ (501752492141/4000000000000 : ℝ)^3241 := by
    have hnat : (20648619 : ℕ)^4265*4000000000000^3241 ≤ 501752492141^3241*100000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      20648619 100000000 501752492141 4000000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (686290811/1250000000 : ℝ)^4265 ≤ (22714005748501/50000000000000 : ℝ)^3241 := by
    have hnat : (686290811 : ℕ)^4265*50000000000000^3241 ≤ 22714005748501^3241*1250000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      686290811 1250000000 22714005748501 50000000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5175187873/10000000000 : ℝ)^4265 ≤ (21014088093081/50000000000000 : ℝ)^3241 := by
    have hnat : (5175187873 : ℕ)^4265*50000000000000^3241 ≤ 21014088093081^3241*10000000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5175187873 10000000000 21014088093081 50000000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4265/1024 : ℝ)) 4265 3241 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-20648619/100000000 : ℝ), (686290811/1250000000 : ℝ), (5175187873/10000000000 : ℝ)] ![(501752492141/4000000000000 : ℝ), (22714005748501/50000000000000 : ℝ), (21014088093081/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-20648619/100000000 : ℝ)|^4265 ≤ (501752492141/4000000000000 : ℝ)^3241
        have hw : |(-20648619/100000000 : ℝ)|=(20648619/100000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(686290811/1250000000 : ℝ)|^4265 ≤ (22714005748501/50000000000000 : ℝ)^3241
        have hw : |(686290811/1250000000 : ℝ)|=(686290811/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5175187873/10000000000 : ℝ)|^4265 ≤ (21014088093081/50000000000000 : ℝ)^3241
        have hw : |(5175187873/10000000000 : ℝ)|=(5175187873/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1305_s2_1 (p : ℝ) (hpa : (533/128 : ℝ) ≤ p) (hpb : p ≤ (4265/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5368620857/10000000000 : ℝ)*x 0 + (-2228043921/10000000000 : ℝ)*x 1 + (2587593809/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5368620857/10000000000 : ℝ)^4265 ≤ (11026872920921/25000000000000 : ℝ)^3241 := by
    have hnat : (5368620857 : ℕ)^4265*25000000000000^3241 ≤ 11026872920921^3241*10000000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5368620857 10000000000 11026872920921 25000000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2228043921/10000000000 : ℝ)^4265 ≤ (3466083710477/25000000000000 : ℝ)^3241 := by
    have hnat : (2228043921 : ℕ)^4265*25000000000000^3241 ≤ 3466083710477^3241*10000000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2228043921 10000000000 3466083710477 25000000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2587593809/5000000000 : ℝ)^4265 ≤ (8405634692197/20000000000000 : ℝ)^3241 := by
    have hnat : (2587593809 : ℕ)^4265*20000000000000^3241 ≤ 8405634692197^3241*5000000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2587593809 5000000000 8405634692197 20000000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4265/1024 : ℝ)) 4265 3241 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5368620857/10000000000 : ℝ), (-2228043921/10000000000 : ℝ), (2587593809/5000000000 : ℝ)] ![(11026872920921/25000000000000 : ℝ), (3466083710477/25000000000000 : ℝ), (8405634692197/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5368620857/10000000000 : ℝ)|^4265 ≤ (11026872920921/25000000000000 : ℝ)^3241
        have hw : |(5368620857/10000000000 : ℝ)|=(5368620857/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2228043921/10000000000 : ℝ)|^4265 ≤ (3466083710477/25000000000000 : ℝ)^3241
        have hw : |(-2228043921/10000000000 : ℝ)|=(2228043921/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2587593809/5000000000 : ℝ)|^4265 ≤ (8405634692197/20000000000000 : ℝ)^3241
        have hw : |(2587593809/5000000000 : ℝ)|=(2587593809/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1305_s2_2 (p : ℝ) (hpa : (533/128 : ℝ) ≤ p) (hpb : p ≤ (4265/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5368620479/10000000000 : ℝ)*x 0 + (2587593967/5000000000 : ℝ)*x 1 + (-2228044007/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5368620479/10000000000 : ℝ)^4265 ≤ (22053743798451/50000000000000 : ℝ)^3241 := by
    have hnat : (5368620479 : ℕ)^4265*50000000000000^3241 ≤ 22053743798451^3241*10000000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5368620479 10000000000 22053743798451 50000000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2587593967/5000000000 : ℝ)^4265 ≤ (42028176838067/100000000000000 : ℝ)^3241 := by
    have hnat : (2587593967 : ℕ)^4265*100000000000000^3241 ≤ 42028176838067^3241*5000000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2587593967 5000000000 42028176838067 100000000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2228044007/10000000000 : ℝ)^4265 ≤ (1733041943267/12500000000000 : ℝ)^3241 := by
    have hnat : (2228044007 : ℕ)^4265*12500000000000^3241 ≤ 1733041943267^3241*10000000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2228044007 10000000000 1733041943267 12500000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4265/1024 : ℝ)) 4265 3241 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5368620479/10000000000 : ℝ), (2587593967/5000000000 : ℝ), (-2228044007/10000000000 : ℝ)] ![(22053743798451/50000000000000 : ℝ), (42028176838067/100000000000000 : ℝ), (1733041943267/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5368620479/10000000000 : ℝ)|^4265 ≤ (22053743798451/50000000000000 : ℝ)^3241
        have hw : |(5368620479/10000000000 : ℝ)|=(5368620479/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2587593967/5000000000 : ℝ)|^4265 ≤ (42028176838067/100000000000000 : ℝ)^3241
        have hw : |(2587593967/5000000000 : ℝ)|=(2587593967/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2228044007/10000000000 : ℝ)|^4265 ≤ (1733041943267/12500000000000 : ℝ)^3241
        have hw : |(-2228044007/10000000000 : ℝ)|=(2228044007/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1305_s2_3 (p : ℝ) (hpa : (533/128 : ℝ) ≤ p) (hpb : p ≤ (4265/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (4329130339/10000000000 : ℝ)*x 0 + (20076317/50000000 : ℝ)*x 1 + (4666174793/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4329130339/10000000000 : ℝ)^4265 ≤ (8307316949503/25000000000000 : ℝ)^3241 := by
    have hnat : (4329130339 : ℕ)^4265*25000000000000^3241 ≤ 8307316949503^3241*10000000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4329130339 10000000000 8307316949503 25000000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (20076317/50000000 : ℝ)^4265 ≤ (30095859542541/100000000000000 : ℝ)^3241 := by
    have hnat : (20076317 : ℕ)^4265*100000000000000^3241 ≤ 30095859542541^3241*50000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      20076317 50000000 30095859542541 100000000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4666174793/10000000000 : ℝ)^4265 ≤ (2292179539623/6250000000000 : ℝ)^3241 := by
    have hnat : (4666174793 : ℕ)^4265*6250000000000^3241 ≤ 2292179539623^3241*10000000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4666174793 10000000000 2292179539623 6250000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4265/1024 : ℝ)) 4265 3241 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4329130339/10000000000 : ℝ), (20076317/50000000 : ℝ), (4666174793/10000000000 : ℝ)] ![(8307316949503/25000000000000 : ℝ), (30095859542541/100000000000000 : ℝ), (2292179539623/6250000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4329130339/10000000000 : ℝ)|^4265 ≤ (8307316949503/25000000000000 : ℝ)^3241
        have hw : |(4329130339/10000000000 : ℝ)|=(4329130339/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(20076317/50000000 : ℝ)|^4265 ≤ (30095859542541/100000000000000 : ℝ)^3241
        have hw : |(20076317/50000000 : ℝ)|=(20076317/50000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4666174793/10000000000 : ℝ)|^4265 ≤ (2292179539623/6250000000000 : ℝ)^3241
        have hw : |(4666174793/10000000000 : ℝ)|=(4666174793/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1305_s2_4 (p : ℝ) (hpa : (533/128 : ℝ) ≤ p) (hpb : p ≤ (4265/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-2064939451/10000000000 : ℝ)*x 0 + (5177248433/10000000000 : ℝ)*x 1 + (1097649373/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2064939451/10000000000 : ℝ)^4265 ≤ (784027016903/6250000000000 : ℝ)^3241 := by
    have hnat : (2064939451 : ℕ)^4265*6250000000000^3241 ≤ 784027016903^3241*10000000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2064939451 10000000000 784027016903 6250000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5177248433/10000000000 : ℝ)^4265 ≤ (841003974117/2000000000000 : ℝ)^3241 := by
    have hnat : (5177248433 : ℕ)^4265*2000000000000^3241 ≤ 841003974117^3241*10000000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5177248433 10000000000 841003974117 2000000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1097649373/2000000000 : ℝ)^4265 ≤ (11351342251783/25000000000000 : ℝ)^3241 := by
    have hnat : (1097649373 : ℕ)^4265*25000000000000^3241 ≤ 11351342251783^3241*2000000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1097649373 2000000000 11351342251783 25000000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4265/1024 : ℝ)) 4265 3241 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-2064939451/10000000000 : ℝ), (5177248433/10000000000 : ℝ), (1097649373/2000000000 : ℝ)] ![(784027016903/6250000000000 : ℝ), (841003974117/2000000000000 : ℝ), (11351342251783/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-2064939451/10000000000 : ℝ)|^4265 ≤ (784027016903/6250000000000 : ℝ)^3241
        have hw : |(-2064939451/10000000000 : ℝ)|=(2064939451/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5177248433/10000000000 : ℝ)|^4265 ≤ (841003974117/2000000000000 : ℝ)^3241
        have hw : |(5177248433/10000000000 : ℝ)|=(5177248433/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1097649373/2000000000 : ℝ)|^4265 ≤ (11351342251783/25000000000000 : ℝ)^3241
        have hw : |(1097649373/2000000000 : ℝ)|=(1097649373/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1305_s2_5 (p : ℝ) (hpa : (533/128 : ℝ) ≤ p) (hpb : p ≤ (4265/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (264386429/500000000 : ℝ)*x 0 + (-1914984153/10000000000 : ℝ)*x 1 + (1372061743/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (264386429/500000000 : ℝ)^4265 ≤ (43235006387487/100000000000000 : ℝ)^3241 := by
    have hnat : (264386429 : ℕ)^4265*100000000000000^3241 ≤ 43235006387487^3241*500000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      264386429 500000000 43235006387487 100000000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1914984153/10000000000 : ℝ)^4265 ≤ (5679811710257/50000000000000 : ℝ)^3241 := by
    have hnat : (1914984153 : ℕ)^4265*50000000000000^3241 ≤ 5679811710257^3241*10000000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1914984153 10000000000 5679811710257 50000000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1372061743/2500000000 : ℝ)^4265 ≤ (5675671271507/12500000000000 : ℝ)^3241 := by
    have hnat : (1372061743 : ℕ)^4265*12500000000000^3241 ≤ 5675671271507^3241*2500000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1372061743 2500000000 5675671271507 12500000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4265/1024 : ℝ)) 4265 3241 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(264386429/500000000 : ℝ), (-1914984153/10000000000 : ℝ), (1372061743/2500000000 : ℝ)] ![(43235006387487/100000000000000 : ℝ), (5679811710257/50000000000000 : ℝ), (5675671271507/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(264386429/500000000 : ℝ)|^4265 ≤ (43235006387487/100000000000000 : ℝ)^3241
        have hw : |(264386429/500000000 : ℝ)|=(264386429/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1914984153/10000000000 : ℝ)|^4265 ≤ (5679811710257/50000000000000 : ℝ)^3241
        have hw : |(-1914984153/10000000000 : ℝ)|=(1914984153/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1372061743/2500000000 : ℝ)|^4265 ≤ (5675671271507/12500000000000 : ℝ)^3241
        have hw : |(1372061743/2500000000 : ℝ)|=(1372061743/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1305_s2_6 (p : ℝ) (hpa : (533/128 : ℝ) ≤ p) (hpb : p ≤ (4265/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (1321932179/2500000000 : ℝ)*x 0 + (686030859/1250000000 : ℝ)*x 1 + (-957492053/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1321932179/2500000000 : ℝ)^4265 ≤ (43235007850827/100000000000000 : ℝ)^3241 := by
    have hnat : (1321932179 : ℕ)^4265*100000000000000^3241 ≤ 43235007850827^3241*2500000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1321932179 2500000000 43235007850827 100000000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (686030859/1250000000 : ℝ)^4265 ≤ (22702684541671/50000000000000 : ℝ)^3241 := by
    have hnat : (686030859 : ℕ)^4265*50000000000000^3241 ≤ 22702684541671^3241*1250000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      686030859 1250000000 22702684541671 50000000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (957492053/5000000000 : ℝ)^4265 ≤ (1419952881703/12500000000000 : ℝ)^3241 := by
    have hnat : (957492053 : ℕ)^4265*12500000000000^3241 ≤ 1419952881703^3241*5000000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      957492053 5000000000 1419952881703 12500000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4265/1024 : ℝ)) 4265 3241 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1321932179/2500000000 : ℝ), (686030859/1250000000 : ℝ), (-957492053/5000000000 : ℝ)] ![(43235007850827/100000000000000 : ℝ), (22702684541671/50000000000000 : ℝ), (1419952881703/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1321932179/2500000000 : ℝ)|^4265 ≤ (43235007850827/100000000000000 : ℝ)^3241
        have hw : |(1321932179/2500000000 : ℝ)|=(1321932179/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(686030859/1250000000 : ℝ)|^4265 ≤ (22702684541671/50000000000000 : ℝ)^3241
        have hw : |(686030859/1250000000 : ℝ)|=(686030859/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-957492053/5000000000 : ℝ)|^4265 ≤ (1419952881703/12500000000000 : ℝ)^3241
        have hw : |(-957492053/5000000000 : ℝ)|=(957492053/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1305_s2_7 (p : ℝ) (hpa : (533/128 : ℝ) ≤ p) (hpb : p ≤ (4265/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (865857907/2000000000 : ℝ)*x 0 + (2330958421/5000000000 : ℝ)*x 1 + (4019563941/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (865857907/2000000000 : ℝ)^4265 ≤ (3323087583039/10000000000000 : ℝ)^3241 := by
    have hnat : (865857907 : ℕ)^4265*10000000000000^3241 ≤ 3323087583039^3241*2000000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      865857907 2000000000 3323087583039 10000000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2330958421/5000000000 : ℝ)^4265 ≤ (7326167777219/20000000000000 : ℝ)^3241 := by
    have hnat : (2330958421 : ℕ)^4265*20000000000000^3241 ≤ 7326167777219^3241*5000000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2330958421 5000000000 7326167777219 20000000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4019563941/10000000000 : ℝ)^4265 ≤ (30138285266953/100000000000000 : ℝ)^3241 := by
    have hnat : (4019563941 : ℕ)^4265*100000000000000^3241 ≤ 30138285266953^3241*10000000000^4265 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4019563941 10000000000 30138285266953 100000000000000 4265 3241 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4265/1024 : ℝ)) 4265 3241 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(865857907/2000000000 : ℝ), (2330958421/5000000000 : ℝ), (4019563941/10000000000 : ℝ)] ![(3323087583039/10000000000000 : ℝ), (7326167777219/20000000000000 : ℝ), (30138285266953/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(865857907/2000000000 : ℝ)|^4265 ≤ (3323087583039/10000000000000 : ℝ)^3241
        have hw : |(865857907/2000000000 : ℝ)|=(865857907/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2330958421/5000000000 : ℝ)|^4265 ≤ (7326167777219/20000000000000 : ℝ)^3241
        have hw : |(2330958421/5000000000 : ℝ)|=(2330958421/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4019563941/10000000000 : ℝ)|^4265 ≤ (30138285266953/100000000000000 : ℝ)^3241
        have hw : |(4019563941/10000000000 : ℝ)|=(4019563941/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1305_s2 (p A d : ℝ) (hA : A ≤ 3) (hpa : (533/128 : ℝ) ≤ p) (hpb : p ≤ (4265/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (153272553/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (19747/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (6537/100000 : ℝ)*pair X i i ≤ pair X i h) :
    (9599/100000 : ℝ)*pair X 0 0 ≤ pair X 0 1 ∧ pair X 0 1 ≤ (16259/100000 : ℝ)*pair X 0 0 := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (19747/100000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (6537/100000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (19747/100000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (6537/100000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (19747/100000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (6537/100000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (19747/100000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (6537/100000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (19747/100000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (6537/100000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (19747/100000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (6537/100000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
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
  have base19 : ((1 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    linarith only [(f.coord 1 2).2]
  have base23 : ((1 : ℝ)*X 2 1+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    linarith only [(f.coord 2 1).2]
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
  have hpowlo : (6537/100000 : ℝ) ^ (533/128 : ℝ) ≤ (1167244866385803/100000000000000000000 : ℝ) := by
    have hpowers : (6537/100000 : ℝ)^533 ≤ (1167244866385803/100000000000000000000 : ℝ)^128 := by
      have hnat : (6537 : ℕ)^533*100000000000000000000^128 ≤ 1167244866385803^128*100000^533 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        6537 100000 1167244866385803 100000000000000000000 533 128 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (6537/100000 : ℝ)) (X := (1167244866385803/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 533 128 (by norm_num) hpowers
    exact h
  have hpowhi : (19747/100000 : ℝ) ^ (533/128 : ℝ) ≤ (23305190316776663/20000000000000000000 : ℝ) := by
    have hpowers : (19747/100000 : ℝ)^533 ≤ (23305190316776663/20000000000000000000 : ℝ)^128 := by
      have hnat : (19747 : ℕ)^533*20000000000000000000^128 ≤ 23305190316776663^128*100000^533 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        19747 100000 23305190316776663 20000000000000000000 533 128 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (19747/100000 : ℝ)) (X := (23305190316776663/20000000000000000000 : ℝ)) (by norm_num) (by norm_num) 533 128 (by norm_num) hpowers
    exact h
  have hcorner00 : (50001167244866385803/50000000000000000000 : ℝ) ≤ (10000056062295601/10000000000000000 : ℝ) ^ (533/128 : ℝ) := by
    have hpowers : (50001167244866385803/50000000000000000000 : ℝ)^128 ≤ (10000056062295601/10000000000000000 : ℝ)^533 := by
      have hnat : (50001167244866385803 : ℕ)^128*10000000000000000^533 ≤ 10000056062295601^533*50000000000000000000^128 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50001167244866385803 50000000000000000000 10000056062295601 10000000000000000 128 533 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10000056062295601/10000000000000000 : ℝ)) (X := (50001167244866385803/50000000000000000000 : ℝ)) (by norm_num) 533 128 (by norm_num) hpowers
    exact h
  have hcorner10 : (50058846598225134559/50000000000000000000 : ℝ) ≤ (10002825140274269/10000000000000000 : ℝ) ^ (533/128 : ℝ) := by
    have hpowers : (50058846598225134559/50000000000000000000 : ℝ)^128 ≤ (10002825140274269/10000000000000000 : ℝ)^533 := by
      have hnat : (50058846598225134559 : ℕ)^128*10000000000000000^533 ≤ 10002825140274269^533*50000000000000000000^128 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50058846598225134559 50000000000000000000 10002825140274269 10000000000000000 128 533 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10002825140274269/10000000000000000 : ℝ)) (X := (50058846598225134559/50000000000000000000 : ℝ)) (by norm_num) 533 128 (by norm_num) hpowers
    exact h
  have hcorner11 : (10023305190316776663/10000000000000000000 : ℝ) ≤ (10005594218252937/10000000000000000 : ℝ) ^ (533/128 : ℝ) := by
    have hpowers : (10023305190316776663/10000000000000000000 : ℝ)^128 ≤ (10005594218252937/10000000000000000 : ℝ)^533 := by
      have hnat : (10023305190316776663 : ℕ)^128*10000000000000000^533 ≤ 10005594218252937^533*10000000000000000000^128 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        10023305190316776663 10000000000000000000 10005594218252937 10000000000000000 128 533 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10005594218252937/10000000000000000 : ℝ)) (X := (10023305190316776663/10000000000000000000 : ℝ)) (by norm_num) 533 128 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(1167244866385803/100000000000000000000 : ℝ) ≤ ((66032268828715891889/66050000000000000000 : ℝ)+2*(692269494667/330250000000000 : ℝ)*(6537/100000 : ℝ))^(533/128 : ℝ) := by
    rw [show (66032268828715891889/66050000000000000000 : ℝ)+2*(692269494667/330250000000000 : ℝ)*(6537/100000 : ℝ)=(10000056062295601/10000000000000000 : ℝ) by norm_num, show 1+2*(1167244866385803/100000000000000000000 : ℝ)=(50001167244866385803/50000000000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(23305190316776663/20000000000000000000 : ℝ)+(1167244866385803/100000000000000000000 : ℝ) ≤ ((66032268828715891889/66050000000000000000 : ℝ)+(692269494667/330250000000000 : ℝ)*((19747/100000 : ℝ)+(6537/100000 : ℝ)))^(533/128 : ℝ) := by
    rw [show (66032268828715891889/66050000000000000000 : ℝ)+(692269494667/330250000000000 : ℝ)*((19747/100000 : ℝ)+(6537/100000 : ℝ))=(10002825140274269/10000000000000000 : ℝ) by norm_num, show 1+(23305190316776663/20000000000000000000 : ℝ)+(1167244866385803/100000000000000000000 : ℝ)=(50058846598225134559/50000000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(23305190316776663/20000000000000000000 : ℝ) ≤ ((66032268828715891889/66050000000000000000 : ℝ)+2*(692269494667/330250000000000 : ℝ)*(19747/100000 : ℝ))^(533/128 : ℝ) := by
    rw [show (66032268828715891889/66050000000000000000 : ℝ)+2*(692269494667/330250000000000 : ℝ)*(19747/100000 : ℝ)=(10005594218252937/10000000000000000 : ℝ) by norm_num, show 1+2*(23305190316776663/20000000000000000000 : ℝ)=(10023305190316776663/10000000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (66032268828715891889/66050000000000000000 : ℝ)*(X 1 0+X 2 0)+(692269494667/330250000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (533/128 : ℝ)) (lo := (6537/100000 : ℝ)) (hi := (19747/100000 : ℝ)) (c := (66032268828715891889/66050000000000000000 : ℝ)) (alpha := (692269494667/330250000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (66032268828715891889/66050000000000000000 : ℝ)*(X 0 1+X 2 1)+(692269494667/330250000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (533/128 : ℝ)) (lo := (6537/100000 : ℝ)) (hi := (19747/100000 : ℝ)) (c := (66032268828715891889/66050000000000000000 : ℝ)) (alpha := (692269494667/330250000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (66032268828715891889/66050000000000000000 : ℝ)*(X 0 2+X 1 2)+(692269494667/330250000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (533/128 : ℝ)) (lo := (6537/100000 : ℝ)) (hi := (19747/100000 : ℝ)) (c := (66032268828715891889/66050000000000000000 : ℝ)) (alpha := (692269494667/330250000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-20648619/100000000 : ℝ)*X 0 0+(686290811/1250000000 : ℝ)*X 0 1+(5175187873/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1305_s2_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((5368620857/10000000000 : ℝ)*X 1 0+(-2228043921/10000000000 : ℝ)*X 1 1+(2587593809/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1305_s2_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((5368620479/10000000000 : ℝ)*X 2 0+(2587593967/5000000000 : ℝ)*X 2 1+(-2228044007/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1305_s2_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((4329130339/10000000000 : ℝ)*X 0 0+(20076317/50000000 : ℝ)*X 0 1+(4666174793/10000000000 : ℝ)*X 0 2+(4329130339/10000000000 : ℝ)*X 1 0+(20076317/50000000 : ℝ)*X 1 1+(4666174793/10000000000 : ℝ)*X 1 2+(4329130339/10000000000 : ℝ)*X 2 0+(20076317/50000000 : ℝ)*X 2 1+(4666174793/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1305_s2_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-2064939451/10000000000 : ℝ)*X 0 0+(5177248433/10000000000 : ℝ)*X 0 1+(1097649373/2000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1305_s2_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((264386429/500000000 : ℝ)*X 1 0+(-1914984153/10000000000 : ℝ)*X 1 1+(1372061743/2500000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1305_s2_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((1321932179/2500000000 : ℝ)*X 2 0+(686030859/1250000000 : ℝ)*X 2 1+(-957492053/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1305_s2_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((865857907/2000000000 : ℝ)*X 0 0+(2330958421/5000000000 : ℝ)*X 0 1+(4019563941/10000000000 : ℝ)*X 0 2+(865857907/2000000000 : ℝ)*X 1 0+(2330958421/5000000000 : ℝ)*X 1 1+(4019563941/10000000000 : ℝ)*X 1 2+(865857907/2000000000 : ℝ)*X 2 0+(2330958421/5000000000 : ℝ)*X 2 1+(4019563941/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1305_s2_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  simp only [pair0,Pi.add_apply]
  constructor
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (1702062168102029331076978467/1651250000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (212082489/20000000000000 : ℝ)*(base19) + (43419063/6250000000000 : ℝ)*(base23) + (8401323/6250000000000 : ℝ)*(lower2) + (86142443/20000000000000 : ℝ)*(upper3) + (362713/625000000000 : ℝ)*(lower4) + (51620671/25000000000000 : ℝ)*(upper5) + (1177385037408401/50000000000000 : ℝ)*(major0) + (1177385037408401/50000000000000 : ℝ)*(major1) + (1177385037408401/50000000000000 : ℝ)*(major2) + (99162859707007/3125000000000 : ℝ)*(sp0) + (1586605225105889/50000000000000 : ℝ)*(sp1) + (634642163183843/20000000000000 : ℝ)*(sp2) + (768158523635639/50000000000000 : ℝ)*(sp3) + (1155737903/10000000000000 : ℝ)*(sp7) + (1536328604650307/100000000000000 : ℝ)*(f.failure) + (99162859707007/3125000000000 : ℝ)*(f.sum) + (2338975992071/4128125000000000000000000000 : ℝ)*base65 + (38125035668680240511/3302500000000000000000000000000000 : ℝ)*base68 + (25701342636040240511/3302500000000000000000000000000000 : ℝ)*base70 + (7989706217854759489/3302500000000000000000000000000000 : ℝ)*base71 + (132946480054591/16512500000000000000000000000 : ℝ)*base74 + (39831185490770240511/3302500000000000000000000000000000 : ℝ)*base76 + (9912321446442740511/3302500000000000000000000000000000 : ℝ)*base78 + (7630750121674759489/3302500000000000000000000000000000 : ℝ)*base79 + (84037866871607/33025000000000000000000000000 : ℝ)*base82 + (1/100000000000000 : ℝ)*base86 + (1/100000000000000 : ℝ)*base88 + (26123771/10000000000000000000000 : ℝ)*base89 + (26123771/10000000000000000000000 : ℝ)*base91 + (26123771/10000000000000000000000 : ℝ)*base93 + (1/100000000000000 : ℝ)*base95 + hcertificate_margin
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (2513672353701616784429086959/412812500000000000000000000000000 : ℝ) := by norm_num
    linear_combination (1190108069/100000000000000 : ℝ)*(base19) + (185021601/12500000000000 : ℝ)*(base23) + (91955817/50000000000000 : ℝ)*(upper3) + (9588751/12500000000000 : ℝ)*(lower4) + (17756823/25000000000000 : ℝ)*(upper5) + (596528165031877/25000000000000 : ℝ)*(major0) + (596528165031877/25000000000000 : ℝ)*(major1) + (596528165031877/25000000000000 : ℝ)*(major2) + (12375960613/100000000000000 : ℝ)*(sp1) + (8223967667/50000000000000 : ℝ)*(sp2) + (1607723795153501/50000000000000 : ℝ)*(sp4) + (40192925302979/1250000000000 : ℝ)*(sp5) + (160771483109943/5000000000000 : ℝ)*(sp6) + (1556777526976737/100000000000000 : ℝ)*(sp7) + (1556777526976737/100000000000000 : ℝ)*(f.failure) + (1607723795153501/50000000000000 : ℝ)*(f.sum) + (133375364254153/33025000000000000000000000000 : ℝ)*base66 + (1621129828362454347/1651250000000000000000000000000000 : ℝ)*base68 + (10911321288946204347/1651250000000000000000000000000000 : ℝ)*base70 + (17215379307032454347/1651250000000000000000000000000000 : ℝ)*base72 + (48728890356147/33025000000000000000000000000 : ℝ)*base73 + (13364431736726204347/1651250000000000000000000000000000 : ℝ)*base76 + (6229741532538704347/1651250000000000000000000000000000 : ℝ)*base78 + (2221992707625045653/1651250000000000000000000000000000 : ℝ)*base79 + (80081819577803/33025000000000000000000000000 : ℝ)*base82 + (51599561/10000000000000000000000 : ℝ)*base89 + (51599561/10000000000000000000000 : ℝ)*base91 + (51599561/10000000000000000000000 : ℝ)*base93 + hcertificate_margin
theorem rectangle_w1305_s2 (p A d : ℝ) (hA : A ≤ 3) (hpa : (533/128 : ℝ) ≤ p) (hpb : p ≤ (4265/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (153272553/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (19747/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (6537/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (9599/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (16259/100000 : ℝ)*pair X i i := by
  exact frame_interval_of_base (base_rectangle_w1305_s2 p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
theorem rectangle_block_w1305_b0 (p A d : ℝ) (hA : A ≤ 3) (hpa : (533/128 : ℝ) ≤ p) (hpb : p ≤ (4265/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (153272553/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2/5 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (0 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (9599/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (16259/100000 : ℝ)*pair X i i := by
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have h0 := rectangle_w1305_s0 p A d hA hpa hpb X hX hsign hratio hlower
  have h1 := rectangle_w1305_s1 p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h0 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h0 i h hih).1; nlinarith only [hh,hmain i])
  have h2 := rectangle_w1305_s2 p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h1 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h1 i h hih).1; nlinarith only [hh,hmain i])
  exact h2
end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem solution (p A d : ℝ) (hA : A ≤ 3) (hpa : (533/128 : ℝ) ≤ p) (hpb : p ≤ (4265/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (153272553/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2/5 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (0 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (9599/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (16259/100000 : ℝ)*pair X i i := by
  exact HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1305_b0 p A d hA hpa hpb X hX hsign hratio hlower

#print axioms solution
