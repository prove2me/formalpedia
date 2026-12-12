-- Prove2me | solution 1 for SymBoolFunc.filtered_defect_heights_prime
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T21:02:23.809466+00:00
-- url     : https://prove2.me/submissions/eb353f55-cc2d-4508-a0e7-493cb150ec67

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_42.hex_d2.Def_SymBoolFunc_Cube
import Definitions.hex_87.hex_21.Def_SymBoolFunc_Multilinear
import Definitions.hex_38.hex_90.Def_SymBoolFunc_Degree
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_b0.hex_d4.Def_SymBoolFunc_DegreeMoments
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_71.hex_b6.Def_SymBoolFunc_Coordinates
import Definitions.hex_98.hex_4c.Def_SymBoolFunc_StandingParameters
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_97.hex_af.Def_SymBoolFunc_SequencePolynomial
import Definitions.hex_34.hex_21.Def_SymBoolFunc_MinimalPolynomial
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_f5.hex_8c.Def_SymBoolFunc_FlatWindow
import Definitions.hex_4d.hex_bd.Def_SymBoolFunc_FlatteningPolynomial
import Definitions.hex_ea.hex_38.Def_SymBoolFunc_DeterminantSize
import Definitions.hex_e5.hex_2c.Def_SymBoolFunc_AsymptoticParameters
import Definitions.hex_f9.hex_b9.Def_SymBoolFunc_CentralRationalStructure
import Definitions.hex_f8.hex_c3.Def_SymBoolFunc_CentralRecurrenceTheorem
import Definitions.hex_ca.hex_9d.Def_SymBoolFunc_AgreementInterval
import Definitions.hex_b9.hex_ef.Def_SymBoolFunc_AnalyticCircleSeries
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_ab.hex_57.Def_SymBoolFunc_ConfluentProducts
import Definitions.hex_f7.hex_3d.Def_SymBoolFunc_CyclotomicFactorization
import Definitions.hex_aa.hex_09.Def_SymBoolFunc_PadicBounds
import Definitions.hex_e6.hex_69.Def_SymBoolFunc_RecurrenceArithmetic
import Definitions.hex_09.hex_6a.Def_SymBoolFunc_AngularCount
import Definitions.hex_20.hex_b5.Def_SymBoolFunc_RationalCoeff
import Definitions.hex_2f.hex_0a.Def_SymBoolFunc_CoefficientHilbertSpace
import Definitions.hex_d8.hex_a9.Def_SymBoolFunc_ModelSpace
import Definitions.hex_4f.hex_ec.Def_SymBoolFunc_Prediction
import Definitions.hex_65.hex_ad.Def_SymBoolFunc_RationalFilter
import Definitions.hex_e5.hex_8c.Def_SymBoolFunc_Separation
import Definitions.hex_8e.hex_e9.Def_SymBoolFunc_Heights
import Theorems.hex_1a.hex_aa.Thm_SymBoolFunc_FilterData_exists_omega
import Theorems.hex_a8.hex_31.Thm_SymBoolFunc_boundary_mode_separation
import Theorems.hex_13.hex_b5.Thm_SymBoolFunc_eventually_scale_comparison
import Theorems.hex_65.hex_a4.Thm_SymBoolFunc_heights_Q2
import Theorems.hex_95.hex_2f.Thm_SymBoolFunc_heights_V_bound
import Theorems.hex_f0.hex_1a.Thm_SymBoolFunc_heights_arith_N
import Theorems.hex_29.hex_0d.Thm_SymBoolFunc_heights_parts
import Theorems.hex_21.hex_c3.Thm_SymBoolFunc_short_annihilator
import Theorems.hex_e2.hex_87.Thm_SymBoolFunc_sigma_separationN_le
import Theorems.hex_a8.hex_a2.Thm_SymBoolFunc_standing_bounds
import Theorems.hex_db.hex_7d.Thm_SymBoolFunc_twoSidedHankel_det_ne_zero

section

namespace Finset

theorem prod_le_prod₀ {ι R : Type*} [CommMonoidWithZero R] [PartialOrder R] [ZeroLEOneClass R]
    [PosMulMono R] {f g : ι → R} {s : Finset ι} (h0 : ∀ i ∈ s, 0 ≤ f i)
    (h1 : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
  Finset.prod_le_prod h0 h1

end Finset

end

section

namespace SymBoolFunc

open Filter

theorem ellOf_gt_one (n : ℕ) : 1 < ellOf n := by
  rw [ellOf, Real.lt_log_iff_exp_lt (by positivity)]
  have := Real.exp_one_lt_d9
  have h : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset

variable {R : Type*} [CommRing R]

theorem map_twoSidedRecurrence_value {S : Type*} [CommRing S] (f : R →+* S)
    (y : ℤ → R) (P : R[X]) (k : ℤ) :
    f (P.sum (fun j a ↦ y (k + j) * a)) =
      (P.map f).sum (fun j a ↦ f (y (k + j)) * a) := by
  have hd : P.degree < (P.natDegree + 1 : ℕ) :=
    degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self P.natDegree)
  rw [← Polynomial.sum_fin (fun j a ↦ y (k + j) * a) (fun _ ↦ mul_zero _) hd,
    ← Polynomial.sum_fin (fun j a ↦ f (y (k + j)) * a) (fun _ ↦ mul_zero _)
      (degree_map_le.trans_lt hd)]
  simp only [map_sum, map_mul, coeff_map]

/-- Changing coefficient rings preserves a two-sided polynomial recurrence. -/
theorem TwoSidedPolynomialRecurrence.map {S : Type*} [CommRing S] {y : ℤ → R}
    {P : R[X]} (hy : TwoSidedPolynomialRecurrence y P) (f : R →+* S) :
    TwoSidedPolynomialRecurrence (fun k ↦ f (y k)) (P.map f) := by
  intro k
  rw [← map_twoSidedRecurrence_value, hy k, map_zero]

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial

variable {K : Type*} [Field K]

theorem sequenceShift_pow_apply (n : ℕ) (y : ℤ → K) (k : ℤ) :
    (sequenceShift ^ n) y k = y (k + n) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    change (sequenceShift ^ n) y (k + 1) = _
    rw [ih]
    congr 1
    push_cast
    ring

/-- Evaluating a polynomial at the shift gives the coefficient sum used in recurrences. -/
theorem aeval_sequenceShift_apply (P : K[X]) (y : ℤ → K) (k : ℤ) :
    (aeval sequenceShift P) y k = P.sum (fun j a ↦ y (k + j) * a) := by
  have hd : P.degree < (P.natDegree + 1 : ℕ) :=
    degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self P.natDegree)
  rw [aeval_eq_sum_range' (Nat.lt_succ_self P.natDegree),
    ← Polynomial.sum_fin (fun j a ↦ y (k + j) * a) (fun _ ↦ mul_zero _) hd,
    ← Fin.sum_univ_eq_sum_range]
  simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply,
    smul_eq_mul, sequenceShift_pow_apply, mul_comm]

theorem twoSidedPolynomialRecurrence_iff_aeval {P : K[X]} {y : ℤ → K} :
    TwoSidedPolynomialRecurrence y P ↔ (aeval sequenceShift P) y = 0 := by
  simp only [TwoSidedPolynomialRecurrence, funext_iff, aeval_sequenceShift_apply, Pi.zero_apply]

theorem TwoSidedPolynomialRecurrence.mul_left {P : K[X]} {y : ℤ → K}
    (hy : TwoSidedPolynomialRecurrence y P) (Q : K[X]) :
    TwoSidedPolynomialRecurrence y (Q * P) := by
  rw [twoSidedPolynomialRecurrence_iff_aeval] at hy ⊢
  rw [map_mul, Module.End.mul_apply, hy, map_zero]

theorem TwoSidedPolynomialRecurrence.of_dvd {P Q : K[X]} {y : ℤ → K}
    (hy : TwoSidedPolynomialRecurrence y P) (hPQ : P ∣ Q) :
    TwoSidedPolynomialRecurrence y Q := by
  obtain ⟨A, rfl⟩ := hPQ
  simpa only [mul_comm P A] using hy.mul_left A

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial

variable {K : Type*} [Field K]

/-- A monic complex polynomial is the product of `(X - a)^{m_a}` over its distinct roots. -/
theorem monic_eq_prod_roots_pow {P : ℂ[X]} (hP : P.Monic) :
    P = ∏ a ∈ P.roots.toFinset, (X - C a) ^ P.rootMultiplicity a := by
  classical
  conv_lhs => rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hP
    IsAlgClosed.card_roots_eq_natDegree]
  rw [Finset.prod_multiset_map_count]
  apply Finset.prod_congr rfl
  intro a _
  rw [count_roots]

theorem rootPart_eq_filter {P : ℂ[X]} (hP : P ≠ 0) (Z : Finset ℂ) :
    rootPart P Z =
      ∏ a ∈ P.roots.toFinset.filter (· ∈ Z), (X - C a) ^ P.rootMultiplicity a := by
  classical
  rw [rootPart]
  symm
  apply Finset.prod_subset
  · intro a ha; exact (Finset.mem_filter.mp ha).2
  · intro a haZ ha
    have hnot : ¬ P.IsRoot a := by
      intro hr; apply ha
      exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots hP).mpr hr), haZ⟩
    rw [rootMultiplicity_eq_zero hnot, pow_zero]

theorem monic_eq_rootPart_mul_rootCompl {P : ℂ[X]} (hP : P.Monic) (Z : Finset ℂ) :
    P = rootPart P Z * rootCompl P Z := by
  classical
  rw [rootPart_eq_filter hP.ne_zero, rootCompl, Finset.sdiff_eq_filter,
    Finset.prod_filter_mul_prod_filter_not]
  exact monic_eq_prod_roots_pow hP

theorem monic_rootPart (P : ℂ[X]) (Z : Finset ℂ) : (rootPart P Z).Monic :=
  monic_prod_of_monic _ _ fun a _ ↦ (monic_X_sub_C a).pow _

/-- The defining property of components: the component on `Z` satisfies `rootPart P Z`,
the remainder satisfies `rootCompl P Z`, and these two properties determine it. -/
theorem seqComponent_spec {P : ℂ[X]} (hP : P.Monic) {y : ℤ → ℂ}
    (hy : TwoSidedPolynomialRecurrence y P) (Z : Finset ℂ) :
    TwoSidedPolynomialRecurrence (seqComponent P Z y) (rootPart P Z) ∧
      TwoSidedPolynomialRecurrence (y - seqComponent P Z y) (rootCompl P Z) ∧
      ∀ u : ℤ → ℂ, TwoSidedPolynomialRecurrence u (rootPart P Z) →
        TwoSidedPolynomialRecurrence (y - u) (rootCompl P Z) → u = seqComponent P Z y := by
  have hPZ := monic_eq_rootPart_mul_rootCompl hP Z
  set h := isCoprime_rootPart_rootCompl P Z
  set a := Classical.choose h
  set b := Classical.choose (Classical.choose_spec h)
  have hab : a * rootPart P Z + b * rootCompl P Z = 1 :=
    Classical.choose_spec (Classical.choose_spec h)
  have hy' : aeval sequenceShift P y = 0 := twoSidedPolynomialRecurrence_iff_aeval.mp hy
  have hcomp : seqComponent P Z y = aeval sequenceShift (b * rootCompl P Z) y := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [twoSidedPolynomialRecurrence_iff_aeval, hcomp, ← Module.End.mul_apply, ← map_mul,
      show rootPart P Z * (b * rootCompl P Z) = b * P by rw [mul_left_comm, ← hPZ], map_mul,
      Module.End.mul_apply, hy', map_zero]
  · have hsub : y - seqComponent P Z y = aeval sequenceShift (a * rootPart P Z) y := by
      have : aeval sequenceShift (a * rootPart P Z) y +
          aeval sequenceShift (b * rootCompl P Z) y = y := by
        rw [← LinearMap.add_apply, ← map_add, hab, map_one, Module.End.one_apply]
      rw [hcomp]; exact (eq_sub_of_add_eq this).symm
    rw [twoSidedPolynomialRecurrence_iff_aeval, hsub, ← Module.End.mul_apply, ← map_mul,
      show rootCompl P Z * (a * rootPart P Z) = a * P by
        rw [mul_left_comm, mul_comm (rootCompl P Z), ← hPZ], map_mul,
      Module.End.mul_apply, hy', map_zero]
  · intro u hu hyu
    rw [twoSidedPolynomialRecurrence_iff_aeval] at hu hyu
    have h1 : u = aeval sequenceShift (b * rootCompl P Z) u := by
      have : aeval sequenceShift (a * rootPart P Z) u +
          aeval sequenceShift (b * rootCompl P Z) u = u := by
        rw [← LinearMap.add_apply, ← map_add, hab, map_one, Module.End.one_apply]
      rw [map_mul, Module.End.mul_apply, hu, map_zero, zero_add] at this
      exact this.symm
    have h2 : aeval sequenceShift (b * rootCompl P Z) (y - u) = 0 := by
      rw [map_mul, Module.End.mul_apply, hyu, map_zero]
    rw [map_sub, sub_eq_zero] at h2
    rw [hcomp, h1, h2]

theorem shift_eq_zero {w : ℤ → K} (h : sequenceShift w = 0) : w = 0 := by
  funext k
  have := congrFun h (k - 1)
  simpa [sequenceShift] using this

/-- The minimal polynomial of a two-sided sequence does not vanish at zero. -/
theorem IsMinimalPolynomial.coeff_zero_ne_zero {y : ℤ → K} {P : K[X]}
    (hP : IsMinimalPolynomial y P) : P.coeff 0 ≠ 0 := by
  intro h0
  obtain ⟨Q, hQ⟩ : X ∣ P := X_dvd_iff.mpr h0
  have hQrec : TwoSidedPolynomialRecurrence y Q := by
    have hy := twoSidedPolynomialRecurrence_iff_aeval.mp hP.2.1
    rw [hQ, map_mul, Module.End.mul_apply, aeval_X] at hy
    exact twoSidedPolynomialRecurrence_iff_aeval.mpr (shift_eq_zero hy)
  have hdvd := hP.2.2 Q hQrec
  have hQ0 : Q ≠ 0 := by rintro rfl; rw [mul_zero] at hQ; exact hP.1.ne_zero hQ
  have hle := natDegree_le_of_dvd hdvd hQ0
  rw [hQ, natDegree_mul X_ne_zero hQ0, natDegree_X] at hle
  omega

/-- A polynomial of degree below `d` annihilating `y` vanishes if some `d × d` Hankel matrix of
`y` is nonsingular. -/
theorem eq_zero_of_twoSidedHankel_det_ne_zero {y : ℤ → K} {R : K[X]} {k : ℤ} {d : ℕ}
    (hdet : (twoSidedHankel y k d).det ≠ 0) (hR : TwoSidedPolynomialRecurrence y R)
    (hRd : R.degree < d) : R = 0 := by
  classical
  let g : Fin d → K := fun j ↦ R.coeff j.val
  have hg : (twoSidedHankel y k d).mulVec g = 0 := by
    funext i
    have h := hR (k + i)
    rw [← Polynomial.sum_fin (fun j a ↦ y (k + i + j) * a) (fun _ ↦ mul_zero _) hRd] at h
    simp only [Matrix.mulVec, dotProduct, twoSidedHankel, Matrix.of_apply, Pi.zero_apply, g]
    rw [← h]
  have hg0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hg
  ext j
  by_cases hj : j < d
  · have := congrFun hg0 ⟨j, hj⟩
    simpa [g] using this
  · rw [coeff_eq_zero_of_degree_lt (hRd.trans_le (by exact_mod_cast not_lt.mp hj)),
      coeff_zero]

/-- Minimality is preserved by an extension of the coefficient field. -/
theorem IsMinimalPolynomial.map {L : Type*} [Field L] (φ : K →+* L) {y : ℤ → K} {P : K[X]}
    (h : IsMinimalPolynomial y P) : IsMinimalPolynomial (fun k ↦ φ (y k)) (P.map φ) := by
  classical
  have hPm : (P.map φ).Monic := h.1.map φ
  refine ⟨hPm, h.2.1.map φ, ?_⟩
  intro Q hQ
  by_cases hd : P.natDegree = 0
  · rw [eq_one_of_monic_natDegree_zero h.1 hd, Polynomial.map_one]; exact one_dvd _
  have hdeg : (P.map φ).natDegree = P.natDegree := natDegree_map_eq_of_injective φ.injective P
  have hRrec : TwoSidedPolynomialRecurrence (fun k ↦ φ (y k)) (Q %ₘ P.map φ) := by
    have hsplit := modByMonic_add_div Q (P.map φ)
    rw [twoSidedPolynomialRecurrence_iff_aeval] at hQ ⊢
    have hP' := twoSidedPolynomialRecurrence_iff_aeval.mp (h.2.1.map φ)
    rw [← hsplit, map_add, LinearMap.add_apply, map_mul, Module.End.mul_apply] at hQ
    have hcomm : aeval sequenceShift (P.map φ) (aeval sequenceShift (Q /ₘ P.map φ)
        (fun k ↦ φ (y k))) = 0 := by
      rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply, hP',
        map_zero]
    rw [hcomm, add_zero] at hQ
    exact hQ
  have hdet : (twoSidedHankel (fun k ↦ φ (y k)) 0 P.natDegree).det ≠ 0 := by
    have h0 := twoSidedHankel_det_ne_zero h (Nat.one_le_iff_ne_zero.mpr hd) 0
    have hmap : twoSidedHankel (fun k ↦ φ (y k)) 0 P.natDegree =
        (twoSidedHankel y 0 P.natDegree).map φ := by
      ext i j; simp [twoSidedHankel]
    have := RingHom.map_det φ (twoSidedHankel y 0 P.natDegree)
    rw [hmap, show (twoSidedHankel y 0 P.natDegree).map φ =
      φ.mapMatrix (twoSidedHankel y 0 P.natDegree) from rfl, ← this]
    exact (map_ne_zero φ).mpr h0
  have hR0 := eq_zero_of_twoSidedHankel_det_ne_zero hdet hRrec
    (by rw [← hdeg]; exact (degree_modByMonic_lt Q hPm).trans_le degree_le_natDegree)
  exact (modByMonic_eq_zero_iff_dvd hPm).mp hR0

end SymBoolFunc

end

section

namespace SymBoolFunc

open MeasureTheory Polynomial
open scoped ComplexConjugate

theorem unitCircleParam_pow (k : ℕ) (t : AddCircle (1 : ℝ)) :
    unitCircleParam t ^ k = fourier (k : ℤ) t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, Nat.cast_add, Nat.cast_one, fourier_add]
    rfl

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n}

theorem WorkingBlock.ranges_of_scale {S : Standing Λs n} {C : CentralData S} (W : WorkingBlock C)
    (hM : 2 ≤ scaleM Λs n) (hR : 0 < scaleR Λs n)
    (h1 : (scaleM Λs n : ℝ) ^ 3 * scaleR Λs n ≤ n)
    (h2 : (n : ℝ) ≤ 4 * (scaleM Λs n : ℝ) ^ 3 * scaleR Λs n)
    (hr : (deficitScale Λs n : ℝ) = scaleM Λs n * scaleR Λs n) :
    1 ≤ W.w ∧
      cOne ^ 2 / 4 * W.w ^ 2 * deficitScale Λs n ≤ W.bigS ∧
      W.bigS ≤ cOne ^ 2 * W.w ^ 2 * deficitScale Λs n ∧
      cOne * W.w / (4 * scaleM Λs n) ≤ W.kappa ∧ W.kappa ≤ cOne * W.w / scaleM Λs n := by
  set M := (scaleM Λs n : ℝ) with hMdef
  set R := scaleR Λs n
  have hMR : (2 : ℝ) ≤ M := by rw [hMdef]; exact_mod_cast hM
  have hc1 : 0 < cOne := by unfold cOne; positivity
  have hu0 : 0 < uZero Λs n := by unfold uZero; positivity
  have hn : (0 : ℝ) < n := by
    have : (0 : ℝ) < M ^ 3 * R := by positivity
    linarith
  have hlong := W.long
  have hw : (W.u : ℝ) = W.w * uZero Λs n := by
    rw [WorkingBlock.w]; field_simp
  have hw1 : 1 ≤ W.w := by
    rw [WorkingBlock.w, le_div_iff₀ hu0]
    have : ((n - 2 * W.t : ℕ) : ℝ) = W.u := rfl
    linarith
  have hwpos : 0 < W.w := by linarith
  have hu0e : uZero Λs n = cOne * M ^ 2 * R := rfl
  refine ⟨hw1, ?_, ?_, ?_, ?_⟩
  · rw [WorkingBlock.bigS, hw, hu0e, hr, le_div_iff₀ hn]
    have : 0 ≤ cOne ^ 2 * W.w ^ 2 * M ^ 4 * R ^ 2 / 4 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h2
      (by positivity : (0 : ℝ) ≤ cOne ^ 2 * W.w ^ 2 * M * R / 4)]
  · rw [WorkingBlock.bigS, hw, hu0e, hr, div_le_iff₀ hn]
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ cOne ^ 2 * W.w ^ 2 * M * R)]
  · rw [WorkingBlock.kappa, hw, hu0e, div_le_div_iff₀ (by positivity) hn]
    nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ cOne * W.w)]
  · rw [WorkingBlock.kappa, hw, hu0e, div_le_div_iff₀ hn (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ cOne * W.w)]

/-- Equation `eq:agreement-parameter-ranges`, with `w ≥ 1`. -/
theorem agreement_parameter_ranges :
    ∀ᶠ Λs : ℝ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (S : Standing Λs n) (C : CentralData S)
      (W : WorkingBlock C),
      1 ≤ W.w ∧
      cOne ^ 2 / 4 * W.w ^ 2 * deficitScale Λs n ≤ W.bigS ∧
      W.bigS ≤ cOne ^ 2 * W.w ^ 2 * deficitScale Λs n ∧
      cOne * W.w / (4 * scaleM Λs n) ≤ W.kappa ∧ W.kappa ≤ cOne * W.w / scaleM Λs n := by
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with Λs hΛ
  filter_upwards [eventually_scale_comparison hΛ] with n hsc
  obtain ⟨hM2, h1, h2, hΛlo, _, hreq⟩ := hsc
  intro S C W
  have hℓ1 := ellOf_gt_one n
  have hRe : scaleR Λs n = scaleLam Λs n * ellOf n := by
    rw [show scaleLam Λs n = scaleR Λs n / ellOf n from rfl]; field_simp
  have hR : 0 < scaleR Λs n := by rw [hRe]; nlinarith
  apply W.ranges_of_scale hM2 hR h1 h2
  rw [hreq, hRe]; ring

end SymBoolFunc

end

section

namespace SymBoolFunc

open Metric Finset

noncomputable def analyticTaylorCoeff (f : ℂ → ℂ) (j : ℕ) : ℂ :=
  iteratedDeriv j f 0 / (j.factorial : ℂ)

theorem norm_analyticTaylorCoeff_le_radius {f : ℂ → ℂ} {r A : ℝ} (hr : 0 < r)
    (hf : DiffContOnCl ℂ f (ball 0 r)) (hbound : ∀ z ∈ sphere 0 r, ‖f z‖ ≤ A)
    (j : ℕ) : ‖analyticTaylorCoeff f j‖ ≤ A / r ^ j := by
  have he := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr hf hbound
  rw [analyticTaylorCoeff, norm_div, Complex.norm_natCast]
  apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos j))).mpr
  convert he using 1
  all_goals first | rfl | ring

end SymBoolFunc

end

section

namespace SymBoolFunc

open Metric MeasureTheory

theorem exists_larger_analytic_disk {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) :
    ∃ r : ℝ, 1 < r ∧ AnalyticOnNhd ℂ f (closedBall 0 r) := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_cthickening_subset_open
    (isOpen_analyticAt ℂ f) hf
  rw [cthickening_closedBall hδ.le zero_le_one] at hsub
  exact ⟨δ + 1, by linarith, hsub⟩

theorem summable_norm_analyticTaylorCoeff {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) :
    Summable (fun n ↦ ‖analyticTaylorCoeff f n‖) := by
  obtain ⟨r, hr, hfr⟩ := exists_larger_analytic_disk hf
  obtain ⟨A, hA⟩ := (isCompact_sphere (0 : ℂ) r).exists_bound_of_continuousOn
    (hfr.continuousOn.mono sphere_subset_closedBall)
  have hs : Summable (fun n : ℕ ↦ A * (r⁻¹) ^ n) :=
    (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hr)).mul_left A
  apply hs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
  simpa only [div_eq_mul_inv, inv_pow] using norm_analyticTaylorCoeff_le_radius
    (zero_lt_one.trans hr)
    ((hfr.differentiableOn.mono closure_ball_subset_closedBall).diffContOnCl) hA n

theorem hasSum_analytic_circle_series {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) :
    HasSum (fun n : ℕ ↦ analyticTaylorCoeff f n • (fourier (n : ℤ) :
      C(AddCircle (1 : ℝ), ℂ))) (analyticCircleMap f hf) := by
  have hs : Summable (fun n : ℕ ↦ analyticTaylorCoeff f n • (fourier (n : ℤ) :
      C(AddCircle (1 : ℝ), ℂ))) := by
    apply Summable.of_norm
    simpa only [norm_smul, fourier_norm, mul_one] using summable_norm_analyticTaylorCoeff hf
  have he : (∑' n : ℕ, analyticTaylorCoeff f n • (fourier (n : ℤ) :
      C(AddCircle (1 : ℝ), ℂ))) = analyticCircleMap f hf := by
    ext t
    apply ((ContinuousMap.evalCLM ℂ t).hasSum hs.hasSum).unique
    obtain ⟨r, hr, hfr⟩ := exists_larger_analytic_disk hf
    have ht : unitCircleParam t ∈ ball (0 : ℂ) r := by
      simpa only [mem_ball, dist_zero_right, norm_unitCircleParam] using hr
    convert Complex.hasSum_taylorSeries_on_ball
      (hfr.differentiableOn.mono ball_subset_closedBall) ht using 1 <;> try with_reducible_and_instances rfl
    · ext n
      simp only [ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply,
        ← unitCircleParam_pow, analyticTaylorCoeff, sub_zero, smul_eq_mul]
      ring
    · rfl
  exact he ▸ hs.hasSum

noncomputable def circleFourierCoeffCLM (k : ℤ) : C(AddCircle (1 : ℝ), ℂ) →L[ℂ] ℂ :=
  (lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 k).comp
    (fourierBasis.repr.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ))

theorem circleFourierCoeffCLM_apply (k : ℤ) (f : C(AddCircle (1 : ℝ), ℂ)) :
    circleFourierCoeffCLM k f = fourierCoeff f k := by
  change fourierBasis.repr (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ f) k = _
  rw [fourierBasis_repr, fourierCoeff_toLp]

theorem fourierCoeff_analyticCircleMap_nat {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) (k : ℕ) :
    fourierCoeff (analyticCircleMap f hf) (k : ℤ) = analyticTaylorCoeff f k := by
  have hs := (circleFourierCoeffCLM k).hasSum (hasSum_analytic_circle_series hf)
  simp only [map_smul, circleFourierCoeffCLM_apply,
    fourierCoeff_fourier] at hs
  have he : (fun n : ℕ ↦ analyticTaylorCoeff f n •
      (Pi.single (n : ℤ) (1 : ℂ) : ℤ → ℂ) (k : ℤ)) =
      (Pi.single k (analyticTaylorCoeff f k) : ℕ → ℂ) := by
    funext n
    by_cases hn : n = k
    · subst n
      simp
    · simp [hn, Ne.symm hn]
  rw [he] at hs
  apply hs.unique
  simpa only [Pi.single_eq_same] using
    (hasSum_single (f := (Pi.single k (analyticTaylorCoeff f k) : ℕ → ℂ)) k
      (fun n hn ↦ by simp [hn]))

theorem fourierCoeff_analyticCircleMap_neg {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) {k : ℤ} (hk : k < 0) :
    fourierCoeff (analyticCircleMap f hf) k = 0 := by
  have hs := (circleFourierCoeffCLM k).hasSum (hasSum_analytic_circle_series hf)
  simp only [map_smul, circleFourierCoeffCLM_apply,
    fourierCoeff_fourier] at hs
  have he : (fun n : ℕ ↦ analyticTaylorCoeff f n •
      (Pi.single (n : ℤ) (1 : ℂ) : ℤ → ℂ) k) = 0 := by
    funext n
    have hnk : k ≠ (n : ℤ) := ne_of_lt (hk.trans_le (Int.natCast_nonneg n))
    simp [hnk]
  rw [he] at hs
  exact hs.unique hasSum_zero

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Matrix Finset

variable {K : Type*} [Field K]

/-- Taylor coefficients are the usual derivatives divided by the factorial. -/
theorem taylor_coeff_eq_derivative_div {K : Type*} [Field K] [CharZero K]
    (a : K) (m : ℕ) (P : K[X]) :
    (taylor a P).coeff m = ((derivative^[m]) P).eval a / (m.factorial : K) := by
  have h := congrArg (fun Q : K[X] ↦ Q.eval a)
    (congrFun (factorial_smul_hasseDeriv (R := K) (k := m)) P)
  change (m.factorial • hasseDeriv m P).eval a = ((derivative^[m]) P).eval a at h
  rw [eval_smul, nsmul_eq_mul] at h
  rw [taylor_coeff]
  apply (eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))).mpr
  simpa only [mul_comm] using h

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Metric

theorem polynomial_iteratedDeriv_eval (P : ℂ[X]) (j : ℕ) :
    iteratedDeriv j (fun z ↦ P.eval z) = fun z ↦ ((derivative^[j]) P).eval z := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    funext z
    exact Polynomial.deriv _

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset Filter
open scoped Topology

theorem analyticTaylorCoeff_polynomial (P : ℂ[X]) (j : ℕ) :
    analyticTaylorCoeff (fun z ↦ P.eval z) j = P.coeff j := by
  rw [analyticTaylorCoeff, polynomial_iteratedDeriv_eval,
    ← taylor_coeff_eq_derivative_div]
  simp

theorem analyticTaylorCoeff_congr {f g : ℂ → ℂ} (hfg : f =ᶠ[𝓝 0] g) (j : ℕ) :
    analyticTaylorCoeff f j = analyticTaylorCoeff g j := by
  rw [analyticTaylorCoeff, analyticTaylorCoeff, hfg.iteratedDeriv_eq]

theorem analyticTaylorCoeff_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) (j : ℕ) :
    analyticTaylorCoeff (fun z ↦ f z * g z) j =
      ∑ i ∈ range (j + 1), analyticTaylorCoeff f i * analyticTaylorCoeff g (j - i) := by
  rw [analyticTaylorCoeff, iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt, sum_div]
  apply sum_congr rfl
  intro i hi
  have hij : i ≤ j := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [Nat.cast_choose ℂ hij, analyticTaylorCoeff, analyticTaylorCoeff]
  have hfac (k : ℕ) : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hfac]

end SymBoolFunc

end

section

namespace SymBoolFunc

open Metric MeasureTheory Polynomial Finset
open scoped ComplexConjugate

theorem hasSum_circle_inner (f g : C(AddCircle (1 : ℝ), ℂ)) :
    HasSum (fun k : ℤ ↦ fourierCoeff g k * conj (fourierCoeff f k))
      (∫ t, g t * conj (f t) ∂AddCircle.haarAddCircle) := by
  have hs := lp.hasSum_inner (𝕜 := ℂ)
    (fourierBasis.repr (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ f))
    (fourierBasis.repr (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ g))
  simpa only [fourierBasis.repr.inner_map_map, fourierBasis_repr, fourierCoeff_toLp,
    RCLike.inner_apply, ContinuousMap.inner_toLp] using hs

theorem hasSum_analytic_circle_inner {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1))
    (hg : AnalyticOnNhd ℂ g (closedBall 0 1)) :
    HasSum (fun k : ℕ ↦ analyticTaylorCoeff g k * conj (analyticTaylorCoeff f k))
      (∫ t, g (unitCircleParam t) * conj (f (unitCircleParam t))
        ∂AddCircle.haarAddCircle) := by
  have hs := hasSum_circle_inner (analyticCircleMap f hf) (analyticCircleMap g hg)
  have hzero (k : ℤ) (hk : k ∉ Set.range (Nat.cast : ℕ → ℤ)) :
      fourierCoeff (analyticCircleMap g hg) k *
        conj (fourierCoeff (analyticCircleMap f hf) k) = 0 := by
    have hk0 : k < 0 := by
      by_contra h
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt h)
      exact hk ⟨n, rfl⟩
    rw [fourierCoeff_analyticCircleMap_neg hg hk0, zero_mul]
  have hn := ((Nat.cast_injective : Function.Injective (Nat.cast : ℕ → ℤ)).hasSum_iff
    hzero).mpr hs
  simp only [Function.comp_def, fourierCoeff_analyticCircleMap_nat] at hn
  simpa only [analyticCircleMap_apply] using hn

theorem hasSum_analytic_circle_inner_re {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1))
    (hg : AnalyticOnNhd ℂ g (closedBall 0 1)) :
    HasSum (fun k : ℕ ↦ (analyticTaylorCoeff g k * conj (analyticTaylorCoeff f k)).re)
      (∫ t, (g (unitCircleParam t) * conj (f (unitCircleParam t))).re
        ∂AddCircle.haarAddCircle) := by
  have hc := (analyticCircleMap g hg).continuous.mul
    (Complex.continuous_conj.comp (analyticCircleMap f hf).continuous)
  have hi : Integrable (fun t ↦ g (unitCircleParam t) * conj (f (unitCircleParam t)))
      AddCircle.haarAddCircle :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hs := Complex.hasSum_re (hasSum_analytic_circle_inner hf hg)
  convert hs using 1
  exact (show (∫ t, (g (unitCircleParam t) * conj (f (unitCircleParam t))).re
    ∂AddCircle.haarAddCircle) =
      (∫ t, g (unitCircleParam t) * conj (f (unitCircleParam t))
        ∂AddCircle.haarAddCircle).re from integral_re hi)

theorem hasSum_sq_analyticTaylorCoeff {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) :
    HasSum (fun k : ℕ ↦ ‖analyticTaylorCoeff f k‖ ^ 2)
      (∫ t, ‖f (unitCircleParam t)‖ ^ 2 ∂AddCircle.haarAddCircle) := by
  simpa only [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re] using
    hasSum_analytic_circle_inner_re hf hf

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Finset

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n}

theorem signWord_eq_one_or {n : ℕ} (F : Profile n) {k : ℤ} (h0 : 0 ≤ k) (hn : k ≤ n) :
    signWord F k = 1 ∨ signWord F k = -1 := by
  have hk : 0 ≤ k ∧ k.toNat ≤ n := ⟨h0, by omega⟩
  simp only [signWord, hk, and_self, dite_true]
  cases F ⟨k.toNat, by omega⟩ <;> simp [boolValue]

theorem CentralData.minimal_complex (C : CentralData S) : IsMinimalPolynomial C.yc C.Pc := by
  have := C.minimal.map (algebraMap ℚ ℂ)
  have h1 : C.yc = fun k ↦ algebraMap ℚ ℂ (C.y k) := by
    funext k; simp [CentralData.yc]
  rw [h1]; exact this

/-- For large `Λ`, the central block has length at least `3d - 1`, so a short annihilator
exists (Section 5.1). -/
theorem exists_shortAnnihilator :
    ∀ᶠ Λs : ℝ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (S : Standing Λs n) (C : CentralData S),
      Nonempty (ShortAnnihilator C) := by
  have hc1 : 0 < cOne := by unfold cOne; positivity
  filter_upwards [eventually_ge_atTop (max 1 (3 * CDeg / cOne))] with Λs hΛ
  have hΛ1 : 1 ≤ Λs := le_trans (le_max_left _ _) hΛ
  have hΛ2 : 3 * CDeg / cOne ≤ Λs := le_trans (le_max_right _ _) hΛ
  filter_upwards [eventually_scale_comparison hΛ1] with n hsc
  obtain ⟨hM2, _, _, hΛlo, _, _⟩ := hsc
  intro S C
  have hℓ1 := ellOf_gt_one n
  -- the block is long enough
  have h3d : 3 * C.P.natDegree ≤ C.len := by
    have hdeg := C.degree_le
    have hlen := C.len_ge
    have hu : uZero Λs n = cOne * scaleLam Λs n * (scaleM Λs n : ℝ) ^ 2 * ellOf n := by
      unfold uZero
      rw [show scaleR Λs n = scaleLam Λs n * ellOf n by
        rw [show scaleLam Λs n = scaleR Λs n / ellOf n from rfl]; field_simp]
      ring
    have hΛd : 3 * CDeg ≤ cOne * Λs := by rw [div_le_iff₀ hc1] at hΛ2; linarith
    have hM0 : (0 : ℝ) ≤ (scaleM Λs n : ℝ) ^ 2 * ellOf n := by positivity
    have h1 : (3 * C.P.natDegree : ℝ) ≤ uZero Λs n := by
      rw [hu]
      calc (3 * C.P.natDegree : ℝ) ≤ 3 * (CDeg * (scaleM Λs n : ℝ) ^ 2 * ellOf n) := by
            linarith
        _ = 3 * CDeg * ((scaleM Λs n : ℝ) ^ 2 * ellOf n) := by ring
        _ ≤ cOne * Λs * ((scaleM Λs n : ℝ) ^ 2 * ellOf n) := by gcongr
        _ ≤ cOne * scaleLam Λs n * ((scaleM Λs n : ℝ) ^ 2 * ellOf n) := by gcongr
        _ = _ := by ring
    exact_mod_cast h1.trans hlen
  have hcent := C.centered
  obtain ⟨A, h1, h2, h3, h4⟩ := short_annihilator C.minimal C.degree_pos C.start (by
    intro i hi
    have hag := C.agree (C.start + i) (by omega) (by omega)
    have hs := signWord_eq_one_or S.F (k := ((C.start + i : ℕ) : ℤ)) (by positivity) (by omega)
    simp only [Standing.Z] at hag
    push_cast at hag hs
    rcases hs with h | h
    · left; rw [h] at hag; exact_mod_cast hag
    · right; rw [h] at hag; exact_mod_cast hag)
  exact ⟨⟨A, h1, h2, h3, h4⟩⟩

theorem one_le_CDeg : 1 ≤ CDeg := by
  unfold CDeg centralDegreeConstant
  have : 0 ≤ 224 / Real.exp (-(3 / 2 : ℝ)) ^ 2 := by positivity
  linarith

theorem totalDrift_nonneg (P : ℂ[X]) : 0 ≤ totalDrift P :=
  Multiset.sum_nonneg fun x hx ↦ by
    obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hx; exact abs_nonneg _

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Real MeasureTheory

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n}

theorem ShortAnnihilator.dvd_complex {C : CentralData S} (A : ShortAnnihilator C) :
    C.Pc ∣ A.Ac := by
  have := Polynomial.map_dvd (algebraMap ℚ ℂ) A.dvd
  rwa [Polynomial.map_map, show (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ
    from RingHom.ext_int _ _] at this

theorem ShortAnnihilator.natDegree_Ac {C : CentralData S} (A : ShortAnnihilator C) :
    A.Ac.natDegree = A.A.natDegree :=
  natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℂ)) _

theorem ShortAnnihilator.one_le_norm_eval_zero {C : CentralData S} (A : ShortAnnihilator C) :
    1 ≤ ‖A.Ac.eval 0‖ := by
  rw [← coeff_zero_eq_eval_zero, ShortAnnihilator.Ac, coeff_map, eq_intCast, Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs A.coeff_zero_ne

theorem CentralData.Pc_monic (C : CentralData S) : C.Pc.Monic := C.minimal.1.map _

theorem CentralData.Pc_eval_zero_ne (C : CentralData S) : C.Pc.eval 0 ≠ 0 := by
  rw [← coeff_zero_eq_eval_zero]; exact C.minimal_complex.coeff_zero_ne_zero

theorem CentralData.natDegree_Pc (C : CentralData S) : C.Pc.natDegree = C.d :=
  natDegree_map _

theorem standingBoundsHold : StandingBoundsHold standingConsts :=
  Classical.epsilon_spec standing_bounds

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset
open scoped ComplexConjugate

theorem rationalCoeff_convolution (N D : ℂ[X]) (hD : D.coeff 0 ≠ 0) (m : ℕ) :
    ∑ i ∈ range (m + 1), D.coeff i * rationalCoeff N D (m - i) = N.coeff m := by
  have hD' : PowerSeries.constantCoeff (D : PowerSeries ℂ) ≠ 0 := by
    rwa [Polynomial.constantCoeff_coe]
  have h : (D : PowerSeries ℂ) * ((N : PowerSeries ℂ) * (D : PowerSeries ℂ)⁻¹) = N := by
    rw [mul_left_comm, PowerSeries.mul_inv_cancel _ hD', mul_one]
  have := congrArg (PowerSeries.coeff m) h
  rw [PowerSeries.coeff_mul, Polynomial.coeff_coe, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    at this
  simpa [rationalCoeff, Polynomial.coeff_coe] using this

/-- Two sequences with the same convolution against `D`, `D(0) ≠ 0`, are equal. -/
theorem eq_of_convolution_eq (D : ℂ[X]) (hD : D.coeff 0 ≠ 0) (a b : ℕ → ℂ)
    (h : ∀ m, ∑ i ∈ range (m + 1), D.coeff i * a (m - i) =
      ∑ i ∈ range (m + 1), D.coeff i * b (m - i)) : a = b := by
  funext m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have hm := h m
    rw [sum_range_succ', sum_range_succ'] at hm
    have hrest : ∑ i ∈ range m, D.coeff (i + 1) * a (m - (i + 1)) =
        ∑ i ∈ range m, D.coeff (i + 1) * b (m - (i + 1)) := by
      apply sum_congr rfl; intro i hi
      rw [ih (m - (i + 1)) (by have := mem_range.mp hi; omega)]
    rw [hrest, Nat.sub_zero] at hm
    have := add_left_cancel hm
    exact mul_left_cancel₀ hD this

theorem rationalCoeff_eq_analyticTaylorCoeff (N D : ℂ[X]) (hD : D.coeff 0 ≠ 0) (j : ℕ) :
    rationalCoeff N D j = analyticTaylorCoeff (fun z ↦ N.eval z / D.eval z) j := by
  have hD0 : D.eval 0 ≠ 0 := by rwa [← coeff_zero_eq_eval_zero]
  have hfan : AnalyticAt ℂ (fun z ↦ N.eval z / D.eval z) 0 :=
    (N.differentiable.analyticAt 0).div (D.differentiable.analyticAt 0) hD0
  have hconv : ∀ m, ∑ i ∈ range (m + 1), D.coeff i *
      analyticTaylorCoeff (fun z ↦ N.eval z / D.eval z) (m - i) = N.coeff m := by
    intro m
    have hev : (fun z ↦ D.eval z * (N.eval z / D.eval z)) =ᶠ[nhds 0] fun z ↦ N.eval z := by
      have hc : ContinuousAt (fun z ↦ D.eval z) 0 := D.continuous.continuousAt
      filter_upwards [hc.eventually_ne hD0] with z hz
      field_simp
    have := analyticTaylorCoeff_mul (D.differentiable.analyticAt 0) hfan m
    rw [analyticTaylorCoeff_congr hev, analyticTaylorCoeff_polynomial] at this
    rw [this]
    apply sum_congr rfl; intro i _
    rw [analyticTaylorCoeff_polynomial]
  have := eq_of_convolution_eq D hD (rationalCoeff N D)
    (analyticTaylorCoeff (fun z ↦ N.eval z / D.eval z))
    (fun m ↦ by rw [rationalCoeff_convolution N D hD m, hconv m])
  exact congrFun this j

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Metric Finset
open scoped ComplexConjugate

/-- `∏_{c ∈ s} (1 - c z)`. -/
noncomputable def oneSubProd (s : Multiset ℂ) : ℂ[X] := (s.map fun c ↦ 1 - C c * X).prod

theorem eval_oneSubProd (s : Multiset ℂ) (z : ℂ) :
    (oneSubProd s).eval z = (s.map fun c ↦ 1 - c * z).prod := by
  rw [oneSubProd, eval_multiset_prod, Multiset.map_map]
  congr 1; apply Multiset.map_congr rfl; intro c _; simp

theorem roots_oneSubProd_inv (s : Multiset ℂ) (hs : ∀ α ∈ s, α ≠ 0) :
    (oneSubProd (s.map (·⁻¹))).roots = s := by
  rw [oneSubProd, Multiset.map_map, roots_multiset_prod]
  · rw [Multiset.bind_map]
    conv_rhs => rw [← Multiset.map_id' s, ← Multiset.bind_singleton]
    apply Multiset.bind_congr
    intro α hα
    simp only [Function.comp]
    have h : 1 - C α⁻¹ * X = C (-α⁻¹) * (X - C α) := by
      rw [mul_sub, ← C_mul]; field_simp [hs α hα]; simp [C_neg]; ring
    rw [h, roots_C_mul _ (neg_ne_zero.mpr (inv_ne_zero (hs α hα))), roots_X_sub_C]
  · rw [Multiset.mem_map]; rintro ⟨α, _, h⟩
    have := congrArg (eval 0) h; simp at this

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset

theorem abs_exp_sub_one_le (x : ℝ) : |Real.exp x - 1| ≤ |x| * Real.exp |x| := by
  rcases le_total 0 x with hx | hx
  · have h1 := Real.add_one_le_exp x
    rw [abs_of_nonneg (by linarith : 0 ≤ Real.exp x - 1), abs_of_nonneg hx]
    have h2 := Real.add_one_le_exp (-x)
    have h3 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos x]
  · have h1 : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr hx
    rw [abs_of_nonpos (by linarith : Real.exp x - 1 ≤ 0), abs_of_nonpos hx]
    have h2 := Real.add_one_le_exp x
    have h3 : 1 ≤ Real.exp (-x) := Real.one_le_exp (by linarith)
    nlinarith

theorem norm_one_sub_mul_sq {ς : ℂ} (hς : ‖ς‖ = 1) (a : ℝ) :
    ‖1 - (a : ℂ) * ς‖ ^ 2 = 1 - 2 * a * ς.re + a ^ 2 := by
  have h := Complex.sq_norm ς
  rw [hς, Complex.normSq_apply] at h
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_im, Complex.one_im, Complex.mul_im,
    add_zero, zero_sub]
  nlinarith

/-- The factor ratio of Lemma `lem:filter-properties`(a):
`|1 - ς e^{-ρ}| ≤ e^{|ρ| + τ} |1 - ς e^{-τ}|` on `|ς| = 1`, when `τ ≥ 2|ρ|`, `τ > 0`. -/
theorem filter_factor_ratio {ρ τ : ℝ} (hτ : 2 * |ρ| ≤ τ) (hτ0 : 0 < τ) {ς : ℂ}
    (hς : ‖ς‖ = 1) :
    ‖1 - (Real.exp (-ρ) : ℂ) * ς‖ ≤ Real.exp (|ρ| + τ) * ‖1 - (Real.exp (-τ) : ℂ) * ς‖ := by
  set A := Real.exp (-ρ)
  set B := Real.exp (-τ)
  set K := Real.exp (|ρ| + τ)
  have hc := Complex.abs_re_le_norm ς
  rw [hς] at hc
  have hc1 := (abs_le.mp hc).1
  have hc2 := (abs_le.mp hc).2
  have hKB : K * B = Real.exp |ρ| := by
    rw [← Real.exp_add]; congr 1; ring
  have hA : A ≤ Real.exp |ρ| := Real.exp_le_exp.mpr (by linarith [neg_abs_le ρ])
  have hK1 : 1 ≤ K := Real.one_le_exp (by positivity)
  have hB0 : 0 < B := Real.exp_pos _
  -- the endpoint `ς = -1`
  have E2 : 1 + A ≤ K * (1 + B) := by nlinarith
  -- the endpoint `ς = 1`
  have E1 : |1 - A| ≤ K * (1 - B) := by
    have h1 : |1 - A| ≤ |ρ| * Real.exp |ρ| := by
      rw [abs_sub_comm]; have := abs_exp_sub_one_le (-ρ); rwa [abs_neg] at this
    have h2 : τ * B ≤ 1 - B := by
      have := Real.add_one_le_exp τ
      have h3 : Real.exp τ * B = 1 := by rw [← Real.exp_add]; simp
      nlinarith
    have h4 : |ρ| * Real.exp |ρ| ≤ τ * Real.exp |ρ| := by
      have : |ρ| ≤ τ := by linarith [abs_nonneg ρ]
      exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
    calc |1 - A| ≤ τ * Real.exp |ρ| := h1.trans h4
      _ = K * (τ * B) := by rw [← hKB]; ring
      _ ≤ K * (1 - B) := by gcongr
  have E1' : (1 - A) ^ 2 ≤ (K * (1 - B)) ^ 2 := by
    rw [← sq_abs (1 - A)]; exact pow_le_pow_left₀ (abs_nonneg _) E1 2
  have E2' : (1 + A) ^ 2 ≤ (K * (1 + B)) ^ 2 := pow_le_pow_left₀ (by positivity) E2 2
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero, mul_pow,
    norm_one_sub_mul_sq hς, norm_one_sub_mul_sq hς]
  have := mul_nonneg (by linarith : 0 ≤ 1 + ς.re)
    (by linarith : 0 ≤ (K * (1 - B)) ^ 2 - (1 - A) ^ 2)
  have := mul_nonneg (by linarith : 0 ≤ 1 - ς.re)
    (by linarith : 0 ≤ (K * (1 + B)) ^ 2 - (1 + A) ^ 2)
  nlinarith

theorem monic_rootCompl (P : ℂ[X]) (Z : Finset ℂ) : (rootCompl P Z).Monic :=
  monic_prod_of_monic _ _ fun a _ ↦ (monic_X_sub_C a).pow _

/-- The component of a sequence on a set of roots has the corresponding factor of the minimal
polynomial as its minimal polynomial. -/
theorem IsMinimalPolynomial.component {P : ℂ[X]} {y : ℤ → ℂ} (hP : IsMinimalPolynomial y P)
    (Z : Finset ℂ) : IsMinimalPolynomial (seqComponent P Z y) (rootPart P Z) := by
  obtain ⟨h1, h2, _⟩ := seqComponent_spec hP.1 hP.2.1 Z
  refine ⟨monic_rootPart P Z, h1, fun Q hQ ↦ ?_⟩
  have hdiv : P ∣ Q * rootCompl P Z := by
    apply hP.2.2
    rw [twoSidedPolynomialRecurrence_iff_aeval] at hQ h2 ⊢
    have e : (aeval sequenceShift (Q * rootCompl P Z)) y =
        (aeval sequenceShift (Q * rootCompl P Z)) (seqComponent P Z y) +
          (aeval sequenceShift (Q * rootCompl P Z)) (y - seqComponent P Z y) := by
      rw [← map_add]; congr 1; abel
    have e1 : (aeval sequenceShift (Q * rootCompl P Z)) (seqComponent P Z y) = 0 := by
      rw [mul_comm, map_mul, Module.End.mul_apply, hQ, map_zero]
    have e2 : (aeval sequenceShift (Q * rootCompl P Z)) (y - seqComponent P Z y) = 0 := by
      rw [map_mul, Module.End.mul_apply, h2, map_zero]
    rw [e, e1, e2, add_zero]
  have hPZ := monic_eq_rootPart_mul_rootCompl hP.1 Z
  have h' : rootPart P Z * rootCompl P Z ∣ Q * rootCompl P Z := by rw [← hPZ]; exact hdiv
  exact (mul_dvd_mul_iff_right (monic_rootCompl P Z).ne_zero).mp h'

theorem isCoprime_X_sub_C_pow_of_eval_ne {a : ℂ} {Q : ℂ[X]} (h : Q.eval a ≠ 0) (m : ℕ) :
    IsCoprime ((X - C a) ^ m) Q :=
  IsCoprime.pow_left ((Irreducible.coprime_iff_not_dvd (irreducible_X_sub_C a)).mpr
    (fun hd ↦ h (dvd_iff_isRoot.mp hd)))

theorem isCoprime_rootPart_of_eval_ne {P Q : ℂ[X]} {Z : Finset ℂ}
    (h : ∀ a ∈ Z, Q.eval a ≠ 0) : IsCoprime (rootPart P Z) Q :=
  IsCoprime.prod_left fun a ha ↦ isCoprime_X_sub_C_pow_of_eval_ne (h a ha) _

theorem TwoSidedPolynomialRecurrence.shift {y : ℤ → ℂ} {P : ℂ[X]}
    (hy : TwoSidedPolynomialRecurrence y P) (c : ℤ) :
    TwoSidedPolynomialRecurrence (fun k ↦ y (k - c)) P := by
  intro k
  have := hy (k - c)
  simpa only [show ∀ j : ℕ, k + (j : ℤ) - c = k - c + j from fun j ↦ by ring] using this

theorem natDegree_oneSubProd_eq (s : Multiset ℂ) (hs : ∀ c ∈ s, c ≠ 0) :
    (oneSubProd s).natDegree = Multiset.card s := by
  rw [oneSubProd, natDegree_multiset_prod]
  · rw [Multiset.map_map]
    have : ∀ c ∈ s, ((fun p : ℂ[X] ↦ p.natDegree) ∘ fun c ↦ 1 - C c * X) c = 1 := by
      intro c hc
      simp only [Function.comp]
      rw [natDegree_sub_eq_right_of_natDegree_lt] <;> rw [natDegree_C_mul_X _ (hs c hc)]
      simp
    rw [Multiset.map_congr rfl this, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul,
      mul_one]
  · rw [Multiset.mem_map]
    rintro ⟨c, _, h⟩
    have := congrArg (eval 0) h; simp at this

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Finset
open scoped ComplexConjugate

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S}

namespace FilterData

variable {W : WorkingBlock C} {η : ℝ} (F : FilterData C W η)

theorem lam_mem (i : Fin F.K) : F.lam i ∈ C.Pc.roots.filter (fun a ↦ η < rootDrift a) := by
  rw [← F.lam_spec]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val i)

theorem lam_ne_zero (i : Fin F.K) : F.lam i ≠ 0 := by
  intro h
  have := (Multiset.mem_filter.mp (F.lam_mem i)).1
  rw [h] at this
  exact C.Pc_eval_zero_ne ((mem_roots C.Pc_monic.ne_zero).mp this)

theorem drift_lam (i : Fin F.K) : η < rootDrift (F.lam i) :=
  (Multiset.mem_filter.mp (F.lam_mem i)).2

include F in
theorem sigma_pos : 0 < W.sigma := by linarith [F.eta_pos, F.eta_le]

theorem tau_pos (i : Fin F.K) : 0 < F.tau i :=
  lt_of_lt_of_le F.sigma_pos ((le_max_right _ _).trans (F.tau_lower i))

theorem sum_drift_le : ∑ i, rootDrift (F.lam i) ≤ totalDrift C.Pc := by
  have h1 : ∑ i, rootDrift (F.lam i) =
      ((C.Pc.roots.filter (fun a ↦ η < rootDrift a)).map rootDrift).sum := by
    rw [← F.lam_spec, Multiset.map_map]; rfl
  rw [h1, totalDrift]
  conv_rhs => rw [← Multiset.filter_add_not (fun a ↦ η < rootDrift a) C.Pc.roots]
  rw [Multiset.map_add, Multiset.sum_add]
  have : 0 ≤ ((C.Pc.roots.filter (fun a ↦ ¬ η < rootDrift a)).map rootDrift).sum :=
    Multiset.sum_nonneg (fun x hx ↦ by
      obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hx; exact abs_nonneg _)
  linarith

theorem K_le : (F.K : ℝ) ≤ totalDrift C.Pc / η := by
  rw [le_div_iff₀ F.eta_pos]
  calc (F.K : ℝ) * η = ∑ _i : Fin F.K, η := by simp
    _ ≤ ∑ i, rootDrift (F.lam i) := sum_le_sum (fun i _ ↦ (F.drift_lam i).le)
    _ ≤ _ := F.sum_drift_le

theorem lam_eq (i : Fin F.K) : F.lam i = -Complex.exp (rootZeta (F.lam i)) := by
  rw [rootZeta, Complex.exp_log (neg_ne_zero.mpr (F.lam_ne_zero i)), neg_neg]

theorem rootDrift_lam_eq (i : Fin F.K) : rootDrift (F.lam i) = |(rootZeta (F.lam i)).re| := by
  rw [rootDrift, rootZeta, Complex.log_re, norm_neg]

theorem factor_ratio (i : Fin F.K) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖1 - (F.lam i)⁻¹ * z‖ ≤ Real.exp (rootDrift (F.lam i) + F.tau i) * ‖1 - (F.mu i)⁻¹ * z‖ := by
  have hl := F.lam_eq i
  have hd := F.rootDrift_lam_eq i
  set ζ := rootZeta (F.lam i) with hζ
  set ς : ℂ := -(Complex.exp (-((ζ.im : ℂ) * Complex.I)) * z) with hςdef
  have hς : ‖ς‖ = 1 := by
    rw [hςdef, norm_neg, norm_mul, hz, mul_one, show -((ζ.im : ℂ) * Complex.I) =
      ((-ζ.im : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hsplit : ∀ t : ℝ, Complex.exp (-((t : ℂ) + (ζ.im : ℂ) * Complex.I)) =
      (Real.exp (-t) : ℂ) * Complex.exp (-((ζ.im : ℂ) * Complex.I)) := by
    intro t; rw [neg_add, Complex.exp_add, Complex.ofReal_exp]; push_cast; ring
  have e1 : (F.lam i)⁻¹ * z = (Real.exp (-ζ.re) : ℂ) * ς := by
    have hζ' : ζ = (ζ.re : ℂ) + (ζ.im : ℂ) * Complex.I := (Complex.re_add_im ζ).symm
    rw [hl, inv_neg, ← Complex.exp_neg]
    conv_lhs => rw [hζ', hsplit]
    rw [hςdef]; ring
  have e2 : (F.mu i)⁻¹ * z = (Real.exp (-F.tau i) : ℂ) * ς := by
    rw [FilterData.mu, inv_neg, ← Complex.exp_neg, hsplit, hςdef]; ring
  rw [e1, e2, hd]
  exact filter_factor_ratio (by rw [← hd]; exact (le_max_left _ _).trans (F.tau_lower i))
    (F.tau_pos i) hς

theorem norm_mu_inv_lt (i : Fin F.K) : ‖(F.mu i)⁻¹‖ < 1 := by
  rw [FilterData.mu, norm_inv, norm_neg, Complex.norm_exp]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
  exact inv_lt_one_of_one_lt₀ (Real.one_lt_exp_iff.mpr (F.tau_pos i))

theorem Df_eval_ne_zero {z : ℂ} (hz : ‖z‖ ≤ 1) : F.Df.eval z ≠ 0 := by
  rw [FilterData.Df, filterPoly, eval_prod]
  apply prod_ne_zero_iff.mpr
  intro i _
  simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
  intro h
  have h1 : (F.mu i)⁻¹ * z = 1 := by linear_combination -h
  have h2 : ‖(F.mu i)⁻¹ * z‖ < 1 := by
    rw [norm_mul]
    calc ‖(F.mu i)⁻¹‖ * ‖z‖ ≤ ‖(F.mu i)⁻¹‖ := mul_le_of_le_one_right (norm_nonneg _) hz
      _ < 1 := F.norm_mu_inv_lt i
  rw [h1, norm_one] at h2; exact lt_irrefl _ h2

theorem ratio_bound {z : ℂ} (hz : ‖z‖ = 1) :
    ‖F.Cf.eval z / F.Df.eval z‖ ≤ Real.exp (5 * totalDrift C.Pc + 2 * W.sigma * F.K) := by
  have hD := F.Df_eval_ne_zero hz.le
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hD)]
  have hprod : ‖F.Cf.eval z‖ ≤ Real.exp (∑ i, (rootDrift (F.lam i) + F.tau i)) *
      ‖F.Df.eval z‖ := by
    simp only [FilterData.Cf, FilterData.Df, filterPoly, eval_prod, eval_sub, eval_one, eval_mul,
      eval_C, eval_X, norm_prod, Real.exp_sum, ← prod_mul_distrib]
    exact prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ F.factor_ratio i hz)
  refine hprod.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _))
  have hτ : ∀ i, F.tau i ≤ 4 * rootDrift (F.lam i) + 2 * W.sigma := by
    intro i
    have := F.tau_upper i
    have hd0 : 0 ≤ rootDrift (F.lam i) := abs_nonneg _
    have hσ := F.sigma_pos
    have h1 : max (2 * rootDrift (F.lam i)) W.sigma ≤ 2 * rootDrift (F.lam i) + W.sigma :=
      max_le (by linarith) (by linarith)
    linarith
  calc ∑ i, (rootDrift (F.lam i) + F.tau i) ≤
        ∑ i, (5 * rootDrift (F.lam i) + 2 * W.sigma) :=
        sum_le_sum (fun i _ ↦ by linarith [hτ i])
    _ = 5 * ∑ i, rootDrift (F.lam i) + 2 * W.sigma * F.K := by
        rw [sum_add_distrib, ← mul_sum]; simp; ring
    _ ≤ _ := by linarith [F.sum_drift_le]

theorem Df_coeff_zero : F.Df.coeff 0 ≠ 0 := by
  rw [coeff_zero_eq_eval_zero]; exact F.Df_eval_ne_zero (by simp)

theorem phi_eq (j : ℕ) :
    F.phi j = analyticTaylorCoeff (fun z ↦ F.Cf.eval z / F.Df.eval z) j :=
  rationalCoeff_eq_analyticTaylorCoeff _ _ F.Df_coeff_zero j

theorem analyticOnNhd_ratio :
    AnalyticOnNhd ℂ (fun z ↦ F.Cf.eval z / F.Df.eval z) (Metric.closedBall 0 1) := by
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  exact (F.Cf.differentiable.analyticAt z).div (F.Df.differentiable.analyticAt z)
    (F.Df_eval_ne_zero hz)

theorem hasSum_phi_sq : HasSum (fun j ↦ ‖F.phi j‖ ^ 2)
    (∫ t, ‖F.Cf.eval (unitCircleParam t) / F.Df.eval (unitCircleParam t)‖ ^ 2
      ∂AddCircle.haarAddCircle) := by
  simpa only [F.phi_eq] using hasSum_sq_analyticTaylorCoeff F.analyticOnNhd_ratio

theorem tsum_phi_sq_le :
    ∑' j, ‖F.phi j‖ ^ 2 ≤ Real.exp (5 * totalDrift C.Pc + 2 * W.sigma * F.K) ^ 2 := by
  rw [F.hasSum_phi_sq.tsum_eq]
  calc _ ≤ ∫ _t : AddCircle (1 : ℝ),
        Real.exp (5 * totalDrift C.Pc + 2 * W.sigma * F.K) ^ 2 ∂AddCircle.haarAddCircle :=
        MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
          (MeasureTheory.integrable_const _) (Filter.Eventually.of_forall fun t ↦
            pow_le_pow_left₀ (norm_nonneg _) (F.ratio_bound (norm_unitCircleParam t)) 2)
    _ = _ := by simp

theorem norm_Z_le (k : ℤ) : ‖S.Z k‖ ≤ 1 := by
  unfold Standing.Z signWord
  split_ifs with h
  · cases S.F ⟨k.toNat, by omega⟩ <;> simp [boolValue]
  · simp

theorem norm_X_le (k : ℤ) :
    ‖F.X k‖ ≤ Real.sqrt (n + 1) * Real.exp (5 * totalDrift C.Pc + 2 * W.sigma * F.K) := by
  set E := Real.exp (5 * totalDrift C.Pc + 2 * W.sigma * F.K)
  have h1 : ‖F.X k‖ ≤ ∑ j ∈ range (n + 1), ‖F.phi j‖ := by
    rw [FilterData.X]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_Z_le _)
  have h2 : (∑ j ∈ range (n + 1), ‖F.phi j‖) ^ 2 ≤ (n + 1) * E ^ 2 := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := range (n + 1)) (f := fun j ↦ ‖F.phi j‖)
    rw [card_range] at hcs
    have hpart : ∑ j ∈ range (n + 1), ‖F.phi j‖ ^ 2 ≤ ∑' j, ‖F.phi j‖ ^ 2 :=
      sum_le_hasSum _ (fun _ _ ↦ sq_nonneg _) (F.hasSum_phi_sq.summable.hasSum)
    have := F.tsum_phi_sq_le
    push_cast at hcs
    nlinarith
  have h3 : ∑ j ∈ range (n + 1), ‖F.phi j‖ ≤ Real.sqrt (n + 1) * E := by
    have hE : 0 ≤ E := (Real.exp_pos _).le
    rw [← Real.sqrt_sq hE, ← Real.sqrt_mul (by positivity)]
    exact Real.le_sqrt_of_sq_le h2
  exact h1.trans h3

end FilterData
namespace FilterData

variable {W : WorkingBlock C} {η : ℝ} (F : FilterData C W η)

theorem mem_retained {a : ℂ} : a ∈ F.retained ↔ a ∈ C.Pc.roots ∧ rootDrift a ≤ η := by
  simp [FilterData.retained]

theorem Cf_eq_oneSubProd : F.Cf = oneSubProd ((Finset.univ.val.map F.lam).map (·⁻¹)) := by
  rw [FilterData.Cf, filterPoly, oneSubProd, Multiset.map_map, Multiset.map_map]; rfl

theorem roots_Cf : F.Cf.roots = C.Pc.roots.filter (fun a ↦ η < rootDrift a) := by
  rw [F.Cf_eq_oneSubProd, roots_oneSubProd_inv]
  · exact F.lam_spec
  · intro a ha
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp ha
    exact F.lam_ne_zero i

theorem Cf_ne_zero : F.Cf ≠ 0 := by
  intro h
  have : F.Cf.eval 0 = 1 := by
    rw [F.Cf_eq_oneSubProd, eval_oneSubProd]
    simp only [mul_zero, sub_zero, Multiset.map_const', Multiset.prod_replicate, one_pow]
  rw [h, eval_zero] at this; exact zero_ne_one this

theorem retained_eval_Cf_ne {a : ℂ} (ha : a ∈ F.retained) : F.Cf.eval a ≠ 0 := by
  intro h
  have hr : a ∈ F.Cf.roots := (mem_roots F.Cf_ne_zero).mpr h
  rw [F.roots_Cf, Multiset.mem_filter] at hr
  have := (F.mem_retained.mp ha).2
  linarith [hr.2]

theorem retained_eval_Df_ne {a : ℂ} (ha : a ∈ F.retained) : F.Df.eval a ≠ 0 := by
  obtain ⟨ha1, ha2⟩ := F.mem_retained.mp ha
  have ha0 : a ≠ 0 := by
    intro h; rw [h] at ha1
    exact C.Pc_eval_zero_ne ((mem_roots C.Pc_monic.ne_zero).mp ha1)
  have hna : ‖a‖ ≤ Real.exp η := by
    have h1 : Real.log ‖a‖ ≤ η := (le_abs_self _).trans ha2
    calc ‖a‖ = Real.exp (Real.log ‖a‖) := (Real.exp_log (norm_pos_iff.mpr ha0)).symm
      _ ≤ _ := Real.exp_le_exp.mpr h1
  rw [FilterData.Df, filterPoly, eval_prod]
  apply prod_ne_zero_iff.mpr
  intro i _
  simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
  intro h
  have h1 : (F.mu i)⁻¹ * a = 1 := by linear_combination -h
  have hτ : η < F.tau i := by
    have := F.eta_le; have := F.sigma_pos
    have h2 := (le_max_right _ _).trans (F.tau_lower i)
    linarith
  have h2 : ‖(F.mu i)⁻¹ * a‖ < 1 := by
    rw [norm_mul, FilterData.mu, norm_inv, norm_neg, Complex.norm_exp]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
    rw [inv_mul_lt_iff₀ (Real.exp_pos _), mul_one]
    exact lt_of_le_of_lt hna (Real.exp_lt_exp.mpr hτ)
  rw [h1, norm_one] at h2; exact lt_irrefl _ h2

theorem isCoprime_Pret_Cf : IsCoprime F.Pret F.Cf :=
  isCoprime_rootPart_of_eval_ne fun _ ha ↦ F.retained_eval_Cf_ne ha

theorem isCoprime_Pret_Df : IsCoprime F.Pret F.Df :=
  isCoprime_rootPart_of_eval_ne fun _ ha ↦ F.retained_eval_Df_ne ha

theorem yret_minimal : IsMinimalPolynomial F.yret F.Pret :=
  C.minimal_complex.component F.retained

theorem hermite_spec : F.Pret ∣ F.Df * F.hermite - F.Cf := by
  apply Classical.epsilon_spec (p := fun R : ℂ[X] ↦ F.Pret ∣ F.Df * R - F.Cf)
  obtain ⟨u, w, h⟩ := F.isCoprime_Pret_Df
  exact ⟨w * F.Cf, ⟨-u * F.Cf, by linear_combination F.Cf * h⟩⟩

theorem aeval_Pret_yret : aeval sequenceShift F.Pret F.yret = 0 :=
  twoSidedPolynomialRecurrence_iff_aeval.mp F.yret_minimal.2.1

theorem Df_v : aeval sequenceShift F.Df F.v = aeval sequenceShift F.Cf F.yret := by
  obtain ⟨q, hq⟩ := F.hermite_spec
  rw [FilterData.v, ← Module.End.mul_apply, ← map_mul,
    show F.Df * F.hermite = F.Cf + F.Pret * q by linear_combination hq, map_add,
    LinearMap.add_apply, mul_comm, map_mul, Module.End.mul_apply, F.aeval_Pret_yret, map_zero,
    add_zero]

theorem v_minimal : IsMinimalPolynomial F.v F.Pret := by
  refine ⟨monic_rootPart _ _, ?_, fun Q hQ ↦ ?_⟩
  · rw [twoSidedPolynomialRecurrence_iff_aeval, FilterData.v, ← Module.End.mul_apply,
      ← map_mul, mul_comm, map_mul, Module.End.mul_apply, F.aeval_Pret_yret, map_zero]
  · rw [twoSidedPolynomialRecurrence_iff_aeval] at hQ
    have h1 : TwoSidedPolynomialRecurrence F.yret (Q * F.Cf) := by
      rw [twoSidedPolynomialRecurrence_iff_aeval, map_mul, Module.End.mul_apply, ← F.Df_v,
        ← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply, hQ, map_zero]
    exact F.isCoprime_Pret_Cf.dvd_of_dvd_mul_right (F.yret_minimal.2.2 _ h1)

theorem v_annihilated (A : ShortAnnihilator C) :
    TwoSidedPolynomialRecurrence F.v A.Ac := by
  have h1 : F.Pret ∣ C.Pc := ⟨rootCompl C.Pc F.retained,
    monic_eq_rootPart_mul_rootCompl C.Pc_monic F.retained⟩
  exact F.v_minimal.2.1.of_dvd (h1.trans A.dvd_complex)

end FilterData
namespace FilterData

variable {W : WorkingBlock C} {η : ℝ} (F : FilterData C W η)

theorem Df_eq_oneSubProd : F.Df = oneSubProd ((Finset.univ.val.map F.mu).map (·⁻¹)) := by
  rw [FilterData.Df, filterPoly, oneSubProd, Multiset.map_map, Multiset.map_map]; rfl

theorem mu_ne_zero (i : Fin F.K) : F.mu i ≠ 0 := by
  rw [FilterData.mu]; exact neg_ne_zero.mpr (Complex.exp_ne_zero _)

theorem natDegree_Df : F.Df.natDegree = F.K := by
  rw [F.Df_eq_oneSubProd, natDegree_oneSubProd_eq]
  · simp
  · intro c hc
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hc
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx
    exact inv_ne_zero (F.mu_ne_zero i)

theorem coeff_zero_Df : F.Df.coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, F.Df_eq_oneSubProd, eval_oneSubProd]
  simp only [mul_zero, sub_zero, Multiset.map_const', Multiset.prod_replicate, one_pow]

end FilterData

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Finset

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S}

theorem IsMinimalPolynomial.shift {y : ℤ → ℂ} {P : ℂ[X]} (hP : IsMinimalPolynomial y P) (c : ℤ) :
    IsMinimalPolynomial (fun k ↦ y (k + c)) P := by
  have e : (fun k ↦ y (k + c)) = fun k ↦ y (k - (-c)) := by funext k; ring_nf
  refine ⟨hP.1, ?_, fun Q hQ ↦ hP.2.2 Q ?_⟩
  · rw [e]; exact hP.2.1.shift (-c)
  · have := hQ.shift c
    simpa using this

namespace FilterData

variable {W : WorkingBlock C} {η : ℝ} (F : FilterData C W η)

theorem roots_Df : F.Df.roots = Finset.univ.val.map F.mu := by
  rw [F.Df_eq_oneSubProd, roots_oneSubProd_inv]
  intro a ha
  obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp ha
  exact F.mu_ne_zero i

theorem norm_mu (i : Fin F.K) : ‖F.mu i‖ = Real.exp (F.tau i) := by
  rw [FilterData.mu, norm_neg, Complex.norm_exp]
  simp

theorem Df_roots_large : ∀ a ∈ F.Df.roots, Real.exp W.sigma ≤ ‖a‖ := by
  intro a ha
  rw [F.roots_Df] at ha
  obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp ha
  rw [F.norm_mu]
  exact Real.exp_le_exp.mpr ((le_max_right _ _).trans (F.tau_lower i))

theorem Pret_roots : ∀ a ∈ F.Pret.roots, Real.exp (-η) ≤ ‖a‖ ∧ ‖a‖ ≤ Real.exp η := by
  classical
  intro a ha
  have hP0 : F.Pret ≠ 0 := (monic_rootPart _ _).ne_zero
  have hroot := (mem_roots hP0).mp ha
  rw [IsRoot, FilterData.Pret, rootPart, eval_prod] at hroot
  obtain ⟨b, hb, hb0⟩ := prod_eq_zero_iff.mp hroot
  rw [eval_pow, eval_sub, eval_X, eval_C] at hb0
  have hab : a = b := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hb0)
  subst hab
  obtain ⟨ha1, ha2⟩ := F.mem_retained.mp hb
  have ha0 : a ≠ 0 := by
    intro h; rw [h] at ha1
    exact C.Pc_eval_zero_ne ((mem_roots C.Pc_monic.ne_zero).mp ha1)
  have hn := norm_pos_iff.mpr ha0
  have hl := abs_le.mp ha2
  constructor
  · calc Real.exp (-η) ≤ Real.exp (Real.log ‖a‖) := Real.exp_le_exp.mpr (by linarith [hl.1])
      _ = ‖a‖ := Real.exp_log hn
  · calc ‖a‖ = Real.exp (Real.log ‖a‖) := (Real.exp_log hn).symm
      _ ≤ Real.exp η := Real.exp_le_exp.mpr hl.2

include F in
theorem sigma_le_one : W.sigma ≤ 1 := by
  have hn : (0 : ℝ) < n := by have := W.two_t_lt; exact_mod_cast (by omega : 0 < n)
  have e : W.sigma = 128 * W.u / n := by rw [WorkingBlock.sigma, WorkingBlock.kappa]; ring
  rw [e, div_le_one hn]; have := F.u_le; linarith

omit F in
theorem one_le_natDegree_A (A : ShortAnnihilator C) : 1 ≤ A.A.natDegree := by
  have hAc0 : A.Ac ≠ 0 := by
    intro h; have := A.one_le_norm_eval_zero; rw [h] at this; simp at this; linarith
  have h1 := natDegree_le_of_dvd A.dvd_complex hAc0
  rw [C.natDegree_Pc, A.natDegree_Ac] at h1
  have := C.degree_pos; unfold CentralData.d at h1; omega

/-- Proposition `prop:boundary-mode-separation` on the agreement block `I`, numbered by
`j ↦ t + j`, `1 ≤ j ≤ B = u - 1`. -/
theorem separation_applied (A : ShortAnnihilator C) (hK : F.K + 1 < W.u)
    (hX : ∀ k : ℕ, k ≤ n → ‖F.X k‖ ≤ Real.exp (ellOf n)) (hησ : η ≤ W.sigma / 32)
    (h₂ : separationN F.K (W.u - 1) (Real.exp (ellOf n)) W.sigma + A.A.natDegree ≤ W.u - 1)
    (h₃ : 16 ^ F.K * Real.exp (-W.sigma * ((W.u - 1 : ℕ) : ℝ)) ≤ 1 / 2) :
    ∃ ω : ℤ → ℂ, TwoSidedPolynomialRecurrence ω F.Df ∧
      (∀ k : ℤ, (W.t : ℤ) < k → k < (n : ℤ) - W.t → F.X k = F.v k + ω k) ∧
      F.X W.t - F.v W.t = W.e + ω W.t ∧
      (∀ k : ℤ, (W.t : ℤ) ≤ k → k ≤ (n : ℤ) - W.t - 1 →
        ‖F.v k‖ ≤ separationV (Real.exp (ellOf n)) (intHeight A.A) A.A.natDegree
          (separationN F.K (W.u - 1) (Real.exp (ellOf n)) W.sigma) W.sigma) ∧
      (∀ k : ℤ, k ≤ (n : ℤ) - W.t - 1 →
        ‖ω k‖ ≤ 2 * separationV (Real.exp (ellOf n)) (intHeight A.A) A.A.natDegree
          (separationN F.K (W.u - 1) (Real.exp (ellOf n)) W.sigma) W.sigma *
          Real.sqrt (2 * ((W.u - 1 : ℕ) : ℝ)) * 4 ^ F.K *
            Real.exp (-W.sigma * (((n : ℤ) - W.t - 1 - k : ℤ) : ℝ) / 2)) := by
  obtain ⟨ω, hω, hXvω, he⟩ := F.exists_omega hK
  have hu : W.u = n - 2 * W.t := rfl
  have h2t := W.two_t_lt
  set B := W.u - 1 with hB
  have hDdeg := F.natDegree_Df
  have hsep := boundary_mode_separation (B := B) (fun j ↦ F.v (W.t + j)) (fun j ↦ ω (W.t + j))
    (H := Real.exp (ellOf n)) (Real.one_le_exp (by linarith [ellOf_gt_one n]))
    (fun j hj1 hjB ↦ by
      rw [← hXvω _ (by omega) (by omega)]
      have := hX (W.t + j) (by omega)
      push_cast at this; exact this)
    (by
      have := F.v_minimal.shift (W.t : ℤ)
      simpa [add_comm] using this)
    F.Pret_roots F.Df F.coeff_zero_Df F.Df_roots_large F.sigma_pos F.sigma_le_one
    (by
      have := hω.shift (-(W.t : ℤ))
      simpa [add_comm] using this)
    A.A (by
      have := (F.v_annihilated A).shift (-(W.t : ℤ))
      simpa [add_comm, ShortAnnihilator.Ac] using this)
    (one_le_natDegree_A A) A.coeff_zero_ne hησ (by rw [hDdeg]; exact h₂)
    (by rw [hDdeg]; exact h₃)
  rw [hDdeg] at hsep
  obtain ⟨hv, hωb⟩ := hsep
  refine ⟨ω, hω, hXvω, he, fun k hk1 hk2 ↦ ?_, fun k hk ↦ ?_⟩
  · have := hv (k - W.t).toNat (by omega)
    rwa [show (W.t : ℤ) + (((k - W.t).toNat : ℕ) : ℤ) = k by omega] at this
  · have := hωb (k - W.t) (by omega)
    rw [show (W.t : ℤ) + (k - W.t) = k by ring] at this
    have hBcast : ((B : ℕ) : ℝ) = (n : ℝ) - 2 * W.t - 1 := by
      have h1 : B + 2 * W.t + 1 = n := by omega
      have h2 : ((B + 2 * W.t + 1 : ℕ) : ℝ) = n := by exact_mod_cast h1
      push_cast at h2; linarith
    convert this using 4
    rw [hBcast]; push_cast; ring

end FilterData

/-- The threshold on `Λ` used in Proposition `prop:filtered-defect-heights`. -/
noncomputable def hgtΛ0 : ℝ :=
  max 1 (max ((hgtCK + 1) / (2 * cOne)) (max (2 * (5 * standingConsts.CT / cOne +
    256 * hgtCK * cOne)) (max ((6 * hgtCK + 32) / (16 * cOne ^ 2))
      (max ((4 * CDeg + 1) / cOne) ((3 * hgtCK + 1) / (32 * cOne ^ 2))))))

theorem cOne_pos : 0 < cOne := by unfold cOne; positivity

theorem cEta_pos : 0 < cEta := by
  unfold cEta; have := cOne_pos; positivity

theorem hgtCK_pos : 0 < hgtCK := by
  unfold hgtCK; have := standingConsts.CT_pos; have := cOne_pos; have := cEta_pos; positivity

/-- Pure arithmetic: `T/η ≤ C_K M ℓ/(Λ w)`. -/
theorem heights_arith_K {T η M ℓ Λ w u CT : ℝ} (hM : 0 < M) (hℓ : 0 < ℓ) (hΛ : 0 < Λ)
    (hw : 0 < w) (hu : u = w * (cOne * M ^ 2 * (Λ * ℓ))) (hT0 : 0 ≤ T)
    (hT : T ≤ CT * M ^ 2 * ℓ ^ 2 / u) (hη : cEta / M ≤ η) (hCT : CT = standingConsts.CT) :
    T / η ≤ hgtCK * M * ℓ / (Λ * w) := by
  have hc1 := cOne_pos
  have hcη := cEta_pos
  have hηpos : 0 < η := lt_of_lt_of_le (by positivity) hη
  have hη' : cEta ≤ η * M := by rw [div_le_iff₀ hM] at hη; linarith
  have hupos : 0 < u := by rw [hu]; positivity
  have h1 : T / η ≤ T * M / cEta := by
    rw [div_le_div_iff₀ hηpos hcη]
    nlinarith [mul_le_mul_of_nonneg_left hη' hT0]
  refine h1.trans ?_
  have h2 : T * M / cEta ≤ CT * M ^ 2 * ℓ ^ 2 / u * M / cEta := by gcongr
  refine h2.trans (le_of_eq ?_)
  rw [hu, hgtCK, ← hCT]; field_simp

/-- Pure arithmetic: `K + 1 < u`. -/
theorem heights_arith_Ku {K M ℓ Λ w u : ℝ} (hM : 2 ≤ M) (hℓ : 1 < ℓ) (hΛ : 1 ≤ Λ) (hw : 1 ≤ w)
    (hu : u = w * (cOne * M ^ 2 * (Λ * ℓ))) (hK : K ≤ hgtCK * M * ℓ / (Λ * w))
    (hΛa : (hgtCK + 1) / (2 * cOne) ≤ Λ) : K + 1 < u := by
  have hc1 := cOne_pos
  have hCK := hgtCK_pos
  have hKle : K ≤ hgtCK * M * ℓ := by
    refine hK.trans (div_le_self (by positivity) (by nlinarith))
  have h2 : (hgtCK + 1) / 2 ≤ cOne * Λ := by
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * cOne)).mp hΛa
    nlinarith
  have h1 : u ≥ cOne * Λ * M * (M * ℓ) := by
    rw [hu]
    have : cOne * M ^ 2 * (Λ * ℓ) ≥ 0 := by positivity
    nlinarith
  have h3 : (hgtCK + 1) * (M * ℓ) ≤ u := by
    have : (hgtCK + 1) * (M * ℓ) ≤ cOne * Λ * M * (M * ℓ) := by
      have hMℓ : 0 ≤ M * ℓ := by positivity
      have h4 : hgtCK + 1 ≤ cOne * Λ * M := by nlinarith
      exact mul_le_mul_of_nonneg_right h4 hMℓ
    linarith
  nlinarith

/-- Pure arithmetic: `5T + 2σK ≤ ℓ/2`. -/
theorem heights_arith_drift {T K M ℓ Λ w u n σ CT : ℝ} (hM : 2 ≤ M) (hℓ : 1 < ℓ) (hΛ : 1 ≤ Λ)
    (hw : 1 ≤ w) (hn : M ^ 3 * (Λ * ℓ) ≤ n) (hu : u = w * (cOne * M ^ 2 * (Λ * ℓ)))
    (hσ : σ = 128 * u / n) (hT : T ≤ CT * M ^ 2 * ℓ ^ 2 / u)
    (hK : K ≤ hgtCK * M * ℓ / (Λ * w)) (hCT : CT = standingConsts.CT)
    (hΛb : 2 * (5 * standingConsts.CT / cOne + 256 * hgtCK * cOne) ≤ Λ) :
    5 * T + 2 * σ * K ≤ ℓ / 2 := by
  have hc1 := cOne_pos
  have hCK := hgtCK_pos
  have hCTp : 0 < CT := by rw [hCT]; exact standingConsts.CT_pos
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hupos : 0 < u := by rw [hu]; positivity
  have hT1 : T ≤ CT * ℓ / (cOne * Λ) := by
    have e : CT * M ^ 2 * ℓ ^ 2 / u = CT * ℓ / (w * cOne * Λ) := by rw [hu]; field_simp
    rw [e] at hT
    refine hT.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ (w - 1) * (CT * ℓ * (cOne * Λ)) := mul_nonneg (by linarith) (by positivity)
    nlinarith
  have hσK : σ * K ≤ 128 * hgtCK * cOne * ℓ / Λ := by
    have hσ0 : 0 ≤ σ := by rw [hσ]; positivity
    calc σ * K ≤ σ * (hgtCK * M * ℓ / (Λ * w)) := mul_le_mul_of_nonneg_left hK hσ0
      _ = 128 * hgtCK * cOne * (M ^ 3 * (Λ * ℓ)) * ℓ / (n * Λ) := by
          rw [hσ, hu]; field_simp
      _ ≤ 128 * hgtCK * cOne * n * ℓ / (n * Λ) := by gcongr
      _ = _ := by field_simp
  have h1 : 5 * (CT * ℓ / (cOne * Λ)) + 2 * (128 * hgtCK * cOne * ℓ / Λ) =
      (5 * CT / cOne + 256 * hgtCK * cOne) * ℓ / Λ := by field_simp; ring
  have h2 : (5 * CT / cOne + 256 * hgtCK * cOne) * ℓ / Λ ≤ ℓ / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num), ← hCT] at *
    rw [← hCT] at hΛb
    nlinarith
  nlinarith

theorem sqrt_le_self_add_one {x : ℝ} (hx : 0 ≤ x) : Real.sqrt x ≤ x + 1 := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith

theorem heights_Q1 {ℓ L V σ K : ℝ} {B : ℕ} (hℓ1 : 1 < ℓ) (hLℓ : cOne * ℓ / 4 ≤ L)
    (hB : (2 * B + 1 : ℝ) ≤ 2 * Real.exp ℓ) (hV : V ≤ Real.exp (hgtC1 * L))
    (hσ1 : σ ≤ 1) (hK : K ≤ hgtCK * L) {k : ℕ} (hkK : (k : ℝ) = K) :
    2 * V * Real.sqrt (2 * B) * 4 ^ k * Real.exp (σ / 2) ≤ Real.exp (hgtC2 * L) := by
  have hc1 := cOne_pos
  have hL1 : 1 ≤ 4 / cOne * L := by rw [div_mul_eq_mul_div, le_div_iff₀ hc1]; nlinarith
  have hℓL : ℓ ≤ 4 / cOne * L := by rw [div_mul_eq_mul_div, le_div_iff₀ hc1]; linarith
  have hsq : Real.sqrt (2 * B) ≤ 2 * Real.exp ℓ :=
    (sqrt_le_self_add_one (by positivity)).trans hB
  have h4 : (4 : ℝ) ^ k ≤ Real.exp (2 * K) := by
    have he : (4 : ℝ) ≤ Real.exp 2 := by
      have := Real.quadratic_le_exp_of_nonneg (x := 2) (by norm_num); linarith
    rw [← hkK, show (2 * (k : ℝ)) = k * 2 by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) he k
  have hσe : Real.exp (σ / 2) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
  calc 2 * V * Real.sqrt (2 * B) * 4 ^ k * Real.exp (σ / 2) ≤
      2 * Real.exp (hgtC1 * L) * (2 * Real.exp ℓ) * Real.exp (2 * K) * Real.exp 1 := by
        gcongr
    _ = Real.exp (Real.log 4 + hgtC1 * L + ℓ + 2 * K + 1) := by
        simp only [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 4)]; ring
    _ ≤ Real.exp (hgtC2 * L) := by
        apply Real.exp_le_exp.mpr
        have hlog4 : Real.log 4 < 2 := by
          rw [Real.log_lt_iff_lt_exp (by norm_num)]
          have := Real.quadratic_le_exp_of_nonneg (x := 2) (by norm_num); linarith
        unfold hgtC2
        have e : (hgtC1 + 16 / cOne + 2 * hgtCK) * L =
            hgtC1 * L + 4 * (4 / cOne * L) + 2 * (hgtCK * L) := by ring
        rw [e]
        linarith

/-- Pure arithmetic: the condition `16^K e^{-σB} ≤ 1/2` of
Proposition `prop:boundary-mode-separation` with `B = u - 1`. -/
theorem heights_arith_h3 {K : ℕ} {M ℓ Λ w u n σ Sg κ : ℝ} (hM : 2 ≤ M) (hℓ : 1 < ℓ)
    (hw : 1 ≤ w) (hσ : σ = 128 * u / n) (hn : 0 < n) (hκ : κ = u / n) (hκ1 : κ ≤ 1 / 128)
    (hSg : Sg = u ^ 2 / n) (hSlo : cOne ^ 2 / 4 * w ^ 2 * (Λ * ℓ * M) ≤ Sg)
    (hK : (K : ℝ) ≤ hgtCK * (M * ℓ)) (hΛa : (3 * hgtCK + 1) / (32 * cOne ^ 2) ≤ Λ) :
    (16 : ℝ) ^ K * Real.exp (-σ * (u - 1)) ≤ 1 / 2 := by
  have hc1 := cOne_pos
  have hCK := hgtCK_pos
  have hK0 := Nat.cast_nonneg (α := ℝ) K
  have h16 : (16 : ℝ) ^ K ≤ Real.exp (3 * K) := by
    have he : (16 : ℝ) ≤ Real.exp 3 := by
      have he1 : (2.7 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
      have h3 : (2.7 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) he1 3
      rw [show Real.exp 1 ^ 3 = Real.exp 3 by rw [← Real.exp_nat_mul]; norm_num] at h3
      linarith
    rw [show (3 * (K : ℝ)) = K * 3 by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) he K
  have hσu : σ * (u - 1) = 128 * Sg - 128 * κ := by rw [hσ, hSg, hκ]; field_simp
  have h1 : 3 * (K : ℝ) + 2 ≤ 128 * Sg := by
    have h2 : (3 * hgtCK + 1) * (M * ℓ) ≤ 32 * cOne ^ 2 * Λ * (M * ℓ) := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 32 * cOne ^ 2)).mp hΛa
      have hMℓ : 0 ≤ M * ℓ := by positivity
      nlinarith
    have h3 : 32 * cOne ^ 2 * Λ * (M * ℓ) ≤ 128 * (cOne ^ 2 / 4 * w ^ 2 * (Λ * ℓ * M)) := by
      have : 1 ≤ w ^ 2 := by nlinarith
      have hΛ0 : 0 ≤ Λ := by
        have : 0 ≤ (3 * hgtCK + 1) / (32 * cOne ^ 2) := by positivity
        linarith
      have h5 : 0 ≤ cOne ^ 2 * Λ * (M * ℓ) := by positivity
      nlinarith
    have hMℓ2 : 2 ≤ M * ℓ := by nlinarith
    nlinarith
  calc (16 : ℝ) ^ K * Real.exp (-σ * (u - 1)) ≤ Real.exp (3 * K) * Real.exp (-σ * (u - 1)) := by
        gcongr
    _ = Real.exp (3 * K - σ * (u - 1)) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by rw [hσu]; linarith)
    _ ≤ 1 / 2 := by
        rw [Real.exp_neg, one_div]
        apply inv_anti₀ (by norm_num)
        have := Real.add_one_le_exp (1 : ℝ); linarith

theorem aux_wM {u n w M Λ ℓ : ℝ} (hc : 0 < cOne) (hM : 0 < M) (hΛℓ : 0 < Λ * ℓ) (hun : u ≤ n)
    (hn : n ≤ 4 * M ^ 3 * (Λ * ℓ)) (hu : u = w * (cOne * M ^ 2 * (Λ * ℓ))) :
    w ≤ 4 * M / cOne := by
  rw [le_div_iff₀ hc]
  have h3 : 0 < M ^ 2 * (Λ * ℓ) := by positivity
  have h4 : w * cOne * (M ^ 2 * (Λ * ℓ)) ≤ 4 * M * (M ^ 2 * (Λ * ℓ)) := by
    have : w * (cOne * M ^ 2 * (Λ * ℓ)) ≤ 4 * M ^ 3 * (Λ * ℓ) := by rw [← hu]; linarith
    nlinarith
  exact le_of_mul_le_mul_right h4 h3

theorem aux_Lℓ {w M ℓ : ℝ} (hc : 0 < cOne) (hw : 0 < w) (hℓ : 0 < ℓ)
    (hwM : w ≤ 4 * M / cOne) : cOne * ℓ / 4 ≤ M * ℓ / w := by
  rw [le_div_iff₀ hc] at hwM
  rw [le_div_iff₀ hw]
  nlinarith

theorem aux_Mn {M Λ ℓ n : ℝ} (hM : 2 ≤ M) (hΛ : 1 ≤ Λ) (hℓ : 1 < ℓ) (hn : M ^ 3 * (Λ * ℓ) ≤ n) :
    M ≤ n := by
  have h4 : (4 : ℝ) ≤ M ^ 2 := by nlinarith
  have hΛℓ : 1 ≤ Λ * ℓ := by nlinarith
  have h1 : 1 ≤ M ^ 2 * (Λ * ℓ) := by nlinarith [mul_le_mul h4 hΛℓ (by norm_num) (by positivity)]
  have h2 : M ≤ M ^ 3 * (Λ * ℓ) := by nlinarith
  linarith

theorem aux_σh {hA σ κ M ℓ w u n : ℝ} (hc : 0 < cOne) (hM : 0 < M) (hℓ : 0 < ℓ) (hw : 0 < w)
    (hu : 0 < u) (hn : 0 < n) (hσu : σ = 128 * u / n) (hκu : κ = u / n)
    (hκlo : cOne * w / (4 * M) ≤ κ) (hhAC : hA ≤ standingConsts.Ch * ℓ) (hh1 : 1 ≤ hA) :
    64 * hA / σ ≤ 2 * standingConsts.Ch / cOne * (M * ℓ / w) := by
  have hκ0 : 0 < κ := by rw [hκu]; positivity
  have e : 64 * hA / σ = hA / (2 * κ) := by rw [hσu, hκu]; field_simp; ring
  rw [e, div_le_iff₀ (by positivity)]
  have h1 : cOne * w ≤ κ * (4 * M) := by rw [div_le_iff₀ (by positivity)] at hκlo; exact hκlo
  have hL' : 2 * standingConsts.Ch / cOne * (M * ℓ / w) * (2 * κ) =
      standingConsts.Ch * ℓ * (4 * M * κ) / (cOne * w) := by field_simp; ring
  rw [hL', le_div_iff₀ (by positivity)]
  have hCh := standingConsts.Ch_pos
  nlinarith [mul_le_mul hhAC h1 (by positivity) (by positivity)]

theorem filtered_defect_heights_prime__sol : HeightsHold hgtCK hgtCE := by
  have hc1 := cOne_pos
  have hcη := cEta_pos
  have hCK := hgtCK_pos
  have hCD := one_le_CDeg
  have hCh := standingConsts.Ch_pos
  have hCTp := standingConsts.CT_pos
  unfold HeightsHold
  filter_upwards [agreement_parameter_ranges, standingBoundsHold, exists_shortAnnihilator,
    eventually_ge_atTop hgtΛ0] with Λs hapr hstb hsa hΛs
  have hΛs1 : 1 ≤ Λs := (le_max_left _ _).trans hΛs
  filter_upwards [hapr, hstb, hsa, eventually_scale_comparison hΛs1] with n hapr hstb hsa hsc
  intro S C W η hadm F
  obtain ⟨hM2n, hn1, hn2, hΛlo, -, hr⟩ := hsc
  obtain ⟨A⟩ := hsa S C
  obtain ⟨hw1, hSlo, -, hκlo, -⟩ := hapr S C W
  obtain ⟨⟨hdle, hdAlt, -, -, -, hhA⟩, ⟨hTb, -⟩, -, -⟩ := hstb S C W A
  have hu : W.u = n - 2 * W.t := rfl
  have h2t := W.two_t_lt
  have hR : scaleR Λs n = scaleLam Λs n * ellOf n := by
    rw [show scaleLam Λs n = scaleR Λs n / ellOf n from rfl]
    have : ellOf n ≠ 0 := by linarith [ellOf_gt_one n]
    field_simp
  have hM2 : (2 : ℝ) ≤ (scaleM Λs n : ℝ) := by exact_mod_cast hM2n
  set M : ℝ := (scaleM Λs n : ℝ) with hMdef
  set ℓ := ellOf n with hℓdef
  set Λ := scaleLam Λs n with hΛdef
  set w := W.w with hwdef
  set κ := W.kappa with hκdef
  set σ := W.sigma with hσdef
  set Sg := W.bigS with hSgdef
  set T := totalDrift C.Pc with hTdef
  set dA := A.A.natDegree with hdAdef
  set hA := intHeight A.A with hhAdef
  have hℓ1 : 1 < ℓ := ellOf_gt_one n
  have hΛ1 : 1 ≤ Λ := hΛs1.trans hΛlo
  have hΛ0 : hgtΛ0 ≤ Λ := hΛs.trans hΛlo
  have hΛa : (hgtCK + 1) / (2 * cOne) ≤ Λ :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hΛ0
  have hΛb : 2 * (5 * standingConsts.CT / cOne + 256 * hgtCK * cOne) ≤ Λ :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hΛ0
  have hΛc : (6 * hgtCK + 32) / (16 * cOne ^ 2) ≤ Λ :=
    ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans hΛ0
  have hΛd : (4 * CDeg + 1) / cOne ≤ Λ :=
    (((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans hΛ0
  have hΛe : (3 * hgtCK + 1) / (32 * cOne ^ 2) ≤ Λ :=
    (((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans hΛ0
  have hn1' : M ^ 3 * (Λ * ℓ) ≤ n := by rw [← hR]; exact hn1
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn1'
  have hu0 : uZero Λs n = cOne * M ^ 2 * (Λ * ℓ) := by rw [uZero, hR]
  have hu0p : 0 < uZero Λs n := by rw [hu0]; positivity
  have huw : (W.u : ℝ) = w * (cOne * M ^ 2 * (Λ * ℓ)) := by
    rw [← hu0, hwdef, WorkingBlock.w]; field_simp
  have hupos : (0 : ℝ) < W.u := by rw [huw]; positivity
  have hκu : κ = W.u / n := rfl
  have hσu : σ = 128 * W.u / n := by rw [hσdef, WorkingBlock.sigma, ← hκdef, hκu]; ring
  have hSgu : Sg = (W.u : ℝ) ^ 2 / n := rfl
  have hκ0 : 0 < κ := by rw [hκu]; positivity
  have hκ1 : κ ≤ 1 / 128 := by
    rw [hκu, div_le_iff₀ hn0]; have := F.u_le; linarith
  have hσ0 : 0 < σ := F.sigma_pos
  have hσ1 : σ ≤ 1 := F.sigma_le_one
  have hr' : (deficitScale Λs n : ℝ) = Λ * ℓ * M := hr
  have hSlo' : cOne ^ 2 / 4 * w ^ 2 * (Λ * ℓ * M) ≤ Sg := by rw [← hr']; exact hSlo
  have hη : cEta / M ≤ η := hadm.1
  have hηκ : η ≤ κ / 8 := hadm.2
  have hη0 : 0 < η := F.eta_pos
  have hησ : η ≤ σ / 32 := by
    rw [hσdef, WorkingBlock.sigma, ← hκdef]; linarith
  -- (a)
  have hK2 : T / η ≤ hgtCK * M * ℓ / (Λ * w) :=
    heights_arith_K (by linarith) (by linarith) (by linarith) (by linarith) huw
      (totalDrift_nonneg _) hTb hη rfl
  have hKle : (F.K : ℝ) ≤ hgtCK * M * ℓ / (Λ * w) := F.K_le.trans hK2
  set L := M * ℓ / w with hLdef
  have hLpos : 0 < L := by positivity
  have hKL : (F.K : ℝ) ≤ hgtCK * L :=
    calc (F.K : ℝ) ≤ hgtCK * M * ℓ / (Λ * w) := hKle
      _ ≤ hgtCK * M * ℓ / w :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (le_mul_of_one_le_left (by linarith) hΛ1)
      _ = hgtCK * L := by rw [hLdef]; ring
  have hKMℓ : (F.K : ℝ) ≤ hgtCK * (M * ℓ) := by
    refine hKL.trans (mul_le_mul_of_nonneg_left ?_ hCK.le)
    rw [hLdef]; exact div_le_self (by positivity) hw1
  have hKu : F.K + 1 < W.u := by
    have := heights_arith_Ku hM2 hℓ1 hΛ1 hw1 huw hKle hΛa
    exact_mod_cast this
  have hdrift := heights_arith_drift hM2 hℓ1 hΛ1 hw1 hn1' huw hσu hTb hKle rfl hΛb
  have hX : ∀ k : ℕ, k ≤ n → ‖F.X k‖ ≤ Real.exp ℓ := by
    intro k _
    have hsq : Real.sqrt (n + 1) ≤ Real.exp (ℓ / 2) := by
      have : (n : ℝ) + 1 ≤ Real.exp (ℓ / 2) ^ 2 := by
        rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (ℓ / 2) = ℓ by push_cast; ring, hℓdef,
          ellOf, Real.exp_log (by positivity)]
        linarith
      calc Real.sqrt (n + 1) ≤ Real.sqrt (Real.exp (ℓ / 2) ^ 2) := Real.sqrt_le_sqrt this
        _ = _ := Real.sqrt_sq (Real.exp_pos _).le
    calc ‖F.X k‖ ≤ Real.sqrt (n + 1) * Real.exp (5 * T + 2 * σ * F.K) := F.norm_X_le k
      _ ≤ Real.exp (ℓ / 2) * Real.exp (ℓ / 2) := by gcongr
      _ = Real.exp ℓ := by rw [← Real.exp_add]; ring_nf
  -- the separation conditions
  set B := W.u - 1 with hBdef
  have hBn : B ≤ n := by omega
  set N := separationN F.K B (Real.exp ℓ) σ with hNdef
  have hσN : σ * N ≤ 6 * F.K + 32 * ℓ + σ := sigma_separationN_le hσ0 hBn
  have hdA2 : (dA : ℝ) ≤ 2 * CDeg * M ^ 2 * ℓ := by
    have h1 : (dA : ℝ) < 2 * C.d := by exact_mod_cast hdAlt
    linarith [hdle]
  have h₂' := heights_arith_N (N := (N : ℝ)) (dA := (dA : ℝ)) hM2 hℓ1 hΛ1 hw1 hσN hσu hn0 hSgu
    hSlo' hKMℓ hdA2 huw hΛc hΛd
  have hdA1 := FilterData.one_le_natDegree_A A
  have h₂ : N + dA ≤ B := by
    have h' : N + dA + 1 ≤ W.u := by exact_mod_cast h₂'
    omega
  have hBcast : ((B : ℕ) : ℝ) = (W.u : ℝ) - 1 := by
    rw [hBdef, Nat.cast_sub (by omega)]; simp
  have h₃ : 16 ^ F.K * Real.exp (-σ * ((B : ℕ) : ℝ)) ≤ 1 / 2 := by
    rw [hBcast]; exact heights_arith_h3 hM2 hℓ1 hw1 hσu hn0 hκu hκ1 hSgu hSlo' hKMℓ hΛe
  obtain ⟨ω, hωD, hXvω, he, hvb, hωb⟩ := F.separation_applied A hKu hX hησ h₂ h₃
  -- the bounds on `V`
  set V := separationV (Real.exp ℓ) hA dA N σ with hVdef
  have hV0 : 0 ≤ V := by rw [hVdef, separationV]; positivity
  have hhAC : hA ≤ standingConsts.Ch * ℓ := hhA
  have hh1 : 1 ≤ hA := le_max_left _ _
  have hun' : (W.u : ℝ) ≤ n := by exact_mod_cast (show W.u ≤ n by omega)
  have hn2' : (n : ℝ) ≤ 4 * M ^ 3 * (Λ * ℓ) := by rw [← hR]; exact hn2
  have hwM : w ≤ 4 * M / cOne := aux_wM hc1 (by linarith) (by positivity) hun' hn2' huw
  have hLℓ : cOne * ℓ / 4 ≤ L :=
    aux_Lℓ hc1 (by linarith) (by linarith) hwM
  have hMn : M ≤ n := aux_Mn hM2 hΛ1 hℓ1 hn1'
  have hMℓe : M ≤ Real.exp ℓ := by rw [hℓdef, ellOf, Real.exp_log (by positivity)]; linarith
  have hNe : (N : ℝ) + 2 ≤ Real.exp ℓ := by
    have h1 : N + 2 ≤ n := by omega
    have h2 : ((N + 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast h1
    rw [hℓdef, ellOf, Real.exp_log (by positivity)]; push_cast at h2; linarith
  have hσh : 64 * hA / σ ≤ 2 * standingConsts.Ch / cOne * L :=
    aux_σh hc1 (by linarith) (by linarith) (by linarith) hupos hn0 hσu hκu hκlo hhAC hh1
  have hV := heights_V_bound hℓ1 hMℓe hM2 hLℓ hdA1 hdA2 hNe hhAC hσ1 hσN hσh
    (Nat.cast_nonneg _) hKL
  have hQ1 := heights_Q1 (B := B) hℓ1 hLℓ (by
    have : ((B : ℕ) : ℝ) ≤ n := by exact_mod_cast hBn
    rw [hℓdef, ellOf, Real.exp_log (by positivity)]; linarith) hV hσ1 hKL (k := F.K) rfl
  have hQ2 := heights_Q2 (dA := dA) hℓ1 hMℓe hM2 hLℓ hLdef hw1 hV hdA2 hκlo (by linarith) hhAC
  have hσκ : σ = 128 * κ := by rw [hσdef, WorkingBlock.sigma]
  have hdAu : dA ≤ W.u := by omega
  exact heights_parts F A hw1 hκ0 hκ1 hσκ hκu hSgu hupos hLpos hη0 hη hηκ hM2 hℓ1
    hX hωD hXvω he hvb hωb hV0 hV hQ1 hQ2 hdAu hdA1 hdA2 hhAC hMℓe (by omega) hu h2t hK2 hKu
    F.K_le

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.filtered_defect_heights_prime__sol := @SymBoolFunc.filtered_defect_heights_prime__sol
