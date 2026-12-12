-- Prove2me | solution 1 for SymBoolFunc.heights_parts
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:52:53.075668+00:00
-- url     : https://prove2.me/submissions/8c1f7043-d3f7-4a2d-a06f-8020e93902e9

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
import Theorems.hex_b1.hex_40.Thm_SymBoolFunc_envelope_bound
import Theorems.hex_27.hex_f3.Thm_SymBoolFunc_heights_Q3
import Theorems.hex_fb.hex_ec.Thm_SymBoolFunc_heights_part_d
import Theorems.hex_a2.hex_43.Thm_SymBoolFunc_predEnvelope_le_kappa
import Theorems.hex_db.hex_7d.Thm_SymBoolFunc_twoSidedHankel_det_ne_zero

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

open Filter Polynomial Finset

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n}

theorem CentralData.minimal_complex (C : CentralData S) : IsMinimalPolynomial C.yc C.Pc := by
  have := C.minimal.map (algebraMap ℚ ℂ)
  have h1 : C.yc = fun k ↦ algebraMap ℚ ℂ (C.y k) := by
    funext k; simp [CentralData.yc]
  rw [h1]; exact this

theorem one_le_CDeg : 1 ≤ CDeg := by
  unfold CDeg centralDegreeConstant
  have : 0 ≤ 224 / Real.exp (-(3 / 2 : ℝ)) ^ 2 := by positivity
  linarith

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

include F in
theorem sigma_pos : 0 < W.sigma := by linarith [F.eta_pos, F.eta_le]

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

end FilterData

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset
open scoped ComplexConjugate

theorem predEnvelope_mono {V a h η : ℝ} (hV : 0 ≤ V) (ha : 0 ≤ a) (hh : 0 ≤ h) (hη : 0 ≤ η)
    {b b' : ℕ} (hbb : b ≤ b') : predEnvelope V a h η b ≤ predEnvelope V a h η b' := by
  have hb : (b : ℝ) ≤ b' := by exact_mod_cast hbb
  unfold predEnvelope
  gcongr

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Finset

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S}

namespace FilterData

variable {W : WorkingBlock C} {η : ℝ} (F : FilterData C W η)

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

omit F in
theorem one_le_natDegree_A (A : ShortAnnihilator C) : 1 ≤ A.A.natDegree := by
  have hAc0 : A.Ac ≠ 0 := by
    intro h; have := A.one_le_norm_eval_zero; rw [h] at this; simp at this; linarith
  have h1 := natDegree_le_of_dvd A.dvd_complex hAc0
  rw [C.natDegree_Pc, A.natDegree_Ac] at h1
  have := C.degree_pos; unfold CentralData.d at h1; omega

/-- The retained recurrence is bounded everywhere by the prediction envelope of its distance from
the block `t, …, n - t - 1`, on which it is bounded by `V`. -/
theorem v_envelope (A : ShortAnnihilator C) {V : ℝ} (hV : 0 ≤ V)
    (hblock : ∀ k : ℤ, (W.t : ℤ) ≤ k → k ≤ (n : ℤ) - W.t - 1 → ‖F.v k‖ ≤ V)
    (hdA : A.A.natDegree ≤ W.u) (m : ℤ) :
    ‖F.v m‖ ≤ predEnvelope V A.A.natDegree (intHeight A.A) η (blockDist W.u (m - W.t + 1)) := by
  have hu : W.u = n - 2 * W.t := rfl
  have h2t := W.two_t_lt
  have hPP : F.Pret ∣ C.Pc :=
    ⟨rootCompl C.Pc F.retained, monic_eq_rootPart_mul_rootCompl C.Pc_monic F.retained⟩
  have hPA : F.Pret ∣ A.A.map (Int.castRingHom ℂ) := dvd_trans hPP A.dvd_complex
  have hy : TwoSidedPolynomialRecurrence (fun j ↦ F.v ((W.t : ℤ) - 1 + j)) F.Pret := by
    have := F.v_minimal.2.1.shift (-((W.t : ℤ) - 1))
    convert this using 2 with j
    ring_nf
  have key := envelope_bound F.v_minimal.1 hy F.eta_pos.le F.Pret_roots A.A hPA
    (one_le_natDegree_A A) A.coeff_zero_ne hdA hV (fun k hk1 hku ↦ by
      apply hblock <;> omega) (m - W.t + 1)
  simpa using key

end FilterData

/-- `∑_{m ≥ 0} (m+1) e^{-τ m} ≤ 4/τ²` for `0 < τ ≤ 1`. -/
theorem tsum_succ_mul_exp_le {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    Summable (fun m : ℕ ↦ ((m : ℝ) + 1) * Real.exp (-τ) ^ m) ∧
      ∑' m : ℕ, ((m : ℝ) + 1) * Real.exp (-τ) ^ m ≤ 4 / τ ^ 2 := by
  set r := Real.exp (-τ) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith) |>.trans_le' le_rfl
  have hnr : ‖r‖ < 1 := by rw [Real.norm_of_nonneg hr0]; exact hr1
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hnr
  have h2 := hasSum_geometric_of_lt_one hr0 hr1
  have hs := h1.add h2
  have e : (fun m : ℕ ↦ (m : ℝ) * r ^ m + r ^ m) = fun m : ℕ ↦ ((m : ℝ) + 1) * r ^ m := by
    funext m; ring
  rw [e] at hs
  refine ⟨hs.summable, ?_⟩
  rw [hs.tsum_eq]
  have hsub : τ / 2 ≤ 1 - r := by
    have h1 := Real.add_one_le_exp τ
    have h2 : r * Real.exp τ = 1 := by rw [hr, ← Real.exp_add]; simp
    nlinarith [Real.exp_pos τ]
  have e2 : r / (1 - r) ^ 2 + (1 - r)⁻¹ = 1 / (1 - r) ^ 2 := by
    field_simp; ring
  rw [e2, div_le_div_iff₀ (by nlinarith) (by positivity)]
  nlinarith

theorem cOne_pos : 0 < cOne := by unfold cOne; positivity

theorem cEta_pos : 0 < cEta := by
  unfold cEta; have := cOne_pos; positivity

theorem hgtCK_pos : 0 < hgtCK := by
  unfold hgtCK; have := standingConsts.CT_pos; have := cOne_pos; have := cEta_pos; positivity

theorem hgtC1_ge : 40 / cOne ≤ hgtC1 := by
  have hc1 := cOne_pos
  have h1 : 0 ≤ Real.log (4 * CDeg) := Real.log_nonneg (by have := one_le_CDeg; linarith)
  have h2 := standingConsts.Ch_pos
  have h3 := hgtCK_pos
  unfold hgtC1
  have : (Real.log (4 * CDeg) + 10 + standingConsts.Ch) * (4 / cOne) ≥ 10 * (4 / cOne) := by
    gcongr; linarith
  have h4 : 0 ≤ 2 * standingConsts.Ch / cOne := by positivity
  linarith [show 10 * (4 / cOne) = 40 / cOne by ring]

theorem cEta_le : cEta ≤ 1 / 400 := by
  unfold cEta; have := min_le_left 1 cOne; linarith

/-- The envelope at rate `3τ/4`, for `η ≤ τ/4`. -/
theorem predEnvelope_le_tau {V a h η τ : ℝ} (hV : 0 ≤ V) (ha : 0 ≤ a) (hh : 0 < h)
    (hτ : 0 < τ) (hητ : η ≤ τ / 4) (b : ℕ) :
    predEnvelope V a h η b ≤
      V * Real.sqrt a * Real.exp (h + 4 * h / τ) * ((b : ℝ) + 1) * Real.exp (3 * τ / 4 * b) := by
  unfold predEnvelope
  have hb0 := Nat.cast_nonneg (α := ℝ) b
  have hsq : Real.sqrt (a * (b + 1)) ≤ Real.sqrt a * (b + 1) := by
    rw [Real.sqrt_mul ha]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have hamgm : 2 * Real.sqrt (2 * h * b) ≤ τ * b / 2 + 4 * h / τ := by
    have h1 : (2 * Real.sqrt (2 * h * b)) ^ 2 = 8 * h * b := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have h2 : 8 * h * b ≤ (τ * b / 2 + 4 * h / τ) ^ 2 := by
      have e : 4 * (τ * b / 2) * (4 * h / τ) = 8 * h * b := by field_simp; ring
      nlinarith [sq_nonneg (τ * b / 2 - 4 * h / τ)]
    rw [← h1] at h2
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp h2
  have hexp : Real.exp (h + η * b + 2 * Real.sqrt (2 * h * b)) ≤
      Real.exp (h + 4 * h / τ) * Real.exp (3 * τ / 4 * b) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
    have : η * b ≤ τ / 4 * b := mul_le_mul_of_nonneg_right hητ hb0
    nlinarith
  calc V * Real.sqrt (a * (b + 1)) * Real.exp (h + η * b + 2 * Real.sqrt (2 * h * b)) ≤
      V * (Real.sqrt a * (b + 1)) * (Real.exp (h + 4 * h / τ) * Real.exp (3 * τ / 4 * b)) := by
        gcongr
    _ = _ := by ring

/-- The bound on the outer generating series of part (f). -/
theorem gfOuter_bound {v : ℤ → ℂ} {n : ℕ} {τ Q : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hQ : 0 ≤ Q)
    {z : ℂ} (hz : ‖z‖ = Real.exp (2 * τ))
    (hv : ∀ j : ℕ, ‖v ((n / 2 : ℕ) - (j + 1 : ℕ))‖ ≤
      Q * (((j + 1 : ℕ) : ℝ) + 1) * Real.exp (3 * τ / 4 * ((j + 1 : ℕ) : ℝ))) :
    Summable (fun j : ℕ ↦ v ((n / 2 : ℕ) - (j + 1 : ℕ)) * z⁻¹ ^ (j + 1)) ∧
      ‖gfOuter v n z‖ ≤ Q * (4 / τ ^ 2) := by
  obtain ⟨hgs, hgle⟩ := tsum_succ_mul_exp_le hτ hτ1
  set r := Real.exp (-τ) with hr
  set g : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1) * r ^ m with hg
  have hzinv : ‖z⁻¹‖ = Real.exp (-(2 * τ)) := by rw [norm_inv, hz, Real.exp_neg]
  have hterm : ∀ j : ℕ, ‖v ((n / 2 : ℕ) - (j + 1 : ℕ)) * z⁻¹ ^ (j + 1)‖ ≤ Q * g (j + 1) := by
    intro j
    rw [norm_mul, norm_pow, hzinv]
    have hm := Nat.cast_nonneg (α := ℝ) (j + 1)
    calc ‖v ((n / 2 : ℕ) - (j + 1 : ℕ))‖ * Real.exp (-(2 * τ)) ^ (j + 1) ≤
        Q * (((j + 1 : ℕ) : ℝ) + 1) * Real.exp (3 * τ / 4 * ((j + 1 : ℕ) : ℝ)) *
          Real.exp (-(2 * τ)) ^ (j + 1) := by gcongr; exact hv j
      _ ≤ Q * g (j + 1) := by
          rw [hg]; simp only
          rw [hr, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
          rw [mul_assoc, mul_assoc]
          apply mul_le_mul_of_nonneg_left _ hQ
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          nlinarith
  have hgs1 : Summable (fun j : ℕ ↦ g (j + 1)) := (summable_nat_add_iff 1).mpr hgs
  have hsum : Summable (fun j : ℕ ↦ v ((n / 2 : ℕ) - (j + 1 : ℕ)) * z⁻¹ ^ (j + 1)) :=
    Summable.of_norm_bounded (hgs1.mul_left Q) hterm
  refine ⟨hsum, ?_⟩
  have hns : Summable (fun j : ℕ ↦ ‖v ((n / 2 : ℕ) - (j + 1 : ℕ)) * z⁻¹ ^ (j + 1)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm (hgs1.mul_left Q)
  have hg0 : ∀ m, 0 ≤ g m := fun m ↦ by rw [hg]; positivity
  rw [gfOuter, norm_neg]
  calc ‖∑' j : ℕ, v ((n / 2 : ℕ) - (j + 1 : ℕ)) * z⁻¹ ^ (j + 1)‖ ≤
      ∑' j : ℕ, ‖v ((n / 2 : ℕ) - (j + 1 : ℕ)) * z⁻¹ ^ (j + 1)‖ := norm_tsum_le_tsum_norm hns
    _ ≤ ∑' j : ℕ, Q * g (j + 1) := hns.tsum_le_tsum hterm (hgs1.mul_left Q)
    _ = Q * ∑' j : ℕ, g (j + 1) := tsum_mul_left
    _ ≤ Q * ∑' m : ℕ, g m := by
        apply mul_le_mul_of_nonneg_left _ hQ
        rw [← hgs.sum_add_tsum_nat_add 1]
        exact le_add_of_nonneg_left (sum_nonneg fun m _ ↦ hg0 m)
    _ ≤ Q * (4 / τ ^ 2) := mul_le_mul_of_nonneg_left hgle hQ

theorem heights_constants :
    0 ≤ hgtC1 ∧ hgtC1 ≤ hgtC2 ∧ hgtC2 ≤ hgtCE ∧ hgtC3 + 4 / cOne ≤ hgtCE ∧ hgtCf ≤ hgtCE := by
  have hc1 := cOne_pos
  have hcη := cEta_pos
  have hCK := hgtCK_pos
  have hCD := one_le_CDeg
  have hCh := standingConsts.Ch_pos
  -- comparison of the constants
  have hC1n : 0 ≤ hgtC1 := le_trans (by positivity) hgtC1_ge
  have hC12 : hgtC1 ≤ hgtC2 := by
    unfold hgtC2; have : 0 ≤ 16 / cOne := by positivity
    linarith
  have hlog16 : 0 ≤ Real.log (16 * CDeg / cOne + 1) := Real.log_nonneg (by
    have : 0 ≤ 16 * CDeg / cOne := by positivity
    linarith)
  have hC3n : 0 ≤ hgtC3 := by
    unfold hgtC3
    have : 0 ≤ (Real.log (16 * CDeg / cOne + 1) + 5 + standingConsts.Ch) * (4 / cOne) := by
      positivity
    have : 0 ≤ 64 * standingConsts.Ch / cOne := by positivity
    linarith
  have hlogf1 : 0 ≤ Real.log (2 * CDeg) := Real.log_nonneg (by linarith)
  have hlogf2 : 0 ≤ Real.log (1 / (4 * cEta ^ 2)) := Real.log_nonneg (by
    have := cEta_le
    rw [le_div_iff₀ (by positivity)]; nlinarith)
  have hCfn : 0 ≤ hgtCf := by
    unfold hgtCf
    have : 0 ≤ standingConsts.Ch / cEta := by positivity
    linarith
  have hC2n : 0 ≤ hgtC2 := hC1n.trans hC12
  have hCE2 : hgtC2 ≤ hgtCE := by
    unfold hgtCE; have : 0 ≤ 4 / cOne := by positivity
    linarith
  have hCE3 : hgtC3 + 4 / cOne ≤ hgtCE := by unfold hgtCE; linarith
  have hCEf : hgtCf ≤ hgtCE := by
    unfold hgtCE; have : 0 ≤ 4 / cOne := by positivity
    linarith
  exact ⟨hC1n, hC12, hCE2, hCE3, hCEf⟩

theorem heights_parts__sol {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S}
    {W : WorkingBlock C} {η : ℝ} (F : FilterData C W η) (A : ShortAnnihilator C)
    {V : ℝ} {ω : ℤ → ℂ} (hw1 : 1 ≤ W.w) (hκ0 : 0 < W.kappa) (hκ1 : W.kappa ≤ 1 / 128)
    (hσκ : W.sigma = 128 * W.kappa) (hκu : W.kappa = W.u / n)
    (hSgu : W.bigS = (W.u : ℝ) ^ 2 / n) (hupos : (0 : ℝ) < W.u)
    (hLpos : 0 < (scaleM Λs n : ℝ) * ellOf n / W.w)
    (hη0 : 0 < η) (hη : cEta / (scaleM Λs n : ℝ) ≤ η) (hηκ : η ≤ W.kappa / 8)
    (hM2 : (2 : ℝ) ≤ scaleM Λs n) (hℓ1 : 1 < ellOf n)
    (hX : ∀ k : ℕ, k ≤ n → ‖F.X k‖ ≤ Real.exp (ellOf n))
    (hωD : TwoSidedPolynomialRecurrence ω F.Df)
    (hXvω : ∀ k : ℤ, (W.t : ℤ) < k → k < (n : ℤ) - W.t → F.X k = F.v k + ω k)
    (he : F.X W.t - F.v W.t = W.e + ω W.t)
    (hvb : ∀ k : ℤ, (W.t : ℤ) ≤ k → k ≤ (n : ℤ) - W.t - 1 → ‖F.v k‖ ≤ V)
    (hωb : ∀ k : ℤ, k ≤ (n : ℤ) - W.t - 1 →
      ‖ω k‖ ≤ 2 * V * Real.sqrt (2 * ((W.u - 1 : ℕ) : ℝ)) * 4 ^ F.K *
        Real.exp (-W.sigma * (((n : ℤ) - W.t - 1 - k : ℤ) : ℝ) / 2))
    (hV0 : 0 ≤ V) (hV : V ≤ Real.exp (hgtC1 * ((scaleM Λs n : ℝ) * ellOf n / W.w)))
    (hQ1 : 2 * V * Real.sqrt (2 * ((W.u - 1 : ℕ) : ℝ)) * 4 ^ F.K * Real.exp (W.sigma / 2) ≤
      Real.exp (hgtC2 * ((scaleM Λs n : ℝ) * ellOf n / W.w)))
    (hQ2 : Real.exp (ellOf n) + V * Real.sqrt (2 * A.A.natDegree / W.kappa) *
      Real.exp (intHeight A.A + 16 * intHeight A.A / W.kappa + W.kappa / 4) *
        Real.exp (W.kappa / 2) ≤
      Real.exp ((hgtC3 + 4 / cOne) * ((scaleM Λs n : ℝ) * ellOf n / W.w)))
    (hdAu : A.A.natDegree ≤ W.u) (hdA1 : 1 ≤ A.A.natDegree)
    (hdA2 : (A.A.natDegree : ℝ) ≤ 2 * CDeg * (scaleM Λs n : ℝ) ^ 2 * ellOf n)
    (hhAC : intHeight A.A ≤ standingConsts.Ch * ellOf n)
    (hMℓe : (scaleM Λs n : ℝ) ≤ Real.exp (ellOf n)) (hun : W.u ≤ n)
    (hu : W.u = n - 2 * W.t) (h2t : 2 * W.t < n)
    (hK2 : totalDrift C.Pc / η ≤ hgtCK * scaleM Λs n * ellOf n / (scaleLam Λs n * W.w))
    (hKu : F.K + 1 < W.u) (hK1 : (F.K : ℝ) ≤ totalDrift C.Pc / η) :
    ((F.K : ℝ) ≤ totalDrift C.Pc / η ∧
      totalDrift C.Pc / η ≤ hgtCK * scaleM Λs n * ellOf n / (scaleLam Λs n * W.w) ∧
      F.K + 1 < W.u ∧ ∀ k : ℕ, k ≤ n → ‖F.X k‖ ≤ Real.exp (ellOf n)) ∧
    (∀ k : ℤ, (W.t : ℤ) ≤ k → k ≤ (n : ℤ) - W.t - 1 →
      ‖F.v k‖ ≤ Real.exp (hgtCE * scaleM Λs n * ellOf n / W.w)) ∧
    ((∀ s : ℕ, 1 ≤ s → s < W.u →
      ‖F.E ((n : ℤ) - W.t - s)‖ ≤
        Real.exp (hgtCE * scaleM Λs n * ellOf n / W.w - 64 * W.kappa * s)) ∧
     (∀ s : ℕ, s ≤ W.t →
      ‖F.E ((W.t : ℤ) - s)‖ ≤ Real.exp (hgtCE * scaleM Λs n * ellOf n / W.w + W.kappa * s / 2) ∧
      ‖F.E ((n : ℤ) - W.t + s)‖ ≤
        Real.exp (hgtCE * scaleM Λs n * ellOf n / W.w + W.kappa * s / 2))) ∧
    (∑ k ∈ range (W.t + 1), W.qt ^ (W.t - k) * ‖F.E k‖ ≤
        Real.exp (hgtCE * scaleM Λs n * ellOf n / W.w) / W.kappa ∧
      ∑ k ∈ Icc (n - W.t) n, W.qt ^ (k - (n - W.t)) * ‖F.E k‖ ≤
        Real.exp (hgtCE * scaleM Λs n * ellOf n / W.w) / W.kappa ∧
      ∑ k ∈ Ioo W.t (n - W.t), W.qt⁻¹ ^ (n - W.t - k) * ‖F.E k‖ ≤
        Real.exp (hgtCE * scaleM Λs n * ellOf n / W.w) / W.kappa ∧
      W.qt ≤ Real.exp (-2 * W.kappa) ∧ W.qt⁻¹ ≤ Real.exp (2.01 * W.kappa)) ∧
    (W.HasDefect → ∃ ω : ℤ → ℂ, TwoSidedPolynomialRecurrence ω F.Df ∧
      (∀ k : ℤ, (W.t : ℤ) < k → k < (n : ℤ) - W.t → F.E k = ω k) ∧
      F.E W.t = W.e + ω W.t ∧
      ‖ω W.t‖ ≤ Real.exp (hgtCE * scaleM Λs n * ellOf n / W.w - 64 * W.bigS)) ∧
    (∀ τ : ℝ, 4 * η ≤ τ → τ ≤ 1 / 16 → ∀ z : ℂ, ‖z‖ = Real.exp (2 * τ) →
      Summable (fun j : ℕ ↦ F.v ((n / 2 : ℕ) - (j + 1 : ℕ)) * z⁻¹ ^ (j + 1)) ∧
      ‖gfOuter F.v n z‖ ≤ Real.exp (hgtCE * scaleM Λs n * ellOf n)) := by
  obtain ⟨hC1n, hC12, hCE2, hCE3, hCEf⟩ := heights_constants
  have hc1 := cOne_pos
  have hcη := cEta_pos
  set M : ℝ := (scaleM Λs n : ℝ) with hMdef
  set ℓ := ellOf n with hℓdef
  set w := W.w with hwdef
  set κ := W.kappa with hκdef
  set σ := W.sigma with hσdef
  set Sg := W.bigS with hSgdef
  set dA := A.A.natDegree with hdAdef
  set hA := intHeight A.A with hhAdef
  set B := W.u - 1 with hBdef
  set L := M * ℓ / w with hLdef
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hh1 : 1 ≤ hA := le_max_left _ _
  have hH0 : hgtCE * M * ℓ / w = hgtCE * L := by rw [hLdef]; ring
  -- (b)
  have hb : ∀ k : ℤ, (W.t : ℤ) ≤ k → k ≤ (n : ℤ) - W.t - 1 →
      ‖F.v k‖ ≤ Real.exp (hgtCE * M * ℓ / w) := by
    intro k hk1 hk2
    rw [hH0]
    refine (hvb k hk1 hk2).trans (hV.trans (Real.exp_le_exp.mpr ?_))
    exact mul_le_mul_of_nonneg_right (hC12.trans hCE2) hLpos.le
  -- (c), first bound
  have hQ1' : ∀ x : ℝ, 2 * V * Real.sqrt (2 * B) * 4 ^ F.K * Real.exp (-σ * (x - 1) / 2) ≤
      Real.exp (hgtCE * L - 64 * κ * x) := by
    intro x
    calc 2 * V * Real.sqrt (2 * B) * 4 ^ F.K * Real.exp (-σ * (x - 1) / 2) =
        (2 * V * Real.sqrt (2 * B) * 4 ^ F.K * Real.exp (σ / 2)) * Real.exp (-σ * x / 2) := by
          rw [mul_assoc _ (Real.exp (σ / 2)), ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (hgtC2 * L) * Real.exp (-σ * x / 2) := by gcongr
      _ = Real.exp (hgtC2 * L - 64 * κ * x) := by rw [← Real.exp_add, hσκ]; ring_nf
      _ ≤ Real.exp (hgtCE * L - 64 * κ * x) := by
          apply Real.exp_le_exp.mpr
          have := mul_le_mul_of_nonneg_right hCE2 hLpos.le
          linarith
  have hc1' : ∀ s : ℕ, 1 ≤ s → s < W.u →
      ‖F.E ((n : ℤ) - W.t - s)‖ ≤ Real.exp (hgtCE * M * ℓ / w - 64 * κ * s) := by
    intro s hs1 hsu
    have hE : F.E ((n : ℤ) - W.t - s) = ω ((n : ℤ) - W.t - s) := by
      rw [FilterData.E, hXvω _ (by omega) (by omega)]; ring
    rw [hE, hH0]
    refine (hωb _ (by omega)).trans (le_of_eq_of_le ?_ (hQ1' s))
    congr 2; push_cast; ring
  -- (c), second bound
  have hvenv := F.v_envelope A hV0 hvb hdAu
  set X' := V * Real.sqrt (2 * dA / κ) * Real.exp (hA + 16 * hA / κ + κ / 4) with hX'
  have hX'0 : 0 ≤ X' := by positivity
  have hkap : ∀ b : ℕ, predEnvelope V dA hA η b ≤ X' * Real.exp (κ * b / 2) := fun b ↦
    predEnvelope_le_kappa hV0 (Nat.cast_nonneg _) (by linarith) hκ0 hηκ b
  have hXint : ∀ m : ℤ, 0 ≤ m → m ≤ n → ‖F.X m‖ ≤ Real.exp ℓ := by
    intro m h0 hmn
    have := hX m.toNat (by omega)
    rwa [Int.toNat_of_nonneg h0] at this
  have hkey : Real.exp ℓ + X' * Real.exp (κ / 2) ≤ Real.exp (hgtCE * L) :=
    hQ2.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hCE3 hLpos.le))
  have hgrow : ∀ s : ℕ, Real.exp ℓ + X' * Real.exp (κ * (s + 1 : ℕ) / 2) ≤
      Real.exp (hgtCE * L + κ * s / 2) := by
    intro s
    have h1 : X' * Real.exp (κ * (s + 1 : ℕ) / 2) =
        X' * Real.exp (κ / 2) * Real.exp (κ * s / 2) := by
      rw [show κ * ((s + 1 : ℕ) : ℝ) / 2 = κ / 2 + κ * s / 2 by push_cast; ring, Real.exp_add]
      ring
    have h2 : 1 ≤ Real.exp (κ * s / 2) := Real.one_le_exp (by positivity)
    rw [h1, Real.exp_add]
    linarith [mul_le_mul_of_nonneg_right hkey (by positivity : (0 : ℝ) ≤ Real.exp (κ * s / 2)),
      Real.exp_pos ℓ, mul_le_mul_of_nonneg_left h2 (Real.exp_pos ℓ).le]
  have hc2' : ∀ s : ℕ, s ≤ W.t →
      ‖F.E ((W.t : ℤ) - s)‖ ≤ Real.exp (hgtCE * M * ℓ / w + κ * s / 2) ∧
      ‖F.E ((n : ℤ) - W.t + s)‖ ≤ Real.exp (hgtCE * M * ℓ / w + κ * s / 2) := by
    intro s hs
    rw [hH0]
    constructor
    · have hd : blockDist W.u ((W.t : ℤ) - s - W.t + 1) = s := by unfold blockDist; omega
      have hv := hvenv ((W.t : ℤ) - s)
      rw [hd] at hv
      have h1 : X' * Real.exp (κ * s / 2) ≤ X' * Real.exp (κ * (s + 1 : ℕ) / 2) := by
        gcongr; linarith
      calc ‖F.E ((W.t : ℤ) - s)‖ ≤ ‖F.X ((W.t : ℤ) - s)‖ + ‖F.v ((W.t : ℤ) - s)‖ :=
            norm_sub_le _ _
        _ ≤ Real.exp ℓ + X' * Real.exp (κ * s / 2) :=
            add_le_add (hXint _ (by omega) (by omega)) (hv.trans (hkap s))
        _ ≤ _ := by linarith [hgrow s]
    · have hd : blockDist W.u ((n : ℤ) - W.t + s - W.t + 1) = s + 1 := by unfold blockDist; omega
      have hv := hvenv ((n : ℤ) - W.t + s)
      rw [hd] at hv
      calc ‖F.E ((n : ℤ) - W.t + s)‖ ≤ ‖F.X ((n : ℤ) - W.t + s)‖ + ‖F.v ((n : ℤ) - W.t + s)‖ :=
            norm_sub_le _ _
        _ ≤ Real.exp ℓ + X' * Real.exp (κ * (s + 1 : ℕ) / 2) :=
            add_le_add (hXint _ (by omega) (by omega)) (hv.trans (hkap (s + 1)))
        _ ≤ _ := hgrow s
  -- (d)
  have hd := heights_part_d F.E (hgtCE * M * ℓ / w) hκ0 hκ1 hc1' hc2'
  -- (e)
  have he' : W.HasDefect → ∃ ω : ℤ → ℂ, TwoSidedPolynomialRecurrence ω F.Df ∧
      (∀ k : ℤ, (W.t : ℤ) < k → k < (n : ℤ) - W.t → F.E k = ω k) ∧
      F.E W.t = W.e + ω W.t ∧ ‖ω W.t‖ ≤ Real.exp (hgtCE * M * ℓ / w - 64 * Sg) := by
    intro _
    refine ⟨ω, hωD, fun k hk1 hk2 ↦ by rw [FilterData.E, hXvω k hk1 hk2]; ring,
      by rw [FilterData.E]; exact he, ?_⟩
    rw [hH0]
    refine (hωb _ (by omega)).trans (le_of_eq_of_le ?_ ((hQ1' W.u).trans (Real.exp_le_exp.mpr ?_)))
    · congr 2; push_cast [hu, Nat.cast_sub (show 2 * W.t ≤ n by omega)]; ring
    · have : 64 * κ * W.u = 64 * Sg := by rw [hκu, hSgu]; field_simp
      linarith
  -- (f)
  have hf : ∀ τ : ℝ, 4 * η ≤ τ → τ ≤ 1 / 16 → ∀ z : ℂ, ‖z‖ = Real.exp (2 * τ) →
      Summable (fun j : ℕ ↦ F.v ((n / 2 : ℕ) - (j + 1 : ℕ)) * z⁻¹ ^ (j + 1)) ∧
      ‖gfOuter F.v n z‖ ≤ Real.exp (hgtCE * M * ℓ) := by
    intro τ hτ1 hτ2 z hz
    have hτ0 : 0 < τ := by linarith
    have hητ : η ≤ τ / 4 := by linarith
    have hv : ∀ j : ℕ, ‖F.v ((n / 2 : ℕ) - (j + 1 : ℕ))‖ ≤
        V * Real.sqrt dA * Real.exp (hA + 4 * hA / τ) * (((j + 1 : ℕ) : ℝ) + 1) *
          Real.exp (3 * τ / 4 * ((j + 1 : ℕ) : ℝ)) := by
      intro j
      have hdist : blockDist W.u (((n / 2 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ) - W.t + 1) ≤ j + 1 := by
        unfold blockDist; omega
      refine (hvenv _).trans ((predEnvelope_mono hV0 (Nat.cast_nonneg _) (by linarith)
        hη0.le hdist).trans ?_)
      exact predEnvelope_le_tau hV0 (Nat.cast_nonneg _) (by linarith) hτ0 hητ (j + 1)
    obtain ⟨hs, hbd⟩ := gfOuter_bound hτ0 (by linarith) (by positivity) hz hv
    refine ⟨hs, hbd.trans ?_⟩
    have hLM : L ≤ M * ℓ := by rw [hLdef]; exact div_le_self (by positivity) hw1
    have hτM : 4 * cEta / M ≤ τ := by
      have : 4 * (cEta / M) ≤ 4 * η := by linarith
      calc 4 * cEta / M = 4 * (cEta / M) := by ring
        _ ≤ τ := by linarith
    refine (heights_Q3 hℓ1 hMℓe hM2 hLM hV hdA1 hdA2 hτM hhAC).trans
      (Real.exp_le_exp.mpr ?_)
    have := mul_le_mul_of_nonneg_right hCEf (by positivity : (0 : ℝ) ≤ M * ℓ)
    linarith
  exact ⟨⟨hK1, hK2, hKu, hX⟩, hb, ⟨hc1', hc2'⟩, hd, he', hf⟩

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.heights_parts__sol := @SymBoolFunc.heights_parts__sol
