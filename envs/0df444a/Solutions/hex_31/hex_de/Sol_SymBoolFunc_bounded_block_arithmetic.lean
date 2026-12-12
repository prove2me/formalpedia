-- Prove2me | solution 1 for SymBoolFunc.bounded_block_arithmetic
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:48:51.621122+00:00
-- url     : https://prove2.me/submissions/7a5088b2-2682-4fa1-b37e-0fd34b27a9d8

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
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_ab.hex_57.Def_SymBoolFunc_ConfluentProducts
import Definitions.hex_f7.hex_3d.Def_SymBoolFunc_CyclotomicFactorization
import Definitions.hex_aa.hex_09.Def_SymBoolFunc_PadicBounds
import Definitions.hex_e6.hex_69.Def_SymBoolFunc_RecurrenceArithmetic

section

namespace Finset

theorem prod_le_prod₀ {ι R : Type*} [CommMonoidWithZero R] [PartialOrder R] [ZeroLEOneClass R]
    [PosMulMono R] {f g : ι → R} {s : Finset ι} (h0 : ∀ i ∈ s, 0 ≤ f i)
    (h1 : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
  Finset.prod_le_prod h0 h1

end Finset

protected theorem padicNorm.eq_zpow_of_ne_zero {p : ℕ} {q : ℚ} (hq : q ≠ 0) :
    padicNorm p q = (p : ℚ) ^ (-padicValRat p q) :=
  padicNorm.eq_zpow_of_nonzero hq

theorem Rat.intCast_num_of_den_eq_one {q : ℚ} (hq : q.den = 1) : (q.num : ℚ) = q :=
  Rat.coe_int_num_of_den_eq_one hq

end

section

namespace SymBoolFunc

open Matrix Polynomial

variable {K : Type*} [Field K]

/-- The monic recurrence with coefficient vector `c`, at position `k`. -/
def RecurrenceAt (x : ℕ → K) {d : ℕ} (c : Fin d → K) (k : ℕ) : Prop :=
  (∑ j : Fin d, x (k + j.val) * c j) = x (k + d)

/-- A finite recurrence on the half-open interval `[s,e)`. -/
def RecurrenceOn (x : ℕ → K) {d : ℕ} (c : Fin d → K) (s e : ℕ) : Prop :=
  ∀ k, s ≤ k → k + d < e → RecurrenceAt x c k

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Matrix

variable {K : Type*} [Field K]

/-- The monic characteristic polynomial for the convention `x(k+d) = Σ x(k+j)c_j`. -/
noncomputable def recurrencePolynomial {d : ℕ} (c : Fin d → K) : K[X] :=
  X ^ d - ∑ j : Fin d, C (c j) * X ^ j.val

theorem degree_recurrencePolynomial {d : ℕ} (c : Fin d → K) :
    (recurrencePolynomial c).degree = d := by
  have h := degree_sum_fin_lt c
  unfold recurrencePolynomial
  rw [degree_sub_eq_left_of_degree_lt (by simpa only [degree_X_pow] using h), degree_X_pow]

theorem natDegree_recurrencePolynomial {d : ℕ} (c : Fin d → K) :
    (recurrencePolynomial c).natDegree = d :=
  natDegree_eq_of_degree_eq_some (degree_recurrencePolynomial c)

theorem monic_recurrencePolynomial {d : ℕ} (c : Fin d → K) : (recurrencePolynomial c).Monic :=
  (monic_X_pow d).sub_of_left (by simpa only [degree_X_pow] using degree_sum_fin_lt c)

theorem coeff_recurrencePolynomial_lt {d : ℕ} (c : Fin d → K) (j : Fin d) :
    (recurrencePolynomial c).coeff j.val = -c j := by
  classical
  simp [recurrencePolynomial, finsetSum_coeff, C_mul_X_pow_eq_monomial,
    coeff_monomial, Fin.val_inj, Nat.ne_of_lt j.isLt]

theorem coeff_recurrencePolynomial_top {d : ℕ} (c : Fin d → K) :
    (recurrencePolynomial c).coeff d = 1 := by
  have h : (recurrencePolynomial c).coeff (recurrencePolynomial c).natDegree = 1 := by
    rw [coeff_natDegree]
    exact (monic_recurrencePolynomial c).leadingCoeff
  simpa only [natDegree_recurrencePolynomial] using h

theorem recurrenceValue_eq_sum {d : ℕ} (x : ℕ → K) (P : K[X]) (k : ℕ)
    (hP : P.degree < d) : recurrenceValue x P k = ∑ j : Fin d, x (k + j.val) * P.coeff j.val :=
  (Polynomial.sum_fin (fun j a ↦ x (k + j) * a) (fun _ ↦ mul_zero _) hP).symm

theorem map_recurrenceValue {E : Type*} [Field E] (f : K →+* E) (x : ℕ → K)
    (P : K[X]) (k : ℕ) :
    f (recurrenceValue x P k) = recurrenceValue (fun j ↦ f (x j)) (P.map f) k := by
  have hd : P.degree < (P.natDegree + 1 : ℕ) :=
    degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self P.natDegree)
  rw [recurrenceValue_eq_sum x P k hd,
    recurrenceValue_eq_sum (fun j ↦ f (x j)) (P.map f) k (degree_map_le.trans_lt hd)]
  simp only [map_sum, map_mul, coeff_map]

theorem map_polynomialRecurrenceOn {E : Type*} [Field E] (f : K →+* E) (x : ℕ → K)
    (P : K[X]) {s e : ℕ} (h : PolynomialRecurrenceOn x P s e) :
    PolynomialRecurrenceOn (fun j ↦ f (x j)) (P.map f) s e := by
  intro k hsk hk
  rw [natDegree_map_eq_of_injective f.injective] at hk
  rw [← map_recurrenceValue, h k hsk hk, map_zero]

theorem recurrenceValue_recurrencePolynomial {d : ℕ} (x : ℕ → K) (c : Fin d → K) (k : ℕ) :
    recurrenceValue x (recurrencePolynomial c) k =
      x (k + d) - ∑ j : Fin d, x (k + j.val) * c j := by
  have hdeg : (recurrencePolynomial c).degree < (d + 1 : ℕ) := by
    rw [degree_recurrencePolynomial]
    exact_mod_cast Nat.lt_succ_self d
  rw [recurrenceValue_eq_sum (d := d + 1) x _ k hdeg, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, coeff_recurrencePolynomial_lt,
    coeff_recurrencePolynomial_top, mul_neg, mul_one, Finset.sum_neg_distrib]
  ring

theorem recurrenceOn_of_polynomialRecurrenceOn {d s e : ℕ} (x : ℕ → K) (c : Fin d → K)
    (hc : PolynomialRecurrenceOn x (recurrencePolynomial c) s e) : RecurrenceOn x c s e := by
  intro k hsk hke
  have h := hc k hsk (by simpa only [natDegree_recurrencePolynomial] using hke)
  rw [recurrenceValue_recurrencePolynomial] at h
  exact (sub_eq_zero.mp h).symm

end SymBoolFunc

end

section

namespace SymBoolFunc

open Matrix InnerProductSpace Module
open scoped InnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Hadamard's inequality in the coordinates of an orthonormal basis. -/
theorem norm_orthonormalBasis_det_le [FiniteDimensional ℂ E] {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℂ E) (v : Fin d → E) :
    ‖b.toBasis.det v‖ ≤ ∏ i, ‖v i‖ := by
  have hdim : Module.finrank ℂ E = Fintype.card (Fin d) := Module.finrank_eq_card_basis b.toBasis
  let c := gramSchmidtOrthonormalBasis hdim v
  have hbc : ‖b.toBasis.det v‖ = ‖c.toBasis.det v‖ := by
    rw [b.toBasis.det.eq_smul_basis_det c.toBasis]
    simp only [AlternatingMap.smul_apply, smul_eq_mul, norm_mul,
      c.coe_toBasis, b.det_to_matrix_orthonormalBasis c, one_mul]
  rw [hbc, gramSchmidtOrthonormalBasis_det hdim v, norm_prod]
  apply Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _)
  intro i _
  have h := norm_inner_le_norm (𝕜 := ℂ) (c i) (v i)
  simpa only [c.orthonormal.1 i, one_mul] using h

end SymBoolFunc

end

section

namespace SymBoolFunc

open Matrix Polynomial

variable {K : Type*} [Zero K] [One K]

variable {K : Type*} [Field K]

theorem recurrenceCompanion_mul_single {d : ℕ} (c : Fin (d + 1) → K) (j : Fin d) :
    recurrenceCompanion c *ᵥ Pi.single j.castSucc 1 = Pi.single j.succ 1 := by
  ext i
  simp [Matrix.mulVec_single, Pi.single_apply]

theorem recurrenceCompanion_mul_last {d : ℕ} (c : Fin (d + 1) → K) :
    recurrenceCompanion c *ᵥ Pi.single (Fin.last d) 1 = c := by
  ext i
  simp [Matrix.mulVec_single]

/-- The first basis vector is cyclic, including order one. -/
theorem recurrenceCompanion_pow_single {d : ℕ} (c : Fin (d + 1) → K) {j : ℕ} (hj : j < d + 1) :
    recurrenceCompanion c ^ j *ᵥ Pi.single 0 1 = Pi.single ⟨j, hj⟩ 1 := by
  induction j with
  | zero => simp only [pow_zero, one_mulVec]; rfl
  | succ j ih =>
    rw [pow_succ', ← mulVec_mulVec, ih (by omega)]
    exact recurrenceCompanion_mul_single c ⟨j, by omega⟩

theorem recurrenceCompanion_pow_order_single {d : ℕ} (c : Fin (d + 1) → K) :
    recurrenceCompanion c ^ (d + 1) *ᵥ Pi.single 0 1 = c := by
  rw [pow_succ', ← mulVec_mulVec, recurrenceCompanion_pow_single c (Nat.lt_succ_self d)]
  exact recurrenceCompanion_mul_last c

theorem aeval_companion_single {d : ℕ} (c : Fin (d + 1) → K) (P : K[X])
    (hdeg : P.natDegree ≤ d + 1) (i : Fin (d + 1)) :
    (aeval (recurrenceCompanion c) P *ᵥ Pi.single 0 1) i =
      P.coeff i.val + P.coeff (d + 1) * c i := by
  rw [aeval_eq_sum_range' (show P.natDegree < d + 2 by omega), Finset.sum_range_succ,
    add_mulVec, Matrix.sum_mulVec, smul_mulVec, recurrenceCompanion_pow_order_single]
  simp only [Pi.add_apply, Finset.sum_apply, smul_mulVec, Pi.smul_apply, smul_eq_mul]
  congr 1
  calc
    _ = ∑ j ∈ Finset.range (d + 1), if i.val = j then P.coeff j else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [recurrenceCompanion_pow_single c (Finset.mem_range.mp hj)]
      simp [Pi.single_apply, Fin.ext_iff, eq_comm]
    _ = _ := by simp [i.isLt]

/-- Cayley--Hamilton identifies the actual matrix characteristic polynomial. -/
theorem charpoly_recurrenceCompanion {d : ℕ} (c : Fin (d + 1) → K) :
    (recurrenceCompanion c).charpoly = recurrencePolynomial c := by
  let P := (recurrenceCompanion c).charpoly
  have hdeg : P.natDegree = d + 1 := by simp [P]
  have hmonic : P.Monic := Matrix.charpoly_monic _
  have htop : P.coeff (d + 1) = 1 := by rw [← hdeg, coeff_natDegree]; exact hmonic
  have hlow (i : Fin (d + 1)) : P.coeff i.val = -c i := by
    have h := aeval_companion_single c P hdeg.le i
    rw [Matrix.aeval_self_charpoly, zero_mulVec, Pi.zero_apply, htop, one_mul] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  change P = recurrencePolynomial c
  ext j
  by_cases hj : j < d + 1
  · exact (hlow ⟨j, hj⟩).trans (coeff_recurrencePolynomial_lt c ⟨j, hj⟩).symm
  · by_cases he : j = d + 1
    · subst j
      rw [htop, coeff_recurrencePolynomial_top]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega),
        coeff_eq_zero_of_natDegree_lt (by rw [natDegree_recurrencePolynomial]; omega)]

/-- One shift of a Hankel matrix is right multiplication by the companion. -/
theorem hankel_mul_companion (x : ℕ → K) {d k : ℕ} (c : Fin (d + 1) → K)
    (hc : ∀ i : Fin (d + 1), RecurrenceAt x c (k + i.val)) :
    hankel x k (d + 1) * recurrenceCompanion c = hankel x (k + 1) (d + 1) := by
  ext i j
  cases j using Fin.lastCases with
  | last =>
    simpa only [RecurrenceAt, Matrix.mul_apply, recurrenceCompanion_last, hankel, Matrix.of_apply,
      Fin.val_last, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hc i
  | cast j =>
    simp only [Matrix.mul_apply, recurrenceCompanion_castSucc, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, hankel, Matrix.of_apply,
      Fin.val_succ, Fin.val_castSucc]
    congr 1
    omega

/-- The companion identity throughout the observed finite word. -/
theorem hankel_eq_mul_companion_pow (x : ℕ → K) {d s L : ℕ} (c : Fin (d + 1) → K)
    (hc : RecurrenceOn x c s (s + L)) {t : ℕ} (ht : t + 2 * (d + 1) ≤ L + 1) :
    hankel x (s + t) (d + 1) = hankel x s (d + 1) * recurrenceCompanion c ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, ← Matrix.mul_assoc, ← ih (by omega), hankel_mul_companion x c]
    · congr 1
    · intro i
      exact hc _ (by omega) (by omega)

end SymBoolFunc

end

section

namespace SymBoolFunc

open Matrix Polynomial

section Field

variable {K : Type*} [Field K] [IsAlgClosed K] {d : ℕ}

theorem card_roots_charpoly (M : Matrix (Fin d) (Fin d) K) : M.charpoly.roots.card = d := by
  rw [← (IsAlgClosed.splits M.charpoly).natDegree_eq_card_roots]
  simp

theorem det_add_scalar_eq_prod_roots (M : Matrix (Fin d) (Fin d) K) (a : K) :
    (M + Matrix.scalar (Fin d) a).det = (M.charpoly.roots.map (fun z ↦ z + a)).prod := by
  have h := (IsAlgClosed.splits M.charpoly).eval_eq_prod_roots_of_monic M.charpoly_monic (-a)
  have hm : Matrix.scalar (Fin d) (-a) - M = -(M + Matrix.scalar (Fin d) a) := by
    ext i j
    simp [Matrix.scalar_apply, Matrix.diagonal, Matrix.neg_apply, Matrix.add_apply,
      Matrix.sub_apply]
    split_ifs <;> ring
  rw [Matrix.eval_charpoly, hm, Matrix.det_neg, Fintype.card_fin] at h
  have hp : (M.charpoly.roots.map (fun z ↦ -a - z)).prod =
      (-1 : K) ^ d * (M.charpoly.roots.map (fun z ↦ z + a)).prod := by
    have hmap : M.charpoly.roots.map (fun z ↦ -a - z) =
        (M.charpoly.roots.map (fun z ↦ z + a)).map Neg.neg := by
      rw [Multiset.map_map]
      apply Multiset.map_congr rfl
      intro z _
      dsimp
      ring
    rw [hmap, Multiset.prod_map_neg, Multiset.card_map, card_roots_charpoly]
  rw [hp] at h
  exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) h

theorem det_aeval_eq_prod_roots (M : Matrix (Fin d) (Fin d) K) (P : K[X]) :
    (aeval M P).det = (M.charpoly.roots.map (fun z ↦ P.eval z)).prod := by
  have hP := IsAlgClosed.splits P
  induction hP using Submonoid.closure_induction with
  | mem P hP =>
    obtain (⟨a, rfl⟩ | ⟨a, rfl⟩) := hP
    · simp [Matrix.algebraMap_eq_diagonal, Matrix.det_diagonal, card_roots_charpoly]
    · simpa [Matrix.algebraMap_eq_diagonal, Matrix.scalar_apply, Pi.algebraMap_def] using
        det_add_scalar_eq_prod_roots M a
  | one => simp
  | mul P Q _ _ hP hQ =>
    simpa only [map_mul, Matrix.det_mul, eval_mul, Multiset.prod_map_mul] using
      congrArg₂ (· * ·) hP hQ

/-- Characteristic roots of a matrix power are the powers of the roots, retaining multiplicity. -/
theorem charpoly_pow_eq_prod_roots (M : Matrix (Fin d) (Fin d) K) (t : ℕ) :
    (M ^ t).charpoly = (M.charpoly.roots.map (fun z ↦ X - C (z ^ t))).prod := by
  apply Polynomial.funext
  intro z
  have h := det_aeval_eq_prod_roots M (C z - X ^ t)
  simpa [Matrix.eval_charpoly, Matrix.algebraMap_eq_diagonal, Matrix.scalar_apply,
    Pi.algebraMap_def, eval_multiset_prod, Multiset.map_map, Function.comp_def] using h

theorem roots_charpoly_pow (M : Matrix (Fin d) (Fin d) K) (t : ℕ) :
    (M ^ t).charpoly.roots = M.charpoly.roots.map (fun z ↦ z ^ t) := by
  rw [charpoly_pow_eq_prod_roots]
  have heq : M.charpoly.roots.map (fun z ↦ X - C (z ^ t)) =
      (M.charpoly.roots.map (fun z ↦ z ^ t)).map (fun z ↦ X - C z) := by
    simp only [Multiset.map_map, Function.comp_def]
  rw [heq, roots_multiset_prod_X_sub_C]

end Field

theorem max_one_pow {x : ℝ} (hx : 0 ≤ x) (t : ℕ) : max 1 (x ^ t) = (max 1 x) ^ t := by
  by_cases h : x ≤ 1
  · simp only [max_eq_left h, max_eq_left (pow_le_one₀ hx h), one_pow]
  · have h' : 1 ≤ x := (lt_of_not_ge h).le
    simp only [max_eq_right h', max_eq_right (one_le_pow₀ h')]

theorem mahlerMeasure_charpoly_pow {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (t : ℕ) :
    (M ^ t).charpoly.mahlerMeasure = M.charpoly.mahlerMeasure ^ t := by
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, mahlerMeasure_eq_leadingCoeff_mul_prod_roots]
  simp only [Matrix.charpoly_monic, Monic.leadingCoeff, norm_one, one_mul]
  rw [roots_charpoly_pow]
  simp only [Multiset.map_map, Function.comp_def, norm_pow,
    max_one_pow (norm_nonneg _), Multiset.prod_map_pow]

end SymBoolFunc

end

section

namespace SymBoolFunc

open Matrix Module

theorem norm_det_le_prod_column_norm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    ‖M.det‖ ≤ ∏ j, Real.sqrt (∑ i, ‖M i j‖ ^ 2) := by
  let b := EuclideanSpace.basisFun (Fin d) ℂ
  let v : Fin d → EuclideanSpace ℂ (Fin d) := fun j ↦ WithLp.toLp 2 (fun i ↦ M i j)
  have h := norm_orthonormalBasis_det_le b v
  have hm : b.toBasis.toMatrix v = M := rfl
  rw [Basis.det_apply, hm] at h
  simpa only [EuclideanSpace.norm_eq] using h

theorem log_le_quadratic_tangent {x C : ℝ} (hx : 0 < x) (hC : 0 < C) :
    Real.log x ≤ Real.log C / 2 + (x ^ 2 / C - 1) / 2 := by
  have h := Real.log_le_sub_one_of_pos (div_pos (sq_pos_of_pos hx) hC)
  rw [Real.log_div (pow_ne_zero _ hx.ne') hC.ne', Real.log_pow] at h
  norm_num at h
  linarith

/-- A quadratic majorant whose circle average has the sharp factor `2d`. -/
theorem log_norm_det_le_quadratic {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ)
    (hM : M.det ≠ 0) {C : ℝ} (hC : 0 < C) :
    Real.log ‖M.det‖ ≤ (d : ℝ) / 2 * Real.log C +
      (∑ j, ∑ i, ‖M i j‖ ^ 2) / (2 * C) - (d : ℝ) / 2 := by
  have hdet := norm_det_le_prod_column_norm M
  have hp : 0 < ∏ j, Real.sqrt (∑ i, ‖M i j‖ ^ 2) := (norm_pos_iff.mpr hM).trans_le hdet
  have hnz (j : Fin d) : Real.sqrt (∑ i, ‖M i j‖ ^ 2) ≠ 0 :=
    (Finset.prod_ne_zero_iff.mp hp.ne') j (Finset.mem_univ j)
  have hpos (j : Fin d) : 0 < Real.sqrt (∑ i, ‖M i j‖ ^ 2) :=
    lt_of_le_of_ne (Real.sqrt_nonneg _) (hnz j).symm
  have hl := Real.log_le_log (norm_pos_iff.mpr hM) hdet
  rw [Real.log_prod (fun j _ ↦ hnz j)] at hl
  apply hl.trans
  calc
    _ ≤ ∑ j : Fin d, (Real.log C / 2 + ((∑ i, ‖M i j‖ ^ 2) / C - 1) / 2) := by
      apply Finset.sum_le_sum
      intro j _
      simpa only [Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg ‖M i j‖)] using
        log_le_quadratic_tangent (hpos j) hC
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Matrix

variable {K : Type*} [Field K] (v : AbsoluteValue K ℝ)

theorem gaussNorm_one_le_iff (P : K[X]) (B : ℝ) :
    P.gaussNorm v 1 ≤ B ↔ ∀ k, v (P.coeff k) ≤ B := by
  constructor
  · intro h k
    simpa using (P.le_gaussNorm v (by norm_num : (0 : ℝ) ≤ 1) k).trans h
  · intro h
    obtain ⟨k, hk⟩ := P.exists_eq_gaussNorm v 1
    simpa [hk] using h k

theorem gaussNorm_X_sub_C (a : K) :
    (X - C a).gaussNorm v 1 = max 1 (v a) := by
  apply le_antisymm
  · apply (gaussNorm_one_le_iff v _ _).mpr
    intro k
    by_cases h0 : k = 0
    · subst k
      simp
    by_cases h1 : k = 1
    · subst k
      simp
    simp [coeff_sub, coeff_X, coeff_C, h0, Ne.symm h1]
  · apply max_le
    · have h := (X - C a).le_gaussNorm v (by norm_num : (0 : ℝ) ≤ 1) 1
      simpa using h
    · have h := (X - C a).le_gaussNorm v (by norm_num : (0 : ℝ) ≤ 1) 0
      simpa using h

theorem gaussNorm_prod_X_sub_C (hna : IsNonarchimedean v) (roots : Multiset K) :
    (roots.map (fun a ↦ X - C a)).prod.gaussNorm v 1 =
      (roots.map (fun a ↦ max 1 (v a))).prod := by
  induction roots using Multiset.induction_on with
  | empty => simpa using gaussNorm_C v 1 (1 : K)
  | cons a roots ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, gaussNorm_mul hna (by norm_num : (0 : ℝ) < 1),
      gaussNorm_X_sub_C, ih]

theorem gaussNorm_eq_prod_roots [IsAlgClosed K] (hna : IsNonarchimedean v)
    (P : K[X]) (hP : P.Monic) :
    P.gaussNorm v 1 = (P.roots.map (fun a ↦ max 1 (v a))).prod := by
  conv_lhs => rw [(IsAlgClosed.splits P).eq_prod_roots_of_monic hP]
  exact gaussNorm_prod_X_sub_C v hna P.roots

theorem gaussNorm_charpoly_pow [IsAlgClosed K] (hna : IsNonarchimedean v)
    {d : ℕ} (M : Matrix (Fin d) (Fin d) K) (t : ℕ) :
    (M ^ t).charpoly.gaussNorm v 1 = M.charpoly.gaussNorm v 1 ^ t := by
  rw [gaussNorm_eq_prod_roots v hna _ (M ^ t).charpoly_monic,
    gaussNorm_eq_prod_roots v hna _ M.charpoly_monic, roots_charpoly_pow]
  simp only [Multiset.map_map, Function.comp_def, map_pow,
    max_one_pow (v.nonneg _), Multiset.prod_map_pow]

end SymBoolFunc

end

section

namespace SymBoolFunc

variable (p : ℕ) [hp : Fact p.Prime]

theorem padicClosureValue_nonarchimedean : IsNonarchimedean (padicClosureValue p) :=
  isNonarchimedean_spectralNorm (K := ℚ_[p]) (L := AlgebraicClosure ℚ_[p])

theorem inv_padic_norm_int_le (z : ℤ) (hz : z ≠ 0) :
    ‖(z : ℚ_[p])‖⁻¹ ≤ (z.natAbs : ℝ) := by
  have hq : (z : ℚ) ≠ 0 := by exact_mod_cast hz
  have he : ‖(z : ℚ_[p])‖⁻¹ = (p : ℝ) ^ padicValNat p z.natAbs := by
    rw [show (z : ℚ_[p]) = ((z : ℚ) : ℚ_[p]) by norm_cast, Padic.eq_padicNorm,
      padicNorm.eq_zpow_of_ne_zero hq, padicValRat.of_int]
    simp [padicValInt]
  rw [he]
  exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr hz) (pow_padicValNat_dvd (p := p))

theorem prime_le_padic_norm_of_dvd_den (q : ℚ) (hd : p ∣ q.den) :
    (p : ℝ) ≤ ‖(q : ℚ_[p])‖ := by
  have hnum : ¬p ∣ q.num.natAbs := by
    intro hn
    exact hp.out.not_dvd_one ((Nat.dvd_gcd hn hd).trans (by rw [q.reduced.gcd_eq_one]))
  have hn : ‖(q.num : ℚ_[p])‖ = 1 := by
    rw [← norm_natAbs, Padic.norm_natCast_eq_one_iff]
    exact hp.out.coprime_iff_not_dvd.mpr hnum
  have hden : ‖(q.den : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ := by
    obtain ⟨m, hm⟩ := hd
    rw [hm, Nat.cast_mul, norm_mul, Padic.norm_p]
    simpa using mul_le_mul_of_nonneg_left
      (Padic.norm_int_le_one (p := p) (m : ℤ)) (by positivity : 0 ≤ (p : ℝ)⁻¹)
  have hq : (q : ℚ_[p]) = (q.num : ℚ_[p]) / q.den := by
    exact_mod_cast q.num_div_den.symm
  rw [hq, norm_div, hn, one_div]
  have hdpos : 0 < ‖(q.den : ℚ_[p])‖ := norm_pos_iff.mpr (by exact_mod_cast q.den_ne_zero)
  have hppos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hi := inv_le_inv₀ (by positivity : 0 < (p : ℝ)⁻¹) hdpos |>.mpr hden
  simpa using hi

/-- Every noninteger rational has p-adic norm at least two at some prime. -/
theorem exists_prime_two_le_padic_norm (q : ℚ) (hq : ¬∃ z : ℤ, (z : ℚ) = q) :
    ∃ (p : ℕ) (hp : p.Prime), letI := Fact.mk hp; 2 ≤ ‖(q : ℚ_[p])‖ := by
  have hd : q.den ≠ 1 := by
    intro h
    exact hq ⟨q.num, Rat.intCast_num_of_den_eq_one h⟩
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hd
  have := Fact.mk hp
  refine ⟨p, hp, ?_⟩
  exact (by exact_mod_cast hp.two_le : (2 : ℝ) ≤ p).trans
    (prime_le_padic_norm_of_dvd_den p q hd)

end SymBoolFunc

end

section

namespace SymBoolFunc

open Matrix Polynomial

section CommRing

variable {R S ι : Type*} [CommRing R] [CommRing S] [Fintype ι] [DecidableEq ι]

/-- The matrix pencil `X A - B`, with polynomial entries. -/
noncomputable def matrixPencil (A B : Matrix ι ι R) : Matrix ι ι R[X] :=
  (X : R[X]) • A.map C - B.map C

theorem matrixPencil_eq_mul_charmatrix (A B T : Matrix ι ι R) (h : A * T = B) :
    matrixPencil A B = A.map C * T.charmatrix := by
  rw [matrixPencil, ← h, Matrix.charmatrix]
  simp only [RingHom.mapMatrix_apply, Matrix.mul_sub, ← Matrix.map_mul]
  congr 1
  apply Matrix.ext
  intro i j
  rw [Matrix.scalar_apply, Matrix.mul_diagonal]
  change (X : R[X]) * C (A i j) = C (A i j) * X
  exact mul_comm _ _

theorem det_matrixPencil (A B T : Matrix ι ι R) (h : A * T = B) :
    (matrixPencil A B).det = C A.det * T.charpoly := by
  have hdet : C A.det = (A.map C).det := C.map_det A
  rw [matrixPencil_eq_mul_charmatrix A B T h, Matrix.det_mul, ← hdet]
  rfl

omit [Fintype ι] [DecidableEq ι] in
theorem map_matrixPencil (f : R →+* S) (A B : Matrix ι ι R) :
    (matrixPencil A B).map (Polynomial.map f) = matrixPencil (A.map f) (B.map f) := by
  apply Matrix.ext
  intro i j
  simp [matrixPencil, Matrix.smul_apply, smul_eq_mul]

theorem map_det_matrixPencil (f : R →+* S) (A B : Matrix ι ι R) :
    ((matrixPencil A B).det).map f = (matrixPencil (A.map f) (B.map f)).det := by
  rw [← Polynomial.coe_mapRingHom, RingHom.map_det]
  congr 1
  exact map_matrixPencil f A B

end CommRing

/-- A single determinant clears every characteristic coefficient. -/
theorem integer_charpoly_denominator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℤ) (T : Matrix ι ι ℚ)
    (h : A.map (Int.castRingHom ℚ) * T = B.map (Int.castRingHom ℚ)) :
    ∃ P : ℤ[X], P.map (Int.castRingHom ℚ) = C (A.det : ℚ) * T.charpoly := by
  refine ⟨(matrixPencil A B).det, ?_⟩
  have hdet : (A.det : ℚ) = (A.map (Int.castRingHom ℚ)).det := (Int.castRingHom ℚ).map_det A
  rw [map_det_matrixPencil, det_matrixPencil _ _ T h, ← hdet]

theorem integer_charpoly_coeff_denominator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℤ) (T : Matrix ι ι ℚ)
    (h : A.map (Int.castRingHom ℚ) * T = B.map (Int.castRingHom ℚ)) (k : ℕ) :
    ∃ z : ℤ, (A.det : ℚ) * T.charpoly.coeff k = z := by
  obtain ⟨P, hP⟩ := integer_charpoly_denominator A B T h
  refine ⟨P.coeff k, ?_⟩
  have he := congrArg (fun Q : ℚ[X] ↦ Q.coeff k) hP
  simpa only [coeff_map, coeff_C_mul, Int.coe_castRingHom] using he.symm

/-- Finite integer observations clear the characteristic coefficients of every allowed
companion power, in particular at `t = L - 2*d + 1`. -/
theorem companion_power_charpoly_denominator (x : ℕ → ℤ) {d s L t : ℕ}
    (c : Fin (d + 1) → ℚ) (hc : RecurrenceOn (fun k ↦ (x k : ℚ)) c s (s + L))
    (ht : t + 2 * (d + 1) ≤ L + 1) (k : ℕ) :
    ∃ z : ℤ, ((hankel x s (d + 1)).det : ℚ) *
      (recurrenceCompanion c ^ t).charpoly.coeff k = z := by
  apply integer_charpoly_coeff_denominator (hankel x s (d + 1))
    (hankel x (s + t) (d + 1)) (recurrenceCompanion c ^ t)
  exact (hankel_eq_mul_companion_pow (fun k ↦ (x k : ℚ)) c hc ht).symm

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Matrix MeasureTheory Set Filter
open scoped Topology

theorem eval_det_matrixPencil {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) (z : ℂ) :
    (matrixPencil A B).det.eval z = (z • A - B).det := by
  rw [eval_det]
  congr 1
  apply Matrix.ext
  intro i j
  rw [matPolyEquiv_eval]
  simp [matrixPencil, Matrix.smul_apply, smul_eq_mul]
  ring

theorem circleAverage_norm_linear_sq (a b : ℂ) :
    Real.circleAverage (fun z ↦ ‖z * a - b‖ ^ 2) 0 1 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  let P : ℂ[X] := X * C a - C b
  have hfun : (fun z ↦ ‖z * a - b‖ ^ 2) = fun z ↦ ‖P.eval z‖ ^ 2 := by
    funext z
    simp only [P, eval_sub, eval_mul, eval_X, eval_C]
  rw [hfun, ← P.sum_sq_norm_coeff_eq_circleAverage]
  change P.sum (fun _ c ↦ ‖c‖ ^ 2) = _
  have hdeg : P.degree < (2 : ℕ) := by dsimp [P]; compute_degree; norm_num
  rw [← Polynomial.sum_fin (fun (_ : ℕ) (c : ℂ) ↦ ‖c‖ ^ 2) (by simp) hdeg]
  norm_num [P, Fin.sum_univ_succ]
  ring

theorem logMahlerMeasure_le_circleAverage {P : ℂ[X]} (hP : P ≠ 0) {f : ℂ → ℝ}
    (hf : Continuous f) (hle : ∀ z : ℂ, P.eval z ≠ 0 → Real.log ‖P.eval z‖ ≤ f z) :
    P.logMahlerMeasure ≤ Real.circleAverage f 0 1 := by
  have hae : ∀ᵐ θ : ℝ ∂volume.restrict (Ioc 0 (2 * Real.pi)), P.eval (circleMap 0 1 θ) ≠ 0 := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Set.Finite.measure_zero ?_ _
    simp only [ne_eq, compl_ofPred, Classical.not_imp, Decidable.not_not]
    refine Finite.of_finite_image (f := circleMap 0 1) (P.roots.finite_toSet.subset ?_) ?_
    · rintro z ⟨θ, ⟨_, heval⟩, rfl⟩
      exact (mem_roots hP).mpr heval
    · grw [ofPred_and, inter_subset_left]
      change (Ioc 0 (2 * Real.pi)).InjOn (circleMap 0 1)
      simpa only [uIoc_of_le Real.two_pi_pos.le] using
        (injOn_circleMap_of_abs_sub_le (a := 0) (b := 2 * Real.pi) (c := 0) one_ne_zero
          (by rw [zero_sub, abs_neg, abs_of_pos Real.two_pi_pos]))
  unfold Polynomial.logMahlerMeasure Real.circleAverage
  simp only [smul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [intervalIntegral.integral_of_le (by positivity),
    intervalIntegral.integral_of_le (by positivity)]
  apply integral_mono_ae P.intervalIntegrable_mahlerMeasure.1
    ((hf.comp (continuous_circleMap _ _)).intervalIntegrable _ _).1
  filter_upwards [hae] with θ hθ
  exact hle _ hθ

theorem circleAverage_pencil_quadratic {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    Real.circleAverage (fun z ↦ ∑ j, ∑ i, ‖z * A i j - B i j‖ ^ 2) 0 1 =
      ∑ j, ∑ i, (‖A i j‖ ^ 2 + ‖B i j‖ ^ 2) := by
  rw [Real.circleAverage_fun_sum]
  · apply Finset.sum_congr rfl
    intro j _
    rw [Real.circleAverage_fun_sum]
    · simp only [circleAverage_norm_linear_sq]
    · intro i _
      exact (show Continuous (fun z : ℂ ↦ ‖z * A i j - B i j‖ ^ 2) by
        fun_prop).continuousOn.circleIntegrable'
  · intro j _
    exact (show Continuous (fun z : ℂ ↦ ∑ i, ‖z * A i j - B i j‖ ^ 2) by
      fun_prop).continuousOn.circleIntegrable'

theorem logMahlerMeasure_det_matrixPencil_le {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ)
    (hP : (matrixPencil A B).det ≠ 0) {C : ℝ} (hC : 0 < C) :
    (matrixPencil A B).det.logMahlerMeasure ≤ (d : ℝ) / 2 * Real.log C +
      (∑ j, ∑ i, (‖A i j‖ ^ 2 + ‖B i j‖ ^ 2)) / (2 * C) - (d : ℝ) / 2 := by
  let q : ℂ → ℝ := fun z ↦ ∑ j, ∑ i, ‖z * A i j - B i j‖ ^ 2
  have hq : Continuous q := by dsimp [q]; fun_prop
  have h := logMahlerMeasure_le_circleAverage hP
    (f := fun z ↦ (d : ℝ) / 2 * Real.log C + q z / (2 * C) - (d : ℝ) / 2)
    (by fun_prop) (fun z hz ↦ ?_)
  · have havg : Real.circleAverage (fun z ↦ (d : ℝ) / 2 * Real.log C + q z / (2 * C) -
        (d : ℝ) / 2) 0 1 = (d : ℝ) / 2 * Real.log C +
          (∑ j, ∑ i, (‖A i j‖ ^ 2 + ‖B i j‖ ^ 2)) / (2 * C) - (d : ℝ) / 2 := by
      have hscale : Real.circleAverage (fun z ↦ q z / (2 * C)) 0 1 =
          Real.circleAverage q 0 1 / (2 * C) := by
        have heq : (fun z ↦ q z / (2 * C)) = fun z ↦ (2 * C)⁻¹ • q z := by
          funext z
          simp only [smul_eq_mul, div_eq_mul_inv, mul_comm]
        rw [heq, Real.circleAverage_fun_smul]
        simp only [smul_eq_mul, div_eq_mul_inv, mul_comm]
      have hqint : CircleIntegrable (fun z ↦ q z / (2 * C)) 0 1 :=
        (hq.div_const _).continuousOn.circleIntegrable'
      have hsint : CircleIntegrable
          (fun z ↦ (d : ℝ) / 2 * Real.log C + q z / (2 * C)) 0 1 :=
        (show Continuous (fun z ↦ (d : ℝ) / 2 * Real.log C + q z / (2 * C)) by
          fun_prop).continuousOn.circleIntegrable'
      rw [Real.circleAverage_fun_sub hsint (by fun_prop),
        Real.circleAverage_fun_add (by fun_prop) hqint, hscale]
      simp only [Real.circleAverage_const, q, circleAverage_pencil_quadratic]
    exact havg ▸ h
  · rw [eval_det_matrixPencil] at hz ⊢
    exact log_norm_det_le_quadratic (z • A - B) hz hC

/-- The bounded-pencil estimate with the exact constant from the arithmetic lemma. -/
theorem mahlerMeasure_det_matrixPencil_le {d : ℕ} (hd : 0 < d)
    (A B : Matrix (Fin d) (Fin d) ℂ) {H : ℝ} (hH : 0 < H)
    (hA : ∀ i j, ‖A i j‖ ≤ H) (hB : ∀ i j, ‖B i j‖ ≤ H) :
    (matrixPencil A B).det.mahlerMeasure ≤ (2 * (d : ℝ)) ^ ((d : ℝ) / 2) * H ^ d := by
  by_cases hP : (matrixPencil A B).det = 0
  · rw [hP, Polynomial.mahlerMeasure_zero]
    positivity
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hC : 0 < 2 * (d : ℝ) * H ^ 2 := by positivity
  have hsum : (∑ j, ∑ i, (‖A i j‖ ^ 2 + ‖B i j‖ ^ 2)) ≤ 2 * (d : ℝ) ^ 2 * H ^ 2 := by
    calc
      _ ≤ ∑ _j : Fin d, ∑ _i : Fin d, (H ^ 2 + H ^ 2) := by
        apply Finset.sum_le_sum
        intro j _
        apply Finset.sum_le_sum
        intro i _
        exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hA i j) 2)
          (pow_le_pow_left₀ (norm_nonneg _) (hB i j) 2)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  have hlog := logMahlerMeasure_det_matrixPencil_le A B hP hC
  have hfrac : (∑ j, ∑ i, (‖A i j‖ ^ 2 + ‖B i j‖ ^ 2)) /
      (2 * (2 * (d : ℝ) * H ^ 2)) ≤ (d : ℝ) / 2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [hsum]
  have hlog' : (matrixPencil A B).det.logMahlerMeasure ≤
      (d : ℝ) / 2 * Real.log (2 * (d : ℝ) * H ^ 2) := by linarith
  have hexp := Real.exp_le_exp.mpr hlog'
  have heq : Real.exp ((d : ℝ) / 2 * Real.log (2 * (d : ℝ) * H ^ 2)) =
      (2 * (d : ℝ)) ^ ((d : ℝ) / 2) * H ^ d := by
    rw [mul_comm, ← Real.rpow_def_of_pos hC,
      Real.mul_rpow (by positivity) (sq_nonneg H)]
    congr 1
    rw [← Real.rpow_natCast_mul hH.le]
    norm_num only [Nat.cast_ofNat]
    rw [show (2 : ℝ) * ((d : ℝ) / 2) = d by ring, Real.rpow_natCast]
  rw [Polynomial.logMahlerMeasure_eq_log_MahlerMeasure,
    Real.exp_log (Polynomial.mahlerMeasure_pos_of_ne_zero hP)] at hexp
  rwa [heq] at hexp

/-- Applying the pencil estimate to `A T = B` gives the characteristic Mahler bound. -/
theorem charpoly_mahlerMeasure_le_of_transition {d : ℕ} (hd : 0 < d)
    (A B T : Matrix (Fin d) (Fin d) ℂ) (hAT : A * T = B) (hdet : A.det ≠ 0)
    {H : ℝ} (hH : 0 < H) (hA : ∀ i j, ‖A i j‖ ≤ H) (hB : ∀ i j, ‖B i j‖ ≤ H) :
    T.charpoly.mahlerMeasure ≤ (2 * (d : ℝ)) ^ ((d : ℝ) / 2) * H ^ d / ‖A.det‖ := by
  have h := mahlerMeasure_det_matrixPencil_le hd A B hH hA hB
  rw [det_matrixPencil A B T hAT, Polynomial.mahlerMeasure_mul,
    Polynomial.mahlerMeasure_const] at h
  apply (le_div_iff₀ (norm_pos_iff.mpr hdet)).mpr
  simpa only [mul_comm] using h

/-- The estimate for every permitted finite-block transition, including its final one.
Relating the characteristic Mahler measure of this power to the power of the original
Mahler measure is a separate spectral assertion. -/
theorem companion_power_mahlerMeasure_le (x : ℕ → ℂ) {d s L t : ℕ}
    (c : Fin (d + 1) → ℂ) (hc : RecurrenceOn x c s (s + L))
    (ht : t + 2 * (d + 1) ≤ L + 1) (hdet : hankelDet x s (d + 1) ≠ 0)
    {H : ℝ} (hH : 0 < H) (hx : ∀ k, s ≤ k → k < s + L → ‖x k‖ ≤ H) :
    (recurrenceCompanion c ^ t).charpoly.mahlerMeasure ≤
      (2 * (d + 1 : ℝ)) ^ ((d + 1 : ℝ) / 2) * H ^ (d + 1) / ‖hankelDet x s (d + 1)‖ := by
  have h := charpoly_mahlerMeasure_le_of_transition (Nat.zero_lt_succ d)
    (hankel x s (d + 1)) (hankel x (s + t) (d + 1)) (recurrenceCompanion c ^ t)
    (hankel_eq_mul_companion_pow x c hc ht).symm hdet hH
    (fun i j ↦ hx (s + i.val + j.val) (by omega) (by omega))
    (fun i j ↦ hx (s + t + i.val + j.val) (by omega) (by omega))
  simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_succ, Nat.succ_eq_add_one, hankelDet] using h

/-- The Mahler upper bound from `lem:bounded-block-arithmetic`, in the stronger setting of
arbitrary bounded complex data. Neither integrality nor regularity is needed for this half. -/
theorem bounded_block_mahler_upper (x : ℕ → ℂ) (P : ℂ[X]) (hP : P.Monic)
    (hd : 0 < P.natDegree) {s L : ℕ} (hL : 2 * P.natDegree ≤ L)
    (hrec : PolynomialRecurrenceOn x P s (s + L))
    (hdet : hankelDet x s P.natDegree ≠ 0) {H : ℝ} (hH : 0 < H)
    (hx : ∀ k, s ≤ k → k < s + L → ‖x k‖ ≤ H) :
    P.mahlerMeasure ^ (L + 1 - 2 * P.natDegree) ≤
      (2 * (P.natDegree : ℝ)) ^ ((P.natDegree : ℝ) / 2) * H ^ P.natDegree /
        ‖hankelDet x s P.natDegree‖ := by
  obtain ⟨d, he⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  let c : Fin (d + 1) → ℂ := fun j ↦ -P.coeff j.val
  have hchar : recurrencePolynomial c = P := by
    ext j
    by_cases hj : j < d + 1
    · have h := coeff_recurrencePolynomial_lt c ⟨j, hj⟩
      simpa only [c, neg_neg] using h
    · by_cases hj' : j = d + 1
      · subst j
        rw [coeff_recurrencePolynomial_top]
        have htop : P.coeff P.natDegree = 1 := hP.coeff_natDegree
        simpa only [he, Nat.succ_eq_add_one] using htop.symm
      · rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_recurrencePolynomial]; omega),
          coeff_eq_zero_of_natDegree_lt (by omega)]
  have hc : RecurrenceOn x c s (s + L) := recurrenceOn_of_polynomialRecurrenceOn x c
    (by rwa [hchar])
  have hb := companion_power_mahlerMeasure_le x c hc
    (t := L + 1 - 2 * (d + 1)) (by omega) (by simpa only [he] using hdet) hH hx
  rw [mahlerMeasure_charpoly_pow, charpoly_recurrenceCompanion, hchar] at hb
  simpa only [he, Nat.cast_add, Nat.cast_one, Nat.cast_succ, Nat.succ_eq_add_one] using hb

/-- Rational-data specialization of the exact Mahler upper bound. -/
theorem rational_bounded_block_mahler_upper (x : ℕ → ℚ) (P : ℚ[X]) (hP : P.Monic)
    (hd : 0 < P.natDegree) {s L : ℕ} (hL : 2 * P.natDegree ≤ L)
    (hrec : PolynomialRecurrenceOn x P s (s + L)) (hdet : hankelDet x s P.natDegree ≠ 0)
    {H : ℝ} (hH : 0 < H) (hx : ∀ k, s ≤ k → k < s + L → ‖(x k : ℂ)‖ ≤ H) :
    (P.map (Rat.castHom ℂ)).mahlerMeasure ^ (L + 1 - 2 * P.natDegree) ≤
      (2 * (P.natDegree : ℝ)) ^ ((P.natDegree : ℝ) / 2) * H ^ P.natDegree /
        ‖((hankelDet x s P.natDegree : ℚ) : ℂ)‖ := by
  have hdegree : (P.map (Rat.castHom ℂ)).natDegree = P.natDegree :=
    natDegree_map_eq_of_injective (Rat.castHom ℂ).injective P
  have hcast : hankelDet (fun k ↦ (x k : ℂ)) s P.natDegree =
      ((hankelDet x s P.natDegree : ℚ) : ℂ) := by
    exact ((Rat.castHom ℂ).map_det (hankel x s P.natDegree)).symm
  have hdet' : hankelDet (fun k ↦ (x k : ℂ)) s (P.map (Rat.castHom ℂ)).natDegree ≠ 0 := by
    rw [hdegree, hcast]
    exact_mod_cast hdet
  have h := bounded_block_mahler_upper (fun k ↦ (x k : ℂ)) (P.map (Rat.castHom ℂ))
    (hP.map _) (by rwa [hdegree]) (by rwa [hdegree])
    (map_polynomialRecurrenceOn (Rat.castHom ℂ) x P hrec) hdet' hH hx
  simpa only [hdegree, hcast] using h

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Matrix

/-- Integrality forced by one denominator for the characteristic polynomial of a power. -/
theorem charpoly_integral_of_power_denominator {d t : ℕ} (M : Matrix (Fin d) (Fin d) ℚ)
    (D : ℤ) (hD : D ≠ 0)
    (hden : ∀ k, ∃ z : ℤ, (D : ℚ) * (M ^ t).charpoly.coeff k = z)
    (hsmall : (D.natAbs : ℝ) < 2 ^ t) :
    ∀ k, ∃ z : ℤ, (z : ℚ) = M.charpoly.coeff k := by
  intro k
  by_contra hk
  obtain ⟨p, hp, hbad⟩ := exists_prime_two_le_padic_norm (M.charpoly.coeff k) hk
  have := Fact.mk hp
  let f : ℚ →+* AlgebraicClosure ℚ_[p] := Rat.castHom _
  let v := padicClosureValue p
  let N := M.map f
  have hcoeff : ∀ j, v ((N ^ t).charpoly.coeff j) ≤ ‖(D : ℚ_[p])‖⁻¹ := by
    intro j
    obtain ⟨z, hz⟩ := hden j
    have he : (M ^ t).charpoly.coeff j = (z : ℚ) / D := by
      apply (eq_div_iff (by exact_mod_cast hD)).mpr
      simpa only [mul_comm] using hz
    change v (((M.map f) ^ t).charpoly.coeff j) ≤ _
    rw [← Matrix.map_pow, Matrix.charpoly_map, coeff_map]
    change padicClosureValue p ((M ^ t).charpoly.coeff j : AlgebraicClosure ℚ_[p]) ≤ _
    rw [padicClosureValue_rat, he, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, norm_div]
    simpa only [one_div] using
      div_le_div_of_nonneg_right (Padic.norm_int_le_one (p := p) z) (norm_nonneg _)
  have hupper : (N ^ t).charpoly.gaussNorm v 1 ≤ (D.natAbs : ℝ) :=
    ((gaussNorm_one_le_iff v _ _).mpr hcoeff).trans (inv_padic_norm_int_le p D hD)
  have hlower : 2 ≤ N.charpoly.gaussNorm v 1 := by
    have h := N.charpoly.le_gaussNorm v (by norm_num : (0 : ℝ) ≤ 1) k
    have he : v (N.charpoly.coeff k) = ‖(M.charpoly.coeff k : ℚ_[p])‖ := by
      dsimp [N, v]
      rw [Matrix.charpoly_map, coeff_map]
      exact padicClosureValue_rat p _
    rw [he, one_pow, mul_one] at h
    exact hbad.trans h
  rw [gaussNorm_charpoly_pow v (padicClosureValue_nonarchimedean p)] at hupper
  have hpow : (2 : ℝ) ^ t ≤ N.charpoly.gaussNorm v 1 ^ t := by gcongr
  exact (not_le_of_gt hsmall) (hpow.trans hupper)

/-- The integrality threshold for a positive-order finite integer recurrence. -/
theorem recurrence_integral_of_block (x : ℕ → ℤ) {d s L : ℕ}
    (c : Fin (d + 1) → ℚ) (hc : RecurrenceOn (fun k ↦ (x k : ℚ)) c s (s + L))
    (hL : 2 * (d + 1) ≤ L) (hdet : (hankel x s (d + 1)).det ≠ 0)
    (hsmall : (((hankel x s (d + 1)).det).natAbs : ℝ) < 2 ^ (L + 1 - 2 * (d + 1))) :
    ∀ k, ∃ z : ℤ, (z : ℚ) = (recurrencePolynomial c).coeff k := by
  have h := charpoly_integral_of_power_denominator (recurrenceCompanion c)
    ((hankel x s (d + 1)).det) hdet
    (fun k ↦ companion_power_charpoly_denominator x c hc (by omega) k) hsmall
  simpa only [charpoly_recurrenceCompanion] using h

/-- Polynomial formulation of the integrality half of `lem:bounded-block-arithmetic`.
The integer lift is monic and maps to the actual rational recurrence polynomial. -/
theorem bounded_block_integral (x : ℕ → ℤ) (P : ℚ[X]) (hP : P.Monic)
    (hd : 0 < P.natDegree) {s L : ℕ} (hL : 2 * P.natDegree ≤ L)
    (hrec : PolynomialRecurrenceOn (fun k ↦ (x k : ℚ)) P s (s + L))
    (hdet : (hankel x s P.natDegree).det ≠ 0)
    (hsmall : ((hankel x s P.natDegree).det.natAbs : ℝ) <
      2 ^ (L + 1 - 2 * P.natDegree)) :
    ∃ Q : ℤ[X], Q.Monic ∧ Q.map (Int.castRingHom ℚ) = P := by
  obtain ⟨d, he⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  let c : Fin (d + 1) → ℚ := fun j ↦ -P.coeff j.val
  have hchar : recurrencePolynomial c = P := by
    ext j
    by_cases hj : j < d + 1
    · have h := coeff_recurrencePolynomial_lt c ⟨j, hj⟩
      simpa only [c, neg_neg] using h
    · by_cases hj' : j = d + 1
      · subst j
        rw [coeff_recurrencePolynomial_top]
        have htop : P.coeff P.natDegree = 1 := hP.coeff_natDegree
        simpa only [he, Nat.succ_eq_add_one] using htop.symm
      · rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_recurrencePolynomial]; omega),
          coeff_eq_zero_of_natDegree_lt (by omega)]
  have hc := recurrenceOn_of_polynomialRecurrenceOn (fun k ↦ (x k : ℚ)) c
    (by rwa [hchar])
  have hi := recurrence_integral_of_block x c hc (by omega)
    (by rw [he] at hdet; exact hdet) (by rw [he] at hsmall; exact hsmall)
  rw [hchar] at hi
  have hlift : P ∈ lifts (Int.castRingHom ℚ) := (lifts_iff_coeff_lifts P).mpr hi
  obtain ⟨Q, hQ⟩ := (mem_lifts P).mp hlift
  exact ⟨Q, monic_of_injective (Int.cast_injective (α := ℚ)) (by rwa [hQ]), hQ⟩

/-- Both conclusions of `lem:bounded-block-arithmetic`, with the exact exponent and constant.
Regularity and the stronger height assumption `1 ≤ H` are unnecessary. -/
theorem arithmetic_of_bounded_block (x : ℕ → ℤ) (P : ℚ[X]) (hP : P.Monic)
    (hd : 0 < P.natDegree) {s L : ℕ} (hL : 2 * P.natDegree ≤ L)
    (hrec : PolynomialRecurrenceOn (fun k ↦ (x k : ℚ)) P s (s + L))
    (hdet : (hankel x s P.natDegree).det ≠ 0) {H : ℝ} (hH : 0 < H)
    (hx : ∀ k, s ≤ k → k < s + L → ‖(x k : ℂ)‖ ≤ H) :
    (((hankel x s P.natDegree).det.natAbs : ℝ) < 2 ^ (L + 1 - 2 * P.natDegree) →
      ∃ Q : ℤ[X], Q.Monic ∧ Q.map (Int.castRingHom ℚ) = P) ∧
    (P.map (Rat.castHom ℂ)).mahlerMeasure ^ (L + 1 - 2 * P.natDegree) ≤
      (2 * (P.natDegree : ℝ)) ^ ((P.natDegree : ℝ) / 2) * H ^ P.natDegree /
        ‖((hankel x s P.natDegree).det : ℂ)‖ := by
  refine ⟨bounded_block_integral x P hP hd hL hrec hdet, ?_⟩
  have he : hankelDet (fun k ↦ (x k : ℚ)) s P.natDegree =
      ((hankel x s P.natDegree).det : ℚ) :=
    ((Int.castRingHom ℚ).map_det (hankel x s P.natDegree)).symm
  have hb := rational_bounded_block_mahler_upper (fun k ↦ (x k : ℚ)) P hP hd hL hrec
    (by rw [he]; exact_mod_cast hdet) hH (by simpa using hx)
  simpa only [he, Rat.cast_intCast] using hb

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Finset

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n}

theorem hankel_det_abs_le_of_signs {d N : ℕ} (x : ℕ → ℤ) (hN : 2 * d ≤ N + 1)
    (hx : ∀ k, k < N → x k = 1 ∨ x k = -1) :
    (((hankel x 0 d).det.natAbs : ℕ) : ℝ) ≤ (d : ℝ) ^ ((d : ℝ) / 2) := by
  have h := norm_det_le_prod_column_norm ((hankel x 0 d).map (Int.castRingHom ℂ))
  have hdet_eq : ((hankel x 0 d).map (Int.castRingHom ℂ)).det = ((hankel x 0 d).det : ℂ) :=
    ((Int.castRingHom ℂ).map_det (hankel x 0 d)).symm
  rw [hdet_eq] at h
  simp only [Complex.norm_intCast] at h
  have hcol : ∀ j : Fin d, Real.sqrt (∑ i : Fin d,
      ‖((hankel x 0 d).map (Int.castRingHom ℂ)) i j‖ ^ 2) = Real.sqrt d := by
    intro j
    congr 1
    rw [show (d : ℝ) = ∑ _i : Fin d, (1 : ℝ) by simp]
    apply sum_congr rfl
    intro i _
    simp only [Matrix.map_apply, hankel, Matrix.of_apply, eq_intCast, Complex.norm_intCast,
      zero_add]
    rcases hx (i.val + j.val) (by omega) with h | h <;> rw [h] <;> norm_num
  rw [Finset.prod_congr rfl fun j _ ↦ hcol j, prod_const, card_univ, Fintype.card_fin] at h
  have hna : (((hankel x 0 d).det.natAbs : ℕ) : ℝ) = |((hankel x 0 d).det : ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
  rw [hna]
  calc |((hankel x 0 d).det : ℝ)| ≤ Real.sqrt d ^ d := h
    _ = (d : ℝ) ^ ((d : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg d)]
        ring_nf

theorem map_rat_castHom_eq (P : ℚ[X]) : P.map (Rat.castHom ℂ) = P.map (algebraMap ℚ ℂ) := by
  congr 1

/-- Lemma `lem:bounded-block-arithmetic`. A regular monic rational recurrence of order `d ≥ 1`
on signs `x_0, …, x_{N-1}` with nonsingular initial Hankel matrix, and `σ₀ = N - 2d + 1 ≥ 1`:
if `2^{σ₀} > d^{d/2}` the recurrence is integral, and always
`log 𝓜(P) ≤ d log d / σ₀` (`eq:mahler-upper-bound`). -/
theorem bounded_block_arithmetic__sol (x : ℕ → ℤ) (P : ℚ[X]) (hP : P.Monic)
    (hd : 1 ≤ P.natDegree) (_hreg : P.coeff 0 ≠ 0) {N : ℕ} (hN : 2 * P.natDegree ≤ N)
    (hx : ∀ k, k < N → x k = 1 ∨ x k = -1)
    (hrec : PolynomialRecurrenceOn (fun k ↦ (x k : ℚ)) P 0 N)
    (hdet : (hankel x 0 P.natDegree).det ≠ 0) :
    ((P.natDegree : ℝ) ^ ((P.natDegree : ℝ) / 2) < 2 ^ (N - 2 * P.natDegree + 1) →
      ∃ Q : ℤ[X], Q.Monic ∧ Q.map (Int.castRingHom ℚ) = P) ∧
    Real.log (P.map (algebraMap ℚ ℂ)).mahlerMeasure ≤
      P.natDegree * Real.log P.natDegree / (N - 2 * P.natDegree + 1 : ℕ) := by
  set d := P.natDegree with hdd
  obtain ⟨hint, hmah⟩ := arithmetic_of_bounded_block x P hP (by omega) (s := 0) (L := N) hN
    (by simpa using hrec) hdet one_pos (fun k _ hk ↦ by
      rcases hx k (by omega) with h | h <;> simp [h])
  have hhad := hankel_det_abs_le_of_signs x (d := d) (N := N) (by omega) hx
  have hexp : N + 1 - 2 * d = N - 2 * d + 1 := by omega
  rw [hexp, map_rat_castHom_eq] at hmah
  rw [hexp] at hint
  refine ⟨fun hlt ↦ hint (hhad.trans_lt hlt), ?_⟩
  set σ := N - 2 * d + 1 with hσ
  have hσpos : (0 : ℝ) < σ := by positivity
  have hdet1 : 1 ≤ ‖((hankel x 0 d).det : ℂ)‖ := by
    rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs hdet
  have hMpos : 0 < (P.map (algebraMap ℚ ℂ)).mahlerMeasure :=
    mahlerMeasure_pos_of_ne_zero ((hP.map _).ne_zero)
  by_cases hd1 : d = 1
  · -- a recurrence of order one on signs has a root of modulus one
    have hPe : P = X + C (P.coeff 0) := hP.eq_X_add_C hd1
    have hr := hrec 0 le_rfl (by omega)
    rw [recurrenceValue_eq_sum (d := 2) _ _ _ (by
      rw [hPe]; compute_degree!)] at hr
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, zero_add] at hr
    have hc1 : P.coeff 1 = 1 := by rw [← hd1]; exact hP.coeff_natDegree
    rw [hc1, mul_one] at hr
    have hsq : ∀ k, k < N → (x k : ℚ) * x k = 1 := by
      intro k hk; rcases hx k hk with h | h <;> rw [h] <;> norm_num
    have hc : P.coeff 0 = -((x 1 : ℚ) * x 0) := by
      linear_combination (x 0 : ℚ) * hr - P.coeff 0 * hsq 0 (by omega)
    have habs : |P.coeff 0| = 1 := by
      rw [hc, abs_neg, abs_mul]
      rcases hx 0 (by omega) with h0 | h0 <;> rcases hx 1 (by omega) with h1 | h1 <;>
        rw [h0, h1] <;> norm_num
    have hM : (P.map (algebraMap ℚ ℂ)).mahlerMeasure = 1 := by
      rw [hPe, Polynomial.map_add, map_X, map_C, mahlerMeasure_X_add_C]
      simp only [eq_ratCast, Complex.norm_ratCast]
      rw [show (|P.coeff 0| : ℝ) = 1 by exact_mod_cast habs, max_self]
    rw [hM, Real.log_one, hd1]; simp
  · have hd2' : 2 ≤ d := by omega
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd2'
    have hb : (P.map (algebraMap ℚ ℂ)).mahlerMeasure ^ σ ≤ (2 * (d : ℝ)) ^ ((d : ℝ) / 2) := by
      refine hmah.trans ?_
      rw [one_pow, mul_one]
      exact div_le_self (by positivity) hdet1
    have hlog := Real.log_le_log (by positivity) hb
    rw [Real.log_pow, Real.log_rpow (by positivity)] at hlog
    have hkey : (d : ℝ) / 2 * Real.log (2 * d) ≤ d * Real.log d := by
      have : Real.log (2 * d) ≤ 2 * Real.log d := by
        rw [← Real.log_rpow (by positivity), Real.rpow_two]
        exact Real.log_le_log (by positivity) (by nlinarith)
      nlinarith [Nat.cast_nonneg (α := ℝ) d]
    rw [le_div_iff₀ hσpos]
    linarith

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.bounded_block_arithmetic__sol := @SymBoolFunc.bounded_block_arithmetic__sol
