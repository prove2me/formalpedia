-- Prove2me | solution 1 for SymBreakQGT.proposition_I_1
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-14T06:24:13.242996+00:00
-- url     : https://prove2.me/submissions/1db4aa88-a155-410e-96bd-fd3834a6c98c

import Mathlib
import Definitions.hex_ac.hex_3b.Def_SymBreakQGT_QLAN


open Matrix SymBreakQGT

namespace LocalOrbit
variable {D : Type} [Fintype D] [DecidableEq D]

lemma trace_cfc (H : Matrix D D ℂ) (h : H.IsHermitian) (f : ℝ → ℝ) :
    (cfc f H).trace = ((∑ i, f (h.eigenvalues i) : ℝ) : ℂ) := by
  rw [h.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul, trace_diagonal,
    Complex.ofReal_sum]
  rfl

lemma traceNorm_hermitian (H : Matrix D D ℂ) (h : H.IsHermitian) :
    traceNorm H = ∑ i, |h.eigenvalues i| := by
  apply Complex.ofReal_injective
  rw [traceNorm, ← trace_cfc _ (isHermitian_conjTranspose_mul_self H) Real.sqrt, h.eq,
    ← sq H, ← cfc_pow_id (R := ℝ) H 2 h.isSelfAdjoint,
    ← cfc_comp Real.sqrt (fun x => x ^ 2) H h.isSelfAdjoint, trace_cfc H h]
  simp only [Function.comp_apply, Real.sqrt_sq_eq_abs]

lemma classical_distance {I : Type} [Fintype I] (x y : I → ℝ)
    (hx : ∑ i, x i ^ 2 = 1) (hy : ∑ i, y i ^ 2 = 1) :
    (∑ i, |x i ^ 2 - y i ^ 2|) ^ 2 ≤ 4 * (1 - (∑ i, x i * y i) ^ 2) := by
  simp only [sq_sub_sq (x _) (y _), abs_mul]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ (fun i => |x i + y i|)
    (fun i => |x i - y i|)).trans ?_
  simp only [sq_abs, add_sq, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    mul_assoc, ← Finset.mul_sum, hx, hy]
  exact le_of_eq (by ring)

omit [DecidableEq D] in
lemma row_sq (X : Matrix D D ℂ) (i : D) :
    (X * Xᴴ) i i = ((∑ j, ‖X i j‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.mul_apply, conjTranspose_apply, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_sum]

omit [DecidableEq D] in
lemma sum_sq (X : Matrix D D ℂ) (hX : (Xᴴ * X).trace = 1) :
    (∑ p : D × D, ‖X p.1 p.2‖ ^ 2) = 1 := by
  apply Complex.ofReal_injective
  rw [Fintype.sum_prod_type, Complex.ofReal_one, ← hX, Matrix.trace_mul_comm]
  simp only [Matrix.trace, Matrix.diag_apply, row_sq, Complex.ofReal_sum]

omit [DecidableEq D] in
lemma overlap_le (X Y : Matrix D D ℂ) :
    ‖(Xᴴ * Y).trace‖ ≤ ∑ p : D × D, ‖X p.1 p.2‖ * ‖Y p.1 p.2‖ := by
  rw [Fintype.sum_prod_type, Matrix.trace_mul_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, norm_star, mul_comm]

lemma distance_sharp (A B : Matrix D D ℂ)
    (ha : (Aᴴ * A).trace = 1) (hb : (Bᴴ * B).trace = 1) :
    traceNorm (A * Aᴴ - B * Bᴴ) ^ 2 ≤ 4 * (1 - ‖(Aᴴ * B).trace‖ ^ 2) := by
  let H := A * Aᴴ - B * Bᴴ
  have h : H.IsHermitian :=
    (isHermitian_mul_conjTranspose_self A).sub (isHermitian_mul_conjTranspose_self B)
  let U : Matrix D D ℂ := h.eigenvectorUnitary
  have hu : U * Uᴴ = 1 := Unitary.coe_mul_star_self h.eigenvectorUnitary
  have hinner (M N : Matrix D D ℂ) : (Uᴴ * M)ᴴ * (Uᴴ * N) = Mᴴ * N := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc U,
      hu, Matrix.one_mul]
  let X := Uᴴ * A
  let Y := Uᴴ * B
  have hd : X * Xᴴ - Y * Yᴴ = diagonal (fun i => (h.eigenvalues i : ℂ)) := by
    have e := h.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at e
    change Uᴴ * (A * Aᴴ - B * Bᴴ) * U = diagonal (fun i => (h.eigenvalues i : ℂ)) at e
    simpa only [X, Y, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_assoc] using e
  have hrow (i : D) :
      h.eigenvalues i = ∑ j, (‖X i j‖ ^ 2 - ‖Y i j‖ ^ 2) := by
    apply Complex.ofReal_injective
    rw [Finset.sum_sub_distrib, Complex.ofReal_sub, ← row_sq, ← row_sq, ← Matrix.sub_apply,
      hd, diagonal_apply_eq]
  have hD : traceNorm H ≤ ∑ p : D × D, |‖X p.1 p.2‖ ^ 2 - ‖Y p.1 p.2‖ ^ 2| := by
    rw [traceNorm_hermitian H h, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hrow]
    exact Finset.abs_sum_le_sum_abs _ _
  have hX : (Xᴴ * X).trace = 1 := by unfold X; rw [hinner, ha]
  have hY : (Yᴴ * Y).trace = 1 := by unfold Y; rw [hinner, hb]
  have hxy := overlap_le X Y
  rw [show Xᴴ * Y = Aᴴ * B from hinner A B] at hxy
  have hn : 0 ≤ traceNorm H := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  refine (pow_le_pow_left₀ hn hD 2).trans ((classical_distance
    (fun p : D × D => ‖X p.1 p.2‖) (fun p => ‖Y p.1 p.2‖) (sum_sq X hX) (sum_sq Y hY)).trans ?_)
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left
    (pow_le_pow_left₀ (norm_nonneg _) hxy 2) _) (by norm_num)

lemma distance (A B : Matrix D D ℂ) (ha : (Aᴴ * A).trace = 1) (hb : (Bᴴ * B).trace = 1) :
    traceNorm (A * Aᴴ - B * Bᴴ) ^ 2 ≤ 8 * (1 - ‖(Aᴴ * B).trace‖ ^ 2) := by
  linarith [distance_sharp A B ha hb, sq_nonneg (traceNorm (A * Aᴴ - B * Bᴴ))]

end LocalOrbit

open Matrix SymBreakQGT ShadowTomography.UpperBound
namespace LocalOrbit
variable {d : Type} [Fintype d] [DecidableEq d]
omit [DecidableEq d] in
lemma tensor_apply_mul {n : ℕ} (A : Fin n → Matrix d d ℂ)
    (P : Matrix (Fin n → d) (Fin n → d) ℂ)
    (hp : ∀ x y, P x y = ∏ j, A j (x j) (y j))
    (B : Matrix d d ℂ) (x y : Fin n → d) :
    (P * tensorPow B n) x y = ∏ j, (A j * B) (x j) (y j) := by
  simp only [Matrix.mul_apply, hp, tensorPow, ← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

omit [DecidableEq d] in
lemma tensor_mul (A B : Matrix d d ℂ) (n : ℕ) :
    tensorPow (A * B) n = tensorPow A n * tensorPow B n := by
  ext x y
  exact (tensor_apply_mul (fun _ => A) _ (fun _ _ => rfl) B x y).symm

omit [Fintype d] [DecidableEq d] in
lemma tensor_star (A : Matrix d d ℂ) (n : ℕ) :
    tensorPow (Aᴴ) n = (tensorPow A n)ᴴ := by
  ext x y
  simp [tensorPow, star_prod]

omit [DecidableEq d] in
lemma trace_pow (A : Matrix d d ℂ) (n : ℕ) :
    (tensorPow A n).trace = A.trace ^ n := by
  have h := Finset.prod_univ_sum (κ := fun _ : Fin n => d) (fun _ => Finset.univ)
    (fun _ i => A i i)
  rw [Fintype.piFinset_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  exact h.symm

lemma amplification (A B : Matrix d d ℂ) (ha : (Aᴴ * A).trace = 1) (hb : (Bᴴ * B).trace = 1) (n : ℕ) :
    traceNorm (tensorPow (A * Aᴴ) n - tensorPow (B * Bᴴ) n)^2 ≤
      4 * n * (1 - ‖(Aᴴ * B).trace‖ ^ 2) := by
  have he (A B : Matrix d d ℂ) :
      ((tensorPow A n)ᴴ * tensorPow B n).trace = (Aᴴ * B).trace ^ n := by
    rw [← tensor_star, ← tensor_mul, trace_pow]
  rw [tensor_mul, tensor_mul, tensor_star, tensor_star]
  have h := distance_sharp (tensorPow A n) (tensorPow B n)
    (by rw [he, ha, one_pow]) (by rw [he, hb, one_pow])
  rw [he, norm_pow, pow_right_comm] at h
  have hm := one_add_mul_le_pow
    (show (-2:ℝ) ≤ ‖(Aᴴ * B).trace‖ ^ 2 - 1 by linarith [sq_nonneg ‖(Aᴴ * B).trace‖]) n
  rw [add_sub_cancel] at hm
  linarith
end LocalOrbit


namespace LocalOrbit
open Matrix SymBreakQGT
open scoped Matrix.Norms.L2Operator

variable {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]

open scoped Matrix.Norms.Operator in
omit [Nonempty d] in
lemma exp_unitary (A : Matrix d d ℂ) (ha : Aᴴ = -A) :
    (NormedSpace.exp A)ᴴ * NormedSpace.exp A = 1 := by
  rw [← Matrix.star_eq_conjTranspose, NormedSpace.star_exp, Matrix.star_eq_conjTranspose,
    ha]
  have h := NormedSpace.exp_add_of_commute (Commute.refl A).neg_left
  rw [neg_add_cancel] at h
  exact h.symm.trans NormedSpace.exp_zero

lemma exp_norm_skew (A : Matrix d d ℂ) (ha : Aᴴ = -A) :
    ‖NormedSpace.exp A‖ = 1 := by
  have h : ‖NormedSpace.exp A‖ * ‖NormedSpace.exp A‖ = 1 := by
    rw [← CStarRing.norm_star_mul_self, Matrix.star_eq_conjTranspose,
      exp_unitary A ha, norm_one]
  nlinarith [norm_nonneg (NormedSpace.exp A)]

lemma exp_lipschitz_skew (A : Matrix d d ℂ) (ha : Aᴴ = -A) :
    ‖NormedSpace.exp A - 1‖ ≤ ‖A‖ := by
  have h : ‖NormedSpace.exp ((1:ℝ) • A) - NormedSpace.exp ((0:ℝ) • A)‖ ≤ ‖A‖ := by
    refine norm_image_sub_le_of_norm_deriv_le_segment_01'
      (f := fun t : ℝ => NormedSpace.exp (t • A))
      (f' := fun t : ℝ => NormedSpace.exp (t • A) * A)
      (fun t _ => (hasDerivAt_exp_smul_const A t).hasDerivWithinAt) ?_
    intro t _
    refine (norm_mul_le _ _).trans ?_
    rw [exp_norm_skew (t • A) (by rw [Matrix.conjTranspose_smul, star_trivial, ha, smul_neg]),
      one_mul]
  simpa using h

lemma exp_remainder_skew (A : Matrix d d ℂ) (ha : Aᴴ = -A) :
    ‖NormedSpace.exp A - 1 - A‖ ≤ ‖A‖^2 := by
  let f (t : ℝ) := NormedSpace.exp (t • A) - t • A
  have h : ‖f 1 - f 0‖ ≤ ‖A‖^2 := by
    refine norm_image_sub_le_of_norm_deriv_le_segment_01'
      (f' := fun t : ℝ => NormedSpace.exp (t • A) * A - A) ?_ ?_
    · intro t _
      simpa only [one_smul] using! ((hasDerivAt_exp_smul_const A t).sub
        ((hasDerivAt_id' t).smul_const A)).hasDerivWithinAt (s := Set.Icc 0 1)
    · intro t ht
      rw [show NormedSpace.exp (t • A) * A - A =
        (NormedSpace.exp (t • A) - 1) * A by rw [Matrix.sub_mul, Matrix.one_mul]]
      refine (norm_mul_le _ _).trans ?_
      rw [sq]
      refine mul_le_mul_of_nonneg_right ((exp_lipschitz_skew (t • A)
        (by rw [Matrix.conjTranspose_smul, star_trivial, ha, smul_neg])).trans ?_) (norm_nonneg _)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2.le
  simpa only [f, one_smul, zero_smul, NormedSpace.exp_zero, sub_zero, sub_right_comm] using h

theorem split_exp (A B : Matrix d d ℂ) (ha : Aᴴ = -A) (hb : Bᴴ = -B) :
    ‖NormedSpace.exp (A + B) - NormedSpace.exp A * NormedSpace.exp B‖ ≤
      20 * (‖A‖ + ‖B‖)^2 := by
  have he : NormedSpace.exp (A+B) - NormedSpace.exp A * NormedSpace.exp B =
      (NormedSpace.exp (A+B) - 1 - (A+B)) - (NormedSpace.exp A - 1 - A) -
      (NormedSpace.exp B - 1 - B) - (NormedSpace.exp A - 1) * (NormedSpace.exp B - 1) := by
    noncomm_ring
  have hsum := exp_remainder_skew (A+B) (by rw [Matrix.conjTranspose_add, ha, hb, neg_add])
  have hp := (norm_mul_le _ _).trans (mul_le_mul (exp_lipschitz_skew A ha)
    (exp_lipschitz_skew B hb) (norm_nonneg _) (norm_nonneg _))
  rw [he]
  have h₁ := (norm_sub_le _ _).trans (add_le_add hsum (exp_remainder_skew A ha))
  have h₂ := (norm_sub_le _ _).trans (add_le_add h₁ (exp_remainder_skew B hb))
  refine (norm_sub_le _ _).trans ((add_le_add h₂ hp).trans ?_)
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le A B) 2,
    mul_nonneg (norm_nonneg A) (norm_nonneg B)]

end LocalOrbit


set_option autoImplicit false
open Matrix SymBreakQGT
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace LocalOrbit

open scoped MatrixOrder in
lemma overlap {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
    (ρ : Matrix d d ℂ) (hr : IsState ρ) :
    ∃ (B : Matrix d d ℂ) (C : ℝ), 0 ≤ C ∧ B * Bᴴ = ρ ∧ (Bᴴ * B).trace = 1 ∧
      ∀ U W : Matrix d d ℂ, Uᴴ * U = 1 → Wᴴ * W = 1 →
        1 - ‖((U * B)ᴴ * (W * B)).trace‖ ^ 2 ≤ C * ‖U - W‖ ^ 2 := by
  obtain ⟨A,hA⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hr.1.nonneg
  let B := Aᴴ
  have hB : B * Bᴴ = ρ := by
    unfold B
    rw [conjTranspose_conjTranspose]
    exact hA.symm
  have htr : (Bᴴ * B).trace = 1 := by rw [trace_mul_comm, hB, hr.2]
  let L := (traceLinearMap d ℂ ℂ).toContinuousLinearMap
  refine ⟨B, ‖L‖ * ‖B‖^2, by positivity, hB, htr, ?_⟩
  intro U W hU hW
  have hunit (V : Matrix d d ℂ) (hV : Vᴴ * V = 1) :
      ((V * B)ᴴ * (V * B)).trace = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV, Matrix.one_mul, htr]
  let Y := (U-W) * B
  let z := ((U * B)ᴴ * (W * B)).trace
  have hid : (Yᴴ * Y).trace.re = 2 - 2 * z.re := by
    have hzw : ((W * B)ᴴ * (U * B)).trace = star z := by
      unfold z
      rw [← trace_conjTranspose, conjTranspose_mul (U * B)ᴴ (W * B), conjTranspose_conjTranspose]
    unfold Y
    rw [Matrix.sub_mul, conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      trace_sub, trace_sub, trace_sub, hunit U hU, hunit W hW, hzw]
    change (1 - z - (star z - 1)).re = _
    simp only [Complex.sub_re, Complex.one_re, Complex.star_def, Complex.conj_re]
    ring
  calc
    _ ≤ (Yᴴ * Y).trace.re := by
      rw [hid]
      change 1 - ‖z‖^2 ≤ _
      nlinarith [Complex.re_le_norm z, sq_nonneg (‖z‖ - 1)]
    _ ≤ ‖(Yᴴ * Y).trace‖ := Complex.re_le_norm _
    _ ≤ ‖L‖ * ‖Yᴴ * Y‖ := L.le_opNorm _
    _ ≤ ‖L‖ * (‖Y‖ * ‖Y‖) := by
      gcongr
      simpa only [Matrix.l2_opNorm_conjTranspose] using norm_mul_le Yᴴ Y
    _ ≤ ‖L‖ * (‖U-W‖ * ‖B‖ * (‖U-W‖ * ‖B‖)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_self_le_mul_self (norm_nonneg Y) (norm_mul_le (U-W) B)) (norm_nonneg _)
    _ = _ := by ring

end LocalOrbit


open Matrix SymBreakQGT
noncomputable section
namespace LocalOrbit
variable {d : Type} [Fintype d] [DecidableEq d]
    (μ : d → ℝ) (e : OrthonormalBasis d ℂ (EuclideanSpace ℂ d))

def basisU : unitary (Matrix d d ℂ) :=
  ⟨_, (EuclideanSpace.basisFun d ℂ).toMatrix_orthonormalBasis_mem_unitary e⟩

lemma basisU_apply (i j : d) : (basisU e).val i j = (e j).ofLp i := by
  simp only [basisU, Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr]

def coord := Unitary.conjStarAlgAut ℂ (Matrix d d ℂ) (star (basisU e))

lemma coord_apply (X : Matrix d d ℂ) (i j : d) :
    coord e X i j = braket (e i).ofLp X (e j).ofLp := by
  rw [coord, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose, Matrix.mul_assoc]
  simp only [braket, Matrix.mul_apply, Matrix.conjTranspose_apply, basisU_apply,
    dotProduct, Matrix.mulVec, Pi.star_apply]

lemma coord_unit (i j : d) :
    coord e (ketbra (e i).ofLp (e j).ofLp) = Matrix.single i j 1 := by
  let U := basisU e
  have hu : U.valᴴ * U.val = 1 := U.property.1
  have he : ketbra (e i).ofLp (e j).ofLp = U.val * Matrix.single i j 1 * U.valᴴ := by
    ext k l
    simp [ketbra, U, Matrix.mul_apply, Matrix.single_apply, basisU_apply, ite_and]
  rw [he, coord, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose]
  change U.valᴴ * (U.val * Matrix.single i j 1 * U.valᴴ) * U.val = _
  rw [Matrix.mul_assoc _ _ U.val, Matrix.mul_assoc _ _ U.val, hu, Matrix.mul_one,
    ← Matrix.mul_assoc, hu, Matrix.one_mul]

lemma pinched (X : Matrix d d ℂ) (i j : d) :
    coord e (pinch μ e X) i j = if μ i = μ j then coord e X i j else 0 := by
  simp only [pinch, map_sum, apply_ite (coord e), map_zero, map_smul, coord_unit, Matrix.sum_apply]
  rw [Fintype.sum_eq_single i]
  · rw [Fintype.sum_eq_single j]
    · split <;> simp [coord_apply]
    · intro l hl
      split <;> simp [hl]
  · intro k hk
    refine Finset.sum_eq_zero fun l _ => ?_
    split <;> simp [hk]

open scoped ComplexOrder Matrix.Norms.L2Operator

lemma commute_pinch {ρ : Matrix d d ℂ} (he : IsEigenDecomp ρ μ e) (A : Matrix d d ℂ) :
    Commute (pinch μ e A) ρ := by
  have hd : coord e ρ = diagonal fun i => (μ i : ℂ) := by
    rw [he]
    simp only [map_sum, map_smul, coord_unit]
    ext i j
    rw [Matrix.sum_apply, Fintype.sum_eq_single i]
    · simp [Matrix.single_apply, Matrix.diagonal_apply]
    · intro k hk
      simp [hk]
  apply (show Function.Injective (coord e) from (coord e).injective)
  rw [map_mul, map_mul, hd]
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, pinched]
  split
  · rename_i h
    rw [h, mul_comm]
  · simp

lemma anti_pinch (A : Matrix d d ℂ) (hA : Aᴴ = -A) : (pinch μ e A)ᴴ = -pinch μ e A := by
  have h (B : Matrix d d ℂ) : coord e Bᴴ = (coord e B)ᴴ := map_star (coord e) B
  apply (show Function.Injective (coord e) from (coord e).injective)
  rw [h, map_neg]
  ext i j
  have hs : (coord e A)ᴴ = -coord e A := by rw [← h, hA, map_neg]
  rw [Matrix.conjTranspose_apply, Matrix.neg_apply, pinched, pinched]
  by_cases hij : μ i = μ j
  · rw [if_pos hij, if_pos hij.symm]
    exact congrArg (fun M : Matrix d d ℂ => M i j) hs
  · simp [hij, Ne.symm hij]

def vertical : Matrix d d ℂ →ₗ[ℝ] Matrix d d ℂ where
  toFun := pinch μ e
  map_add' X Y := by
    apply (show Function.Injective (coord e) from (coord e).injective)
    rw [map_add]
    ext i j
    rw [pinched, Matrix.add_apply, pinched, pinched, map_add, Matrix.add_apply]
    split <;> simp
  map_smul' r X := by
    simp only [RingHom.id_apply]
    change pinch μ e ((r : ℂ) • X) = (r : ℂ) • pinch μ e X
    apply (show Function.Injective (coord e) from (coord e).injective)
    rw [map_smul]
    ext i j
    rw [pinched, Matrix.smul_apply, pinched, map_smul, Matrix.smul_apply]
    split <;> simp

lemma scaled (n : ℕ) (X : Matrix d d ℂ) :
    unitaryN n X = NormedSpace.exp (((Real.sqrt n)⁻¹ : ℝ) • X) := by
  unfold unitaryN
  have hx : (((n : ℝ) : ℂ) ^ (-(1/2 : ℝ))) = (((Real.sqrt n)⁻¹ : ℝ) : ℂ) := by
    let a : NNReal := ⟨n, Nat.cast_nonneg _⟩
    change (algebraMap NNReal ℂ a) ^ (-(1/2 : ℝ)) = _
    rw [CFC.rpow_algebraMap]
    change (((a ^ (-(1/2 : ℝ)) : NNReal) : ℝ) : ℂ) = _
    rw [NNReal.coe_rpow, Real.sqrt_eq_rpow, Real.rpow_neg (by positivity)]
    rfl
  rw [hx]
  rfl
end LocalOrbit


open Matrix SymBreakQGT Filter ShadowTomography.UpperBound
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace LocalOrbit
variable {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

lemma product_bound (ρ : Matrix d d ℂ) (hr : IsState ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U W : Matrix d d ℂ) (n : ℕ), Uᴴ * U = 1 → Wᴴ * W = 1 →
    traceNorm (tensorPow (conjBy U ρ) n - tensorPow (conjBy W ρ) n) ≤
      C * Real.sqrt n * ‖U-W‖ := by
  obtain ⟨B,c,hc,hB,htr,h⟩ := overlap ρ hr
  refine ⟨2 * Real.sqrt c, by positivity, ?_⟩
  intro U W n hU hW
  have hu (T : Matrix d d ℂ) (ht : Tᴴ * T = 1) : ((T*B)ᴴ * (T*B)).trace = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Tᴴ, ht, Matrix.one_mul, htr]
  have hid (T : Matrix d d ℂ) : conjBy T ρ = T*B * (T*B)ᴴ := by
    rw [conjBy, ← hB, conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [hid U, hid W]
  apply le_of_sq_le_sq _ (by positivity)
  have ha := amplification (U*B) (W*B) (hu U hU) (hu W hW) n
  refine ha.trans ((mul_le_mul_of_nonneg_left (h U W hU hW) (by positivity : (0:ℝ) ≤ 4*n)).trans_eq ?_)
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hc, Real.sq_sqrt (by positivity)]
  ring

lemma orbit (ρ : Matrix d d ℂ) (hr : IsState ρ)
    (μ : d → ℝ) (e : OrthonormalBasis d ℂ (EuclideanSpace ℂ d)) (he : IsEigenDecomp ρ μ e)
    (K : V →ₗ[ℝ] Matrix d d ℂ) (hK : ∀ v, (K v)ᴴ = -K v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → ∀ v : V,
      traceNorm (tensorPow (conjBy (unitaryN n (K v)) ρ) n -
        tensorPow (conjBy (unitaryN n (K v - pinch μ e (K v))) ρ) n) ≤
          C * ‖v‖ ^ 2 / Real.sqrt n := by
  obtain ⟨c,hc,h⟩ := product_bound ρ hr
  let P := (vertical μ e).comp K
  let Q := K - P
  let D := ‖Q.toContinuousLinearMap‖ + ‖P.toContinuousLinearMap‖
  have hd : 0 ≤ D := by unfold D; positivity
  refine ⟨c * 20 * D^2, by positivity, ?_⟩
  intro n hn v
  let t : ℝ := (Real.sqrt n)⁻¹
  have ht : 0 < t := by unfold t; positivity
  let A := t • (K v - pinch μ e (K v))
  let B := t • pinch μ e (K v)
  have hAB : A+B = t • K v := by unfold A B; rw [← smul_add, sub_add_cancel]
  have hp := anti_pinch μ e (K v) (hK v)
  have ha : Aᴴ = -A := by
    unfold A
    rw [conjTranspose_smul, star_trivial, conjTranspose_sub, hp, hK, ← neg_sub', smul_neg]
  have hb : Bᴴ = -B := by
    unfold B
    rw [conjTranspose_smul, star_trivial, hp, smul_neg]
  have hB := exp_unitary B hb
  have hu := exp_unitary (A+B) (by rw [conjTranspose_add, ha, hb, neg_add])
  have hw : (NormedSpace.exp A * NormedSpace.exp B)ᴴ * (NormedSpace.exp A * NormedSpace.exp B) = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (NormedSpace.exp A)ᴴ,
      exp_unitary A ha, Matrix.one_mul, hB]
  have hcom : Commute (NormedSpace.exp B) ρ := ((commute_pinch μ e he (K v)).smul_left t).exp_left
  have hid : conjBy (NormedSpace.exp A * NormedSpace.exp B) ρ = conjBy (NormedSpace.exp A) ρ := by
    have hB' := mul_eq_one_comm.mp hB
    rw [conjBy, conjTranspose_mul, Matrix.mul_assoc _ (NormedSpace.exp B) ρ,
      hcom.eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ (NormedSpace.exp B),
      hB', Matrix.mul_one, conjBy]
  have hh := h _ _ n hu hw
  rw [hid] at hh
  rw [scaled, scaled, ← hAB]
  have hnorm : ‖A‖ + ‖B‖ ≤ t * (D * ‖v‖) := by
    change ‖t • Q v‖ + ‖t • P v‖ ≤ _
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ht.le, ← mul_add]
    unfold D
    rw [add_mul]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (Q.toContinuousLinearMap.le_opNorm v) (P.toContinuousLinearMap.le_opNorm v)) ht.le
  refine hh.trans ((mul_le_mul_of_nonneg_left ((split_exp A B ha hb).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hnorm 2) (by norm_num : (0:ℝ) ≤ 20)))
      (by positivity : (0:ℝ) ≤ c * Real.sqrt n)).trans_eq ?_)
  unfold t
  field_simp
end LocalOrbit
open LocalOrbit
theorem solution {d : Type} [Fintype d] [DecidableEq d]
    (ρ₀ : Matrix d d ℂ) (hρ₀ : IsState ρ₀) (μ : d → ℝ)
    (e : OrthonormalBasis d ℂ (EuclideanSpace ℂ d)) (he : IsEigenDecomp ρ₀ μ e)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (K : V →ₗ[ℝ] Matrix d d ℂ) (hK : ∀ v, (K v)ᴴ = -K v) :
    let ρK : V → ℕ → Matrix d d ℂ := fun v n => conjBy (unitaryN n (K v)) ρ₀
    let ρKh : V → ℕ → Matrix d d ℂ := fun v n => conjBy (unitaryN n (K v - pinch μ e (K v))) ρ₀
    (∃ CK : ℝ, ∀ n : ℕ, 0 < n → ∀ v : V,
      traceNorm (ShadowTomography.UpperBound.tensorPow (ρK v n) n - ShadowTomography.UpperBound.tensorPow (ρKh v n) n) ≤ CK * ‖v‖ ^ 2 / Real.sqrt n) ∧
    (∀ ε : ℝ, ε < 1 / 4 → ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ v : V, ‖v‖ ≤ (n : ℝ) ^ ε →
      traceNorm (ShadowTomography.UpperBound.tensorPow (ρK v n) n - ShadowTomography.UpperBound.tensorPow (ρKh v n) n) ≤
        C * (n : ℝ) ^ (-(1 / 2 : ℝ) + 2 * ε)) := by
  intro ρK ρKh
  have hn : Nonempty d := by
    by_contra h
    have := hρ₀.2
    let _ : IsEmpty d := not_nonempty_iff.mp h
    simp [Matrix.trace] at this
  obtain ⟨c,hc,h⟩ := orbit ρ₀ hρ₀ μ e he K hK
  refine ⟨⟨c, h⟩, fun ε _ => ⟨c, ?_⟩⟩
  filter_upwards [eventually_gt_atTop 0] with n hn'
  intro v hv
  have hpos : 0 < (n : ℝ) := by exact_mod_cast hn'
  refine (h n hn' v).trans ?_
  calc
    _ ≤ c * ((n : ℝ)^ε)^2 / Real.sqrt n := by gcongr
    _ = _ := by
      rw [Real.rpow_add hpos, Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow,
        mul_comm (2:ℝ), show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_mul_natCast hpos.le]
      ring
