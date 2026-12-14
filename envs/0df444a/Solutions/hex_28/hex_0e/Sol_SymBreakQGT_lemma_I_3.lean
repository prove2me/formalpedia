-- Prove2me | solution 1 for SymBreakQGT.lemma_I_3
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-14T05:55:25.784798+00:00
-- url     : https://prove2.me/submissions/5bf3f509-bfdc-420b-9a75-117d324499a1

import Definitions.hex_ac.hex_3b.Def_SymBreakQGT_QLAN

open Matrix SymBreakQGT
noncomputable section
namespace Horizontal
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

lemma noBlock (z : JMode μ → ℂ) (i j : d) (h : μ i = μ j) :
    coord e (Kgen μ e z) i j = 0 := by
  simp only [Kgen, map_sum, map_smul, map_sub, coord_unit, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  have hn : ¬(a.1.2 = i ∧ a.1.1 = j) := by
    rintro ⟨rfl, rfl⟩
    exact a.2.ne h
  have hn' : ¬(a.1.1 = i ∧ a.1.2 = j) := by
    rintro ⟨rfl, rfl⟩
    exact a.2.ne h.symm
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.single_apply, if_neg hn, if_neg hn',
    smul_zero, sub_zero]

lemma readMode (z : JMode μ → ℂ) (a : JMode μ) :
    coord e (Kgen μ e z) a.1.2 a.1.1 = (Real.sqrt (μ a.1.1 - μ a.1.2) : ℂ)⁻¹ * z a := by
  simp only [Kgen, map_sum, map_smul, map_sub, coord_unit, Matrix.sum_apply]
  have rev (b : JMode μ) : ¬(b.1.1 = a.1.2 ∧ b.1.2 = a.1.1) := by
    rintro ⟨h₁,h₂⟩
    have hb := b.2
    rw [h₁,h₂] at hb
    exact a.2.asymm hb
  rw [Fintype.sum_eq_single a]
  · simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.single_apply, if_neg (rev a),
      and_self, ↓reduceIte, mul_zero, sub_zero, smul_eq_mul, mul_one]
  · intro b hb
    have hn : ¬(b.1.2 = a.1.2 ∧ b.1.1 = a.1.1) :=
      fun h => hb (Subtype.ext (Prod.ext h.2 h.1))
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.single_apply, if_neg (rev b), if_neg hn,
      smul_zero, sub_zero]

omit [DecidableEq d] in
lemma skew (z : JMode μ → ℂ) : (Kgen μ e z)ᴴ = -Kgen μ e z := by
  have hb (u v : d → ℂ) : (ketbra u v)ᴴ = ketbra v u := by
    ext i j
    simp only [conjTranspose_apply, ketbra, Matrix.of_apply, star_mul, star_star]
  rw [Kgen, Matrix.conjTranspose_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [conjTranspose_smul, conjTranspose_sub, hb, Complex.conj_conj, star_inv₀,
    Complex.star_def, Complex.conj_ofReal, ← smul_neg, neg_sub]

lemma flip {X : Matrix d d ℂ} (hx : Xᴴ = -X) (i j : d) :
    star (coord e X i j) = -coord e X j i := by
  have h : (coord e X)ᴴ = -(coord e X) := by
    rw [← Matrix.star_eq_conjTranspose, ← map_star, Matrix.star_eq_conjTranspose, hx, map_neg]
  exact congrFun (congrFun h j) i

omit [DecidableEq d] [Fintype d] in
lemma gap (a : JMode μ) : (Real.sqrt (μ a.1.1 - μ a.1.2) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (sub_pos.mpr a.2)).ne'

end Horizontal
open Horizontal
-- Keep the names of the two state hypotheses in the published type.
set_option linter.unusedVariables false in
theorem solution {d : Type} [Fintype d] [DecidableEq d]
    (ρ₀ : Matrix d d ℂ) (hρ₀ : IsState ρ₀) (μ : d → ℝ)
    (e : OrthonormalBasis d ℂ (EuclideanSpace ℂ d)) (he : IsEigenDecomp ρ₀ μ e) :
    (∀ z : JMode μ → ℂ, (Kgen μ e z)ᴴ = -Kgen μ e z) ∧
    (∀ z w : JMode μ → ℂ, Kgen μ e (z + w) = Kgen μ e z + Kgen μ e w) ∧
    (∀ (t : ℝ) (z : JMode μ → ℂ), Kgen μ e ((t : ℂ) • z) = (t : ℂ) • Kgen μ e z) ∧
    (∀ z w : JMode μ → ℂ, Kgen μ e z = Kgen μ e w → z = w) ∧
    (∀ M : Matrix d d ℂ, (∃ z, Kgen μ e z = M) ↔ (Mᴴ = -M ∧ pinch μ e M = 0)) := by
  -- The argument only uses the ordered eigenvalue gaps and the orthonormal basis.
  refine ⟨skew μ e, ?_, ?_, ?_, ?_⟩
  · intro z w
    rw [Kgen, Kgen, Kgen, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Pi.add_apply, star_add, add_smul, add_sub_add_comm, smul_add]
  · intro t z
    rw [Kgen, Kgen, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, star_mul, show star (t : ℂ) = _ from Complex.conj_ofReal t,
      mul_comm (star (z a)) (t : ℂ), mul_smul, ← smul_sub]
    rw [smul_comm]
  · intro z w hw
    funext a
    apply mul_left_cancel₀ (inv_ne_zero (gap μ a))
    rw [← readMode μ e z, hw, readMode]
  · intro M
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨skew μ e z, (coord e).injective ?_⟩
      ext i j
      change coord e (pinch μ e (Kgen μ e z)) i j = coord e 0 i j
      rw [pinched, map_zero, Matrix.zero_apply]
      split
      · exact noBlock μ e z i j ‹_›
      · rfl
    · rintro ⟨ha, hp⟩
      let z : JMode μ → ℂ := fun a =>
        (Real.sqrt (μ a.1.1 - μ a.1.2) : ℂ) * coord e M a.1.2 a.1.1
      have lower (i j : d) (h : μ i < μ j) :
          coord e (Kgen μ e z) i j = coord e M i j := by
        let a : JMode μ := ⟨(j, i), h⟩
        exact (readMode μ e z a).trans (inv_mul_cancel_left₀ (gap μ a) _)
      refine ⟨z, (coord e).injective ?_⟩
      ext i j
      rcases lt_trichotomy (μ i) (μ j) with h|h|h
      · exact lower i j h
      · have hx := pinched μ e M i j
        rw [hp, map_zero, Matrix.zero_apply, if_pos h] at hx
        exact (noBlock μ e z i j h).trans hx
      · have hx := congrArg star (lower j i h)
        rw [flip e (skew μ e z), flip e ha] at hx
        exact neg_injective hx
