-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.InHHClassFin.Frame.Jt_blocks
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:55:23.906575+00:00
-- url     : https://prove2.me/submissions/ac61e6b1-032a-4338-828b-0b48cf1e8cb6

import Definitions.hex_62.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianClassFiniteness_Development
import Definitions.hex_6f.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianClassFiniteness_HformSumRight
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open NumberField Matrix Formalism.UG PI.InHHClassFin
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.InHHClassFin

section
variable {I : Formalism.MainNotions.S.AutInst} {S : Set (Fin I.n → I.E)}

theorem aux_entry (fr : Frame I S) (i j : Fin fr.m ⊕ Fin fr.k) :
    fr.Jt i j = hform (starRingEnd I.E) I.J (fun x => fr.B x i) (fun x => fr.B x j) := by
  unfold PI.UnitaryGroupMassFormula.InHHClassFin.Frame.Jt Formalism.UG.hform Formalism.UG.cT
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem aux_12 (fr : Frame I S) : fr.Jt.toBlocks₁₂ = 0 := by
  ext i j
  show fr.Jt (Sum.inl i) (Sum.inr j) = 0
  rw [aux_entry]
  have key : ∀ v ∈ Submodule.span I.E S,
      hform (starRingEnd I.E) I.J v (fun x => fr.B x (Sum.inr j)) = 0 := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem s hs => exact fr.orth s hs j
    | zero => unfold Formalism.UG.hform; simp
    | add a b _ _ ha hb =>
      unfold Formalism.UG.hform at ha hb ⊢
      simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, ha, hb, add_zero]
    | smul c a _ ha =>
      unfold Formalism.UG.hform at ha ⊢
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]
      simp only [mul_assoc] at ha
      have z : ∑ x, (starRingEnd I.E) (a x) * ∑ y, I.J x y * fr.B y (Sum.inr j) = 0 := by
        simp only [Finset.mul_sum]; exact ha
      simp only [← Finset.mul_sum]
      rw [z, mul_zero]
  exact key _ (fr.col_span i)

theorem aux_herm (fr : Frame I S) : (fr.Jt).map (starRingEnd I.E) = (fr.Jt)ᵀ := by
  have hJ : (I.J.map (starRingEnd I.E))ᵀ = I.J := I.J_herm
  have hJ' : I.J.map (starRingEnd I.E) = I.Jᵀ := by
    have := congrArg Matrix.transpose hJ
    rwa [Matrix.transpose_transpose] at this
  unfold PI.UnitaryGroupMassFormula.InHHClassFin.Frame.Jt Formalism.UG.cT
  have inv : (fr.B.map (starRingEnd I.E)).map (starRingEnd I.E) = fr.B := by
    ext a b; exact starRingEnd_self_apply _
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, inv, hJ', Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.mul_assoc]

theorem aux_blocks (fr : Frame I S) : fr.Jt = Matrix.fromBlocks fr.Jt.toBlocks₁₁ 0 0 fr.J' := by
  have h12 := aux_12 fr
  have h21 : fr.Jt.toBlocks₂₁ = 0 := by
    ext j i
    have h := congrFun (congrFun (aux_herm fr) (Sum.inl i)) (Sum.inr j)
    have z : fr.Jt (Sum.inl i) (Sum.inr j) = 0 := congrFun (congrFun h12 i) j
    rw [Matrix.map_apply, z, map_zero, Matrix.transpose_apply] at h
    exact h.symm
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks fr.Jt]
  rw [h12, h21]
  rfl

theorem aux_det (fr : Frame I S) : fr.Jt.toBlocks₁₁.det ≠ 0 ∧ fr.J'.det ≠ 0 := by
  have card : Fintype.card (Fin fr.m ⊕ Fin fr.k) = Fintype.card (Fin I.n) :=
    by
    have e := (Matrix.toLin'OfInv fr.mul_inv fr.inv_mul).finrank_eq
    simp only [Module.finrank_fintype_fun_eq_card] at e
    exact e.symm
  let e : (Fin fr.m ⊕ Fin fr.k) ≃ Fin I.n := Fintype.equivOfCardEq card
  set B' : Matrix (Fin I.n) (Fin I.n) I.E := fr.B.submatrix id e.symm with hB'
  have hu : B' * fr.Bi.submatrix e.symm id = 1 := by
    rw [hB', Matrix.submatrix_mul_equiv, fr.mul_inv, Matrix.submatrix_id_id]
  have dB : B'.det ≠ 0 := by
    intro h
    have := congrArg Matrix.det hu
    rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  have eq : fr.Jt.submatrix e.symm e.symm = ((B'.map (starRingEnd I.E))ᵀ * I.J) * B' := by
    unfold PI.UnitaryGroupMassFormula.InHHClassFin.Frame.Jt Formalism.UG.cT
    rfl
  have dJ : fr.Jt.det ≠ 0 := by
    rw [← Matrix.det_submatrix_equiv_self e.symm, eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    have : (B'.map (starRingEnd I.E)).det = starRingEnd I.E B'.det := (RingHom.map_det (starRingEnd I.E) B').symm
    rw [this]
    exact mul_ne_zero (mul_ne_zero ((_root_.map_ne_zero _).mpr dB) I.J_det) dB
  rw [aux_blocks fr, Matrix.det_fromBlocks_zero₁₂] at dJ
  exact mul_ne_zero_iff.mp dJ
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.UG PI.InHHClassFin
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.InHHClassFin
variable {I : Formalism.MainNotions.S.AutInst} {S : Set (Fin I.n → I.E)}
theorem _root_.solution (fr : Frame I S) : fr.Jt = Matrix.fromBlocks fr.Jt.toBlocks₁₁ 0 0 fr.J'  := by
  exact aux_blocks fr

