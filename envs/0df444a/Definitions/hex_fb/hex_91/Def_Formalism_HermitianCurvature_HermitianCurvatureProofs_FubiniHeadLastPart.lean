-- Prove2me | Definitions.hex_fb.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FubiniHeadLastPart
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_FubiniHeadLastPart
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T09:02:26.096683+00:00
-- url     : https://prove2.me/theorems/fb919e6d-05b1-5e87-9d47-26b29f7d2459
-- title:
--   Fubini Head Last Part
-- statement:
--   Definitions and structural lemmas for Fubini Head Last Part, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FubiniHeadLastPart.lean

import Definitions.hex_5d.hex_02.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KloostDensOfParts
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_84.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Block3MulBlocks
import Definitions.hex_2a.hex_f9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopCellsOfParts
import Theorems.hex_3d.hex_8b.Thm_Formalism_FourierDecayAlt_P_B1_core
import Theorems.hex_db.hex_61.Thm_Formalism_FourierDecayAlt_P_B2x5_shear
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_c7.hex_aa.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_left
import Theorems.hex_b4.hex_e9.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_right
import Theorems.hex_f6.hex_f7.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_core
import Theorems.hex_a9.hex_99.Thm_Formalism_FourierDecayAlt_P_Dx1_Rel_core
import Theorems.hex_77.hex_c8.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_core
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_b6.hex_78.Thm_Formalism_FourierDecayAlt_P_Ux2_permutationMatrix_mul_symm
import Theorems.hex_64.hex_06.Thm_Formalism_FourierDecayAlt_P_Ux2_permutationMatrix_symm_mul
import Theorems.hex_72.hex_03.Thm_Formalism_FourierDecayAlt_P_Ux3_det_lowW
import Theorems.hex_81.hex_f8.Thm_Formalism_FourierDecayAlt_P_Ux3_det_upper
import Theorems.hex_21.hex_c8.Thm_Formalism_FourierDecayAlt_P_Ux6_det_lowW
import Theorems.hex_3f.hex_1c.Thm_Formalism_FourierDecayAlt_P_Ux6_det_upper
import Theorems.hex_67.hex_27.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_core
import Theorems.hex_e3.hex_74.Thm_PI_QnCovHatW_swap4
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] PI.QnWCellW.cN_val


set_option autoImplicit false
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
namespace Formalism.FourierDecayAlt.P.PBJ.Fub
variable {p s : ℕ}
def sigQ (σh : Equiv.Perm (Fin p)) (σb : Equiv.Perm (Fin s)) : Equiv.Perm (Fin (p + s)) :=
  (finSumFinEquiv.symm.trans (Equiv.sumCongr σh σb)).trans finSumFinEquiv
section perm
variable (σh : Equiv.Perm (Fin p)) (σb : Equiv.Perm (Fin s))
theorem sigQ_castAdd (i : Fin p) : sigQ σh σb (Fin.castAdd s i) = Fin.castAdd s (σh i) := by simp [sigQ]
theorem sigQ_natAdd (i : Fin s) : sigQ σh σb (Fin.natAdd p i) = Fin.natAdd p (σb i) := by simp [sigQ]
theorem sigQ_symm_castAdd (i : Fin p) : (sigQ σh σb).symm (Fin.castAdd s i) = Fin.castAdd s (σh.symm i) := by
  rw [Equiv.symm_apply_eq, sigQ_castAdd, Equiv.apply_symm_apply]
theorem sigQ_symm_natAdd (i : Fin s) : (sigQ σh σb).symm (Fin.natAdd p i) = Fin.natAdd p (σb.symm i) := by
  rw [Equiv.symm_apply_eq, sigQ_natAdd, Equiv.apply_symm_apply]
end perm
def dQ (dh : Fin p → ℂ) (db : Fin s → ℂ) : Fin (p + s) → ℂ := Fin.addCases dh db
section index
variable (σh : Equiv.Perm (Fin p)) (σb : Equiv.Perm (Fin s))
def lwIn : (U.LW σh ⊕ (Fin s × Fin p)) ⊕ U.LW σb → U.LW (sigQ σh σb)
  | Sum.inl (Sum.inl q) => ⟨(Fin.castAdd s q.1.1, Fin.castAdd s q.1.2), by
      refine ⟨q.2.1, ?_⟩
      show (sigQ σh σb).symm (Fin.castAdd s q.1.2) < (sigQ σh σb).symm (Fin.castAdd s q.1.1)
      rw [sigQ_symm_castAdd, sigQ_symm_castAdd]; exact q.2.2⟩
  | Sum.inl (Sum.inr (i, j)) => ⟨(Fin.natAdd p i, Fin.castAdd s j), by
      refine ⟨show j.val < p + i.val by omega, ?_⟩
      show (sigQ σh σb).symm (Fin.castAdd s j) < (sigQ σh σb).symm (Fin.natAdd p i)
      rw [sigQ_symm_castAdd, sigQ_symm_natAdd]
      show (σh.symm j).val < p + (σb.symm i).val
      have := (σh.symm j).isLt; omega⟩
  | Sum.inr q => ⟨(Fin.natAdd p q.1.1, Fin.natAdd p q.1.2), by
      refine ⟨show p + q.1.2.val < p + q.1.1.val by have : q.1.2.val < q.1.1.val := q.2.1; omega, ?_⟩
      show (sigQ σh σb).symm (Fin.natAdd p q.1.2) < (sigQ σh σb).symm (Fin.natAdd p q.1.1)
      rw [sigQ_symm_natAdd, sigQ_symm_natAdd]
      show p + (σb.symm q.1.2).val < p + (σb.symm q.1.1).val
      have : (σb.symm q.1.2).val < (σb.symm q.1.1).val := q.2.2; omega⟩
theorem lwIn_bij : Function.Bijective (lwIn σh σb) := by
  constructor
  · rintro ((⟨⟨a, b⟩, h⟩ | ⟨i, j⟩) | ⟨⟨a, b⟩, h⟩) ((⟨⟨a', b'⟩, h'⟩ | ⟨i', j'⟩) | ⟨⟨a', b'⟩, h'⟩) e <;>
      simp only [lwIn, Subtype.mk.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd] at e
    all_goals first
      | omega
      | (have e1 : a = a' := Fin.ext (by omega)
         have e2 : b = b' := Fin.ext (by omega)
         subst e1 e2; rfl)
      | (have e1 : i = i' := Fin.ext (by omega)
         have e2 : j = j' := Fin.ext (by omega)
         subst e1 e2; rfl)
  · rintro ⟨⟨a, b⟩, hab, hs⟩
    induction a using Fin.addCases with
    | left i =>
      induction b using Fin.addCases with
      | left j =>
        rw [sigQ_symm_castAdd, sigQ_symm_castAdd] at hs
        exact ⟨Sum.inl (Sum.inl ⟨(i, j), hab, hs⟩), rfl⟩
      | right j => exfalso; rw [Fin.lt_def] at hab; simp only [Fin.val_natAdd, Fin.val_castAdd] at hab; omega
    | right i =>
      induction b using Fin.addCases with
      | left j => exact ⟨Sum.inl (Sum.inr (i, j)), rfl⟩
      | right j =>
        have hab' : p + j.val < p + i.val := hab
        have hs' : (sigQ σh σb).symm (Fin.natAdd p j) < (sigQ σh σb).symm (Fin.natAdd p i) := hs
        rw [sigQ_symm_natAdd, sigQ_symm_natAdd] at hs'
        have hs'' : p + (σb.symm j).val < p + (σb.symm i).val := hs'
        exact ⟨Sum.inr ⟨(i, j), show j.val < i.val by omega, show (σb.symm j).val < (σb.symm i).val by omega⟩, rfl⟩
def lwEquiv : U.LW (sigQ σh σb) ≃ (U.LW σh ⊕ (Fin s × Fin p)) ⊕ U.LW σb :=
  (Equiv.ofBijective _ (lwIn_bij σh σb)).symm
end index
def utIn (p s : ℕ) : (G.UT p ⊕ (Fin p × Fin s)) ⊕ G.UT s → G.UT (p + s)
  | Sum.inl (Sum.inl q) => ⟨(Fin.castAdd s q.1.1, Fin.castAdd s q.1.2), by exact q.2⟩
  | Sum.inl (Sum.inr (i, j)) => ⟨(Fin.castAdd s i, Fin.natAdd p j), show i.val < p + j.val by omega⟩
  | Sum.inr q => ⟨(Fin.natAdd p q.1.1, Fin.natAdd p q.1.2), show p + q.1.1.val < p + q.1.2.val by
      have : q.1.1.val < q.1.2.val := q.2; omega⟩
theorem utIn_bij (p s : ℕ) : Function.Bijective (utIn p s) := by
  constructor
  · rintro ((⟨⟨a, b⟩, h⟩ | ⟨i, j⟩) | ⟨⟨a, b⟩, h⟩) ((⟨⟨a', b'⟩, h'⟩ | ⟨i', j'⟩) | ⟨⟨a', b'⟩, h'⟩) e <;>
      simp only [utIn, Subtype.mk.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd] at e
    all_goals first
      | omega
      | (have e1 : a = a' := Fin.ext (by omega)
         have e2 : b = b' := Fin.ext (by omega)
         subst e1 e2; rfl)
      | (have e1 : i = i' := Fin.ext (by omega)
         have e2 : j = j' := Fin.ext (by omega)
         subst e1 e2; rfl)
  · rintro ⟨⟨a, b⟩, hab⟩
    induction a using Fin.addCases with
    | left i =>
      induction b using Fin.addCases with
      | left j => exact ⟨Sum.inl (Sum.inl ⟨(i, j), hab⟩), rfl⟩
      | right j => exact ⟨Sum.inl (Sum.inr (i, j)), rfl⟩
    | right i =>
      induction b using Fin.addCases with
      | left j => exfalso; rw [Fin.lt_def] at hab; simp only [Fin.val_natAdd, Fin.val_castAdd] at hab; omega
      | right j => exact ⟨Sum.inr ⟨(i, j), show i.val < j.val by have : p + i.val < p + j.val := hab; omega⟩, rfl⟩
def utEquiv (p s : ℕ) : G.UT (p + s) ≃ (G.UT p ⊕ (Fin p × Fin s)) ⊕ G.UT s :=
  (Equiv.ofBijective _ (utIn_bij p s)).symm
section blocks
variable (σh : Equiv.Perm (Fin p)) (σb : Equiv.Perm (Fin s))
def v1 (v : U.LW (sigQ σh σb) → ℂ) : U.LW σh → ℂ := fun q => v (lwIn σh σb (Sum.inl (Sum.inl q)))
def Am (v : U.LW (sigQ σh σb) → ℂ) : Matrix (Fin s) (Fin p) ℂ :=
  Matrix.of fun i j => v (lwIn σh σb (Sum.inl (Sum.inr (i, j))))
def v2 (v : U.LW (sigQ σh σb) → ℂ) : U.LW σb → ℂ := fun q => v (lwIn σh σb (Sum.inr q))
end blocks
section ublocks
variable (p s)
def u1 (u : G.UT (p + s) → ℂ) : G.UT p → ℂ := fun q => u (utIn p s (Sum.inl (Sum.inl q)))
def Bm (u : G.UT (p + s) → ℂ) : Matrix (Fin p) (Fin s) ℂ :=
  Matrix.of fun i j => u (utIn p s (Sum.inl (Sum.inr (i, j))))
def u2 (u : G.UT (p + s) → ℂ) : G.UT s → ℂ := fun q => u (utIn p s (Sum.inr q))
end ublocks
section ident
variable (σh : Equiv.Perm (Fin p)) (σb : Equiv.Perm (Fin s)) (dh : Fin p → ℂ) (db : Fin s → ℂ)
def aN (v : U.LW (sigQ σh σb) → ℂ) : Matrix (Fin s) (Fin p) ℂ :=
  U.wP σb * Am σh σb v * ((U.lowW σh (v1 σh σb v))⁻¹ * (U.wP σh)⁻¹)
def bN (p s : ℕ) (u : G.UT (p + s) → ℂ) : Matrix (Fin p) (Fin s) ℂ := (G.upper (u1 p s u))⁻¹ * Bm p s u
end ident
section chars
variable (σh : Equiv.Perm (Fin p)) (σb : Equiv.Perm (Fin s))
end chars
section shear
variable (σh : Equiv.Perm (Fin p)) (σb : Equiv.Perm (Fin s))
def shF (x : (U.LW σh → ℂ) × (G.UT p → ℂ)) (y : (Fin s → Fin p → ℂ) × (Fin p → Fin s → ℂ)) :
    (Fin s → Fin p → ℂ) × (Fin p → Fin s → ℂ) :=
  (Matrix.of.symm (U.wP σb * Matrix.of y.1 * ((U.lowW σh x.1)⁻¹ * (U.wP σh)⁻¹)),
   Matrix.of.symm ((G.upper x.2)⁻¹ * Matrix.of y.2))
def shG (x : (U.LW σh → ℂ) × (G.UT p → ℂ)) (y : (Fin s → Fin p → ℂ) × (Fin p → Fin s → ℂ)) :
    (Fin s → Fin p → ℂ) × (Fin p → Fin s → ℂ) :=
  (Matrix.of.symm (U.wP σb.symm * Matrix.of y.1 * (U.wP σh * U.lowW σh x.1)),
   Matrix.of.symm (G.upper x.2 * Matrix.of y.2))
theorem shG_shF (x) (y : (Fin s → Fin p → ℂ) × (Fin p → Fin s → ℂ)) : shG σh σb x (shF σh σb x y) = y := by
  have hL := Matrix.nonsing_inv_mul _ (Dx2.SL.isUnit_low σh x.1)
  have hW := Matrix.nonsing_inv_mul _ (Dx2.SL.isUnit_wP σh)
  have hU := Matrix.mul_nonsing_inv _ (Dx2.SL.isUnit_up x.2)
  ext1
  · simp only [shG, shF, Equiv.apply_symm_apply]
    apply (Matrix.of).symm.injective.eq_iff.mpr
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (U.wP σb.symm) (U.wP σb), Ux2.permutationMatrix_symm_mul, Matrix.one_mul]
    rw [← Matrix.mul_assoc (U.wP σh)⁻¹ (U.wP σh), hW, Matrix.one_mul, hL, Matrix.mul_one]; rfl
  · simp only [shG, shF, Equiv.apply_symm_apply]
    rw [← Matrix.mul_assoc, hU, Matrix.one_mul]; rfl
theorem shF_shG (x) (y : (Fin s → Fin p → ℂ) × (Fin p → Fin s → ℂ)) : shF σh σb x (shG σh σb x y) = y := by
  have hL := Matrix.mul_nonsing_inv _ (Dx2.SL.isUnit_low σh x.1)
  have hW := Matrix.mul_nonsing_inv _ (Dx2.SL.isUnit_wP σh)
  have hU := Matrix.nonsing_inv_mul _ (Dx2.SL.isUnit_up x.2)
  ext1
  · simp only [shG, shF, Equiv.apply_symm_apply]
    apply (Matrix.of).symm.injective.eq_iff.mpr
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (U.wP σb) (U.wP σb.symm), Ux2.permutationMatrix_mul_symm, Matrix.one_mul]
    rw [← Matrix.mul_assoc (U.lowW σh x.1) (U.lowW σh x.1)⁻¹, hL, Matrix.one_mul, hW, Matrix.mul_one]; rfl
  · simp only [shG, shF, Equiv.apply_symm_apply]
    rw [← Matrix.mul_assoc, hU, Matrix.one_mul]; rfl
theorem cont_shF : Continuous (fun q : ((U.LW σh → ℂ) × (G.UT p → ℂ)) ×
    ((Fin s → Fin p → ℂ) × (Fin p → Fin s → ℂ)) => shF σh σb q.1 q.2) := by
  have e : (fun q : ((U.LW σh → ℂ) × (G.UT p → ℂ)) ×
      ((Fin s → Fin p → ℂ) × (Fin p → Fin s → ℂ)) => shF σh σb q.1 q.2) =
      fun q => (Matrix.of.symm (U.wP σb * Matrix.of q.2.1 * ((U.lowW σh q.1.1).adjugate * (U.wP σh)⁻¹)),
        Matrix.of.symm ((G.upper q.1.2).adjugate * Matrix.of q.2.2)) := by
    funext q
    simp only [shF, Dx2.SL.inv_adj _ (Ux3.det_lowW σh q.1.1), Dx2.SL.inv_adj _ (Ux3.det_upper q.1.2)]
  rw [e]
  refine Continuous.prodMk ?_ ?_
  · exact (continuous_const.matrix_mul (continuous_snd.fst : Continuous fun q : ((U.LW σh → ℂ) × (G.UT p → ℂ)) ×
      ((Fin s → Fin p → ℂ) × (Fin p → Fin s → ℂ)) => (Matrix.of q.2.1 : Matrix _ _ ℂ))).matrix_mul
      (((Dx2.SL.cont_lowW σh).comp continuous_fst.fst).matrix_adjugate.matrix_mul continuous_const)
  · exact ((Dx2.SL.cont_upper.comp continuous_fst.snd).matrix_adjugate).matrix_mul
      (continuous_snd.snd : Continuous fun q : ((U.LW σh → ℂ) × (G.UT p → ℂ)) ×
      ((Fin s → Fin p → ℂ) × (Fin p → Fin s → ℂ)) => (Matrix.of q.2.2 : Matrix _ _ ℂ))
theorem cont_shG : Continuous (fun q : ((U.LW σh → ℂ) × (G.UT p → ℂ)) ×
    ((Fin s → Fin p → ℂ) × (Fin p → Fin s → ℂ)) => shG σh σb q.1 q.2) := by
  refine Continuous.prodMk ?_ ?_
  · exact (continuous_const.matrix_mul (continuous_snd.fst : Continuous fun q : ((U.LW σh → ℂ) × (G.UT p → ℂ)) ×
      ((Fin s → Fin p → ℂ) × (Fin p → Fin s → ℂ)) => (Matrix.of q.2.1 : Matrix _ _ ℂ))).matrix_mul
      (continuous_const.matrix_mul ((Dx2.SL.cont_lowW σh).comp continuous_fst.fst))
  · exact (Dx2.SL.cont_upper.comp continuous_fst.snd).matrix_mul
      (continuous_snd.snd : Continuous fun q : ((U.LW σh → ℂ) × (G.UT p → ℂ)) ×
      ((Fin s → Fin p → ℂ) × (Fin p → Fin s → ℂ)) => (Matrix.of q.2.2 : Matrix _ _ ℂ))
def shearE : ((U.LW σh → ℂ) × (G.UT p → ℂ)) × ((Fin s → Fin p → ℂ) × (Fin p → Fin s → ℂ)) ≃ᵐ
    ((U.LW σh → ℂ) × (G.UT p → ℂ)) × ((Fin s → Fin p → ℂ) × (Fin p → Fin s → ℂ)) where
  toFun q := (q.1, shF σh σb q.1 q.2)
  invFun q := (q.1, shG σh σb q.1 q.2)
  left_inv q := by simp only [shG_shF]
  right_inv q := by simp only [shF_shG]
  measurable_toFun := measurable_fst.prodMk (cont_shF σh σb).measurable
  measurable_invFun := measurable_fst.prodMk (cont_shG σh σb).measurable
end shear
section split
variable (σh : Equiv.Perm (Fin p)) (σb : Equiv.Perm (Fin s))
def lwSplit : (U.LW (sigQ σh σb) → ℂ) ≃ᵐ ((U.LW σh → ℂ) × (Fin s → Fin p → ℂ)) × (U.LW σb → ℂ) :=
  (Dx2.SL.reE (X := ℂ) (lwEquiv σh σb).symm).trans ((MeasurableEquiv.sumPiEquivProdPi (fun _ => ℂ)).trans
    (MeasurableEquiv.prodCongr ((MeasurableEquiv.sumPiEquivProdPi (fun _ => ℂ)).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) (MeasurableEquiv.curry (Fin s) (Fin p) ℂ)))
      (MeasurableEquiv.refl _)))
variable (p s) in

def utSplit : (G.UT (p + s) → ℂ) ≃ᵐ ((G.UT p → ℂ) × (Fin p → Fin s → ℂ)) × (G.UT s → ℂ) :=
  (Dx2.SL.reE (X := ℂ) (utEquiv p s).symm).trans ((MeasurableEquiv.sumPiEquivProdPi (fun _ => ℂ)).trans
    (MeasurableEquiv.prodCongr ((MeasurableEquiv.sumPiEquivProdPi (fun _ => ℂ)).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) (MeasurableEquiv.curry (Fin p) (Fin s) ℂ)))
      (MeasurableEquiv.refl _)))
end split
section xi
variable (σh : Equiv.Perm (Fin p)) (σb : Equiv.Perm (Fin s))
def xiE : U.XiH (p + s) 0 (sigQ σh σb) ≃ᵐ U.XiH p s σh × U.XiH s 0 σb :=
  (Dx2.SL.dropE ((Fin 0 → Fin (p + s) → ℂ) × (Fin (p + s) → Fin 0 → ℂ)) _).trans
    ((MeasurableEquiv.prodCongr (lwSplit σh σb) (utSplit p s)).trans
      (Dx2.SL.swap4.trans (MeasurableEquiv.prodCongr
        (Dx2.SL.swap4.trans ((shearE σh σb).trans MeasurableEquiv.prodComm))
        (Dx2.SL.dropE ((Fin 0 → Fin s → ℂ) × (Fin s → Fin 0 → ℂ)) _).symm)))
end xi
section core
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
end core
section integ
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
end integ
end Formalism.FourierDecayAlt.P.PBJ.Fub
namespace Formalism.FourierDecayAlt.P.PBJ
open Formalism.FourierDecayAlt.P.PBJ.Fub
end Formalism.FourierDecayAlt.P.PBJ


