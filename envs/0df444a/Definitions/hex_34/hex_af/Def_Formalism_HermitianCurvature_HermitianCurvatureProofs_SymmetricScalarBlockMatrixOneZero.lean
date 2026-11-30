-- Prove2me | Definitions.hex_34.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixOneZero
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixOneZero
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T09:10:31.574503+00:00
-- url     : https://prove2.me/theorems/34afb7d1-8c2c-5401-a58e-cbb985ab4206
-- title:
--   Symmetric Scalar Block Matrix One Zero
-- statement:
--   Definitions and structural lemmas for Symmetric Scalar Block Matrix One Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SymmetricScalarBlockMatrixOneZero.lean

import Definitions.hex_fb.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FubiniHeadLastPart
import Definitions.hex_4a.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerBlockPoint
import Definitions.hex_d3.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousInvUpper
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_85.hex_ca.Thm_Formalism_FourierDecayAlt_P_Dx1_Rel_block
import Theorems.hex_c4.hex_e1.Thm_Formalism_FourierDecayAlt_P_G5_continuous_inv_upper
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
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
open Matrix MeasureTheory Formalism.FourierDecayAlt
noncomputable section
namespace Formalism.FourierDecayAlt.P.PBJ.Om
instance lw_rev_empty (m : ℕ) : IsEmpty (U.LW (Fin.revPerm : Equiv.Perm (Fin m))) :=
  ⟨fun q => by
    obtain ⟨⟨a, b⟩, h1, h2⟩ := q
    simp only [Fin.revPerm_symm, Fin.revPerm_apply] at h2
    exact absurd (Fin.rev_lt_rev.1 h2) (not_lt.2 h1.le)⟩
def eU {m : ℕ} (σ : Equiv.Perm (Fin m)) [IsEmpty (U.LW σ)] : U.XiH m 0 σ ≃ᵐ (G.UT m → ℂ) :=
  (Dx2.SL.dropE ((Fin 0 → Fin m → ℂ) × (Fin m → Fin 0 → ℂ)) _).trans (Dx2.SL.dropE (U.LW σ → ℂ) _)
section block
abbrev σB (n : ℕ) : Equiv.Perm (Fin (n + 1)) := Fub.sigQ (Fin.revPerm : Equiv.Perm (Fin n)) (1 : Equiv.Perm (Fin 1))
def dB (n : ℕ) (t c : ℂ) : Fin (n + 1) → ℂ := Fub.dQ (fun _ : Fin n => t) (fun _ : Fin 1 => c)
instance lw_one_empty : IsEmpty (U.LW (1 : Equiv.Perm (Fin 1))) :=
  ⟨fun q => by
    obtain ⟨⟨a, b⟩, h1, _⟩ := q
    rw [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b] at h1
    exact lt_irrefl _ h1⟩
instance ut_one_empty : IsEmpty (G.UT 1) :=
  ⟨fun q => by
    obtain ⟨⟨a, b⟩, h1⟩ := q
    rw [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b] at h1
    exact lt_irrefl _ h1⟩
instance uniqueRankOneTorus : Unique (U.XiH 1 0 (1 : Equiv.Perm (Fin 1))) := by
  haveI := Dx2.SL.uniqueT 1
  haveI : Unique (U.LW (1 : Equiv.Perm (Fin 1)) → ℂ) := Pi.uniqueOfIsEmpty _
  haveI : Unique (G.UT 1 → ℂ) := Pi.uniqueOfIsEmpty _
  unfold U.XiH; exact Unique.mk' _
def shearU (n : ℕ) : (G.UT n → ℂ) × (Fin n → ℂ) ≃ᵐ (G.UT n → ℂ) × (Fin n → ℂ) where
  toFun q := (q.1, G.upper q.1 *ᵥ q.2)
  invFun q := (q.1, (G.upper q.1)⁻¹ *ᵥ q.2)
  left_inv q := by
    simp only
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (Dx2.SL.isUnit_up q.1), Matrix.one_mulVec]
  right_inv q := by
    simp only
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (Dx2.SL.isUnit_up q.1), Matrix.one_mulVec]
  measurable_toFun := (continuous_fst.prodMk ((Dx2.SL.cont_upper.comp continuous_fst).matrix_mulVec
    continuous_snd)).measurable
  measurable_invFun := (continuous_fst.prodMk (((G5.continuous_inv_upper n).comp continuous_fst).matrix_mulVec
    continuous_snd)).measurable
def eD (n : ℕ) : ((Fin 1 → Fin n → ℂ) × (Fin n → Fin 1 → ℂ)) × (G.UT n → ℂ) ≃ᵐ G.BlockCoord n :=
  (MeasurableEquiv.prodAssoc.trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) MeasurableEquiv.prodComm)).trans
    ((MeasurableEquiv.prodCongr (MeasurableEquiv.funUnique (Fin 1) (Fin n → ℂ))
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _)
        (MeasurableEquiv.piCongrRight fun _ => MeasurableEquiv.funUnique (Fin 1) ℂ))).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) (shearU n)))
end block
end Formalism.FourierDecayAlt.P.PBJ.Om
namespace Formalism.FourierDecayAlt.P.PBJ
open Formalism.FourierDecayAlt.P.PBJ.Om
end Formalism.FourierDecayAlt.P.PBJ


