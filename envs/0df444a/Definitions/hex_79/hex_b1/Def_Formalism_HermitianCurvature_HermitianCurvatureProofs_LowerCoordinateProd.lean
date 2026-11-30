-- Prove2me | Definitions.hex_79.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerCoordinateProd
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerCoordinateProd
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T09:49:15.446053+00:00
-- url     : https://prove2.me/theorems/79b111c6-907d-5109-9fb3-63c53cacbf60
-- title:
--   Lower Coordinate Prod
-- statement:
--   Definitions and structural lemmas for Lower Coordinate Prod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LowerCoordinateProd.lean

import Definitions.hex_b4.hex_7e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjugateBlockSingleLastColumn
import Definitions.hex_e2.hex_7f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SubMulRight
import Definitions.hex_02.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormRankZeroApply
import Definitions.hex_2f.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StrictUpperNeg
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_86.hex_95.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cc
import Theorems.hex_e1.hex_f0.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cl
import Theorems.hex_9f.hex_a9.Thm_Formalism_FourierDecayAlt_P_S3x7_border_lc
import Theorems.hex_9a.hex_eb.Thm_Formalism_FourierDecayAlt_P_S3x7_border_ll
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
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cl
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_lc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_ll
attribute [local simp] PI.QnWCellW.cN_val


set_option autoImplicit false
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U
open scoped ComplexConjugate
noncomputable section
namespace Formalism.FourierDecayAlt.P.PBM
section cut
variable {j : ℕ}
def blkU (M : Matrix (Fin (j + 1)) (Fin (j + 1)) ℂ) : Matrix (Fin j) (Fin j) ℂ := M.submatrix Fin.castSucc Fin.castSucc
def x0c (w0 : Equiv.Perm (Fin j)) (W : Matrix (Fin j) (Fin j) ℂ) : C2.Lstidx w0 → ℂ :=
  ((StabilizerDisintegration.UC.eSp w0).symm (StabilizerDisintegration.utc W)).1
def boxC : Set ℂ := Complex.equivRealProd ⁻¹' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
def chiL (w0 : Equiv.Perm (Fin j)) (x : C2.Lstidx w0 → ℂ) : ℝ :=
  (Set.univ.pi fun _ : C2.Lstidx w0 => boxC).indicator (fun _ => (1 : ℝ)) x
end cut
section low
variable {r : ℕ} (w : Equiv.Perm (Fin (r + 1))) (w0 : Equiv.Perm (Fin r))
theorem w_last (hw : ∀ a : Fin r, w.symm a.castSucc = (w0.symm a).castSucc) :
    w.symm (Fin.last r) = Fin.last r := by
  by_contra h
  obtain ⟨b, hb⟩ := Fin.exists_castSucc_eq.2 h
  have h2 : w.symm (w0 b).castSucc = b.castSucc := by rw [hw, Equiv.symm_apply_apply]
  rw [hb] at h2
  exact (Fin.castSucc_lt_last (w0 b)).ne (w.symm.injective h2)
variable (hw : ∀ a : Fin r, w.symm a.castSucc = (w0.symm a).castSucc)
include hw
theorem lst_ne_last (q : C2.Lstidx w) : q.1.1 ≠ Fin.last r ∧ q.1.2 ≠ Fin.last r := by
  refine ⟨fun h => ?_, ne_of_lt (lt_of_lt_of_le q.2.1 (Fin.le_last _))⟩
  have h2 := q.2.2
  rw [h, w_last w w0 hw] at h2
  exact absurd h2 (not_lt.2 (Fin.le_last _))
def eL : C2.Lstidx w0 ≃ C2.Lstidx w where
  toFun q := ⟨(q.1.1.castSucc, q.1.2.castSucc), Fin.castSucc_lt_castSucc_iff.2 q.2.1, by
    rw [hw, hw]; exact Fin.castSucc_lt_castSucc_iff.2 q.2.2⟩
  invFun q := ⟨((q.1.1).castPred (lst_ne_last w w0 hw q).1, (q.1.2).castPred (lst_ne_last w w0 hw q).2), by
    refine ⟨?_, ?_⟩
    · rw [← Fin.castSucc_lt_castSucc_iff]; simpa using q.2.1
    · have ha : ((q.1.1).castPred (lst_ne_last w w0 hw q).1).castSucc = q.1.1 := Fin.castSucc_castPred _ _
      have hb : ((q.1.2).castPred (lst_ne_last w w0 hw q).2).castSucc = q.1.2 := Fin.castSucc_castPred _ _
      have h2 : w.symm ((q.1.1).castPred (lst_ne_last w w0 hw q).1).castSucc <
          w.symm ((q.1.2).castPred (lst_ne_last w w0 hw q).2).castSucc := by rw [ha, hb]; exact q.2.2
      rw [hw, hw] at h2
      exact Fin.castSucc_lt_castSucc_iff.1 h2⟩
  left_inv q := by ext <;> simp
  right_inv q := by ext <;> simp
end low
section normcut
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq]
def theta0 (z : Fin (2 * r + k + 1) → ℂ) (w0 : Equiv.Perm (Fin r)) (p : B.SS k r) : ℝ :=
  chiL w0 (x0c w0 (blkU (C2.uMap k r z (Matrix.of p.1.2))))
end normcut
end Formalism.FourierDecayAlt.P.PBM


