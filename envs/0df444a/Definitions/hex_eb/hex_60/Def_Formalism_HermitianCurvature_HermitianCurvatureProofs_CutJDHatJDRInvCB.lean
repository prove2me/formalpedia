-- Prove2me | Definitions.hex_eb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvCB
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvCB
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T10:52:22.468304+00:00
-- url     : https://prove2.me/theorems/eb606ef7-49c1-5108-9dd7-58cf4ff79b63
-- title:
--   Cut JDHat JDRInv CB
-- statement:
--   Definitions and structural lemmas for Cut JDHat JDRInv CB, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvCB.lean

import Definitions.hex_8b.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvDefs
import Definitions.hex_89.hex_c4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdjointInverseTranslate_DetTransposeApply
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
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
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
namespace Formalism.FourierDecayAlt.P.CutMP
open Matrix
noncomputable section
namespace RInvCB
variable {k r : ℕ}
def Mr (k r : ℕ) (R0 : Fin (2 * r + k + 1) → Fin (2 * r + k + 1) → ℂ) (v : Fin (r + k) → Fin (2 * r + k + 1) → ℂ) :
    Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ :=
  Matrix.of fun q => if h : q.val ≤ r then R0 q else v ⟨q.val - r - 1, by omega⟩
def iota (k r : ℕ) (l : Fin (r + k)) : Fin (2 * r + k + 1) := ⟨r + 1 + l.val, by omega⟩
def fEq (k r : ℕ) : Fin (r + k) ≃ {q : Fin (2 * r + k + 1) // r < q.val} where
  toFun l := ⟨iota k r l, by simp only [iota]; omega⟩
  invFun q := ⟨q.1.val - r - 1, by have := q.1.isLt; have := q.2; omega⟩
  left_inv l := by ext; simp only [iota]; omega
  right_inv q := by ext; simp only [iota]; have := q.2; omega
end RInvCB
namespace RInvCB
variable {k r : ℕ}
def PhiJ (k r : ℕ) (J : Fin (r + k) → Fin (2 * r + k + 1)) (q : Fin (2 * r + k + 1)) : Fin (2 * r + k + 1) :=
  if h : q.val ≤ r then q else J ⟨q.val - r - 1, by omega⟩
end RInvCB
namespace RInvCB
variable {k r : ℕ}
def C0 (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ) (g : Q.Mx k r) (q : Fin (2 * r + k + 1)) : Fin (2 * r + k + 1) → ℂ :=
  if h : q.val < r then ginvH k r g *ᵥ bvec (eI k r ⟨r - 1 - q.val, by omega⟩) else ginvH k r g *ᵥ z
def A0 (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ) (g : Q.Mx k r) (p : Fin (2 * r + k + 1)) : Fin (2 * r + k + 1) → ℂ :=
  fun q => if h : p.val < r then herm (Hpk k r) (g *ᵥ bvec q) (bvec (eI k r ⟨p.val, h⟩))
    else herm (Hpk k r) (g *ᵥ bvec q) z
end RInvCB
namespace RInvCB
variable {k r : ℕ}
def wv (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ) (p : Fin (2 * r + k + 1)) : Fin (2 * r + k + 1) → ℂ :=
  if h : p.val < r then bvec (eI k r ⟨p.val, h⟩) else z
end RInvCB
namespace RInvCB
variable {k r : ℕ}
def sigF (k r : ℕ) (q : Fin (2 * r + k + 1)) : Fin (2 * r + k + 1) :=
  if h : q.val < r then ⟨r - 1 - q.val, by omega⟩ else q
theorem sigF_inv (k r : ℕ) : Function.Involutive (sigF k r) := by
  intro q
  unfold sigF
  by_cases h : q.val < r
  · rw [dif_pos h]
    have h' : r - 1 - q.val < r := by omega
    simp only [dif_pos h']
    ext; simp; omega
  · rw [dif_neg h, dif_neg h]
def C0' (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ) (g : Q.Mx k r) (p : Fin (2 * r + k + 1)) : Fin (2 * r + k + 1) → ℂ :=
  ginvH k r g *ᵥ wv k r z p
end RInvCB
end
end Formalism.FourierDecayAlt.P.CutMP


