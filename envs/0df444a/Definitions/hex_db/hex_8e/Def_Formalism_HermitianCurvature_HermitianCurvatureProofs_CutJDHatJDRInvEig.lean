-- Prove2me | Definitions.hex_db.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvEig
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvEig
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T10:52:18.597808+00:00
-- url     : https://prove2.me/theorems/db8e890d-7092-504d-b2da-e9393937f5e2
-- title:
--   Cut JDHat JDRInv Eig
-- statement:
--   Definitions and structural lemmas for Cut JDHat JDRInv Eig, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvEig.lean

import Definitions.hex_8b.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvDefs
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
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
namespace Formalism.FourierDecayAlt.P.CutMP.InvEig
open Matrix
noncomputable section
variable {k r : ℕ}
def eV (k r : ℕ) (p : Fin (r + k + 1)) : Fin (2 * r + k + 1) := ⟨r + p.val, by have := p.isLt; omega⟩
def e0 (k r : ℕ) (p : Fin (r + k + 1)) : Fin (2 * r + k + 1) := ⟨p.val, by have := p.isLt; omega⟩
end
end Formalism.FourierDecayAlt.P.CutMP.InvEig
namespace Formalism.FourierDecayAlt.P.CutMP.InvEig
open Matrix
noncomputable section
variable {k r : ℕ}
def TV (k r : ℕ) (S : B.Mat k r) : Matrix (Fin (r + k + 1)) (Fin (r + k + 1)) ℂ := S.submatrix (eV k r) (eV k r)
def eVEquiv (k r : ℕ) : Fin (r + k + 1) ≃ {a : Fin (2 * r + k + 1) // ¬ a.val < r} where
  toFun p := ⟨eV k r p, by simp [eV]⟩
  invFun a := ⟨a.1.val - r, by have := a.1.isLt; have := a.2; omega⟩
  left_inv p := by ext; simp [eV]
  right_inv a := by ext; simp [eV]; have := a.2; omega
end
end Formalism.FourierDecayAlt.P.CutMP.InvEig
namespace Formalism.FourierDecayAlt.P.CutMP
open Matrix InvEig
end Formalism.FourierDecayAlt.P.CutMP
namespace Formalism.FourierDecayAlt.P.CutMP.InvEig
open Matrix
noncomputable section
variable {k r : ℕ}
end
end Formalism.FourierDecayAlt.P.CutMP.InvEig


