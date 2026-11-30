-- Prove2me | Definitions.hex_8c.hex_ba.Def_Spinor_Cl78PositiveEven
-- name    : Spinor_Cl78PositiveEven
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T09:30:11.66021+00:00
-- url     : https://prove2.me/theorems/8cba9308-e5a7-5b4c-8e86-00a29242d9cf
-- title:
--   Cl78 Positive Even
-- statement:
--   Definitions and structural lemmas for Cl78 Positive Even, from Arthur742Ramos (see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned SpinorLean: Real and Complex Spinor Representations and Split-Levi Spin Isometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Cl78PositiveEven.lean

import Definitions.hex_7e.hex_c6.Def_Spinor_Cl08RealMatrix
import Theorems.hex_d2.hex_9d.Thm_P2M_Spinor_splitWittCliffordAction_apply___f3e9b85c316c
import Theorems.hex_95.hex_39.Thm_P2M_Spinor_wittCliffordAction_apply___ee1bcc6ac502
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
import Theorems.hex_1b.hex_84.Thm_Spinor_coe_basisTransvectionSpinOfDistinctAux
import Theorems.hex_88.hex_52.Thm_Spinor_evenSplitSpin_smul_def
import Theorems.hex_81.hex_14.Thm_Spinor_evenSplitWittCliffordModule_smul
import Theorems.hex_1f.hex_8a.Thm_Spinor_evenWittCliffordModule_smul
import Theorems.hex_14.hex_dc.Thm_Spinor_hyperbolicIsotropicSubmodule_splitIsometryEquivOfIsCompl
import Theorems.hex_27.hex_9e.Thm_Spinor_isotropicSubmodule_ofIsCompl
import Theorems.hex_cc.hex_ad.Thm_Spinor_negativeHalfSpinorCliffordModule_smul
import Theorems.hex_e5.hex_60.Thm_Spinor_negativeSplitWittCliffordModule_smul
import Theorems.hex_4d.hex_a8.Thm_Spinor_negativeWittCliffordModule_smul
import Theorems.hex_40.hex_d9.Thm_Spinor_oddSplitSpin_smul_def
import Theorems.hex_25.hex_02.Thm_Spinor_oddSplitWittCliffordModule_smul
import Theorems.hex_19.hex_75.Thm_Spinor_oddWittCliffordModule_smul
import Theorems.hex_3f.hex_f8.Thm_Spinor_positiveHalfSpinorCliffordModule_smul
import Theorems.hex_f0.hex_31.Thm_Spinor_positiveSplitWittCliffordModule_smul
import Theorems.hex_78.hex_4f.Thm_Spinor_positiveWittCliffordModule_smul
import Theorems.hex_d4.hex_d5.Thm_Spinor_spinRepresentation_apply
import Theorems.hex_20.hex_1e.Thm_Spinor_spinRepresentation_eq_one_iff
import Theorems.hex_d5.hex_a0.Thm_Spinor_splitSpinorCliffordAction_sq_apply
import Theorems.hex_e4.hex_fe.Thm_Spinor_splitSpinorCliffordModule_smul
import Theorems.hex_bc.hex_36.Thm_Spinor_splitWittCliffordAction_sq_apply
import Theorems.hex_d5.hex_df.Thm_Spinor_splitWittCliffordModule_smul
import Theorems.hex_30.hex_8e.Thm_Spinor_splitWittPresentation_W
import Theorems.hex_de.hex_60.Thm_Spinor_splitWittPresentation_iso
import Theorems.hex_30.hex_a4.Thm_Spinor_splitWittPresentation_isotropicSubmodule
import Theorems.hex_4e.hex_c3.Thm_Spinor_splitWittSpinMulAction_smul
import Theorems.hex_00.hex_82.Thm_Spinor_wittCliffordAction_sq_apply
import Theorems.hex_49.hex_84.Thm_Spinor_wittSpinMulAction_smul
attribute [local simp] P2M_Spinor_splitWittCliffordAction_apply___f3e9b85c316c
attribute [local simp] P2M_Spinor_wittCliffordAction_apply___ee1bcc6ac502
attribute [local simp] QuadraticForm.isTotallyIsotropic_bot
attribute [local simp] Spinor.coe_basisTransvectionSpinOfDistinctAux
attribute [local simp] Spinor.evenSplitSpin_smul_def
attribute [local simp] Spinor.evenSplitWittCliffordModule_smul
attribute [local simp] Spinor.evenWittCliffordModule_smul
attribute [local simp] Spinor.hyperbolicIsotropicSubmodule_splitIsometryEquivOfIsCompl
attribute [local simp] Spinor.isotropicSubmodule_ofIsCompl
attribute [local simp] Spinor.negativeHalfSpinorCliffordModule_smul
attribute [local simp] Spinor.negativeSplitWittCliffordModule_smul
attribute [local simp] Spinor.negativeWittCliffordModule_smul
attribute [local simp] Spinor.oddSplitSpin_smul_def
attribute [local simp] Spinor.oddSplitWittCliffordModule_smul
attribute [local simp] Spinor.oddWittCliffordModule_smul
attribute [local simp] Spinor.positiveHalfSpinorCliffordModule_smul
attribute [local simp] Spinor.positiveSplitWittCliffordModule_smul
attribute [local simp] Spinor.positiveWittCliffordModule_smul
attribute [local simp] Spinor.spinRepresentation_apply
attribute [local simp] Spinor.spinRepresentation_eq_one_iff
attribute [local simp] Spinor.splitSpinorCliffordAction_sq_apply
attribute [local simp] Spinor.splitSpinorCliffordModule_smul
attribute [local simp] Spinor.splitWittCliffordAction_sq_apply
attribute [local simp] Spinor.splitWittCliffordModule_smul
attribute [local simp] Spinor.splitWittPresentation_W
attribute [local simp] Spinor.splitWittPresentation_iso
attribute [local simp] Spinor.splitWittPresentation_isotropicSubmodule
attribute [local simp] Spinor.splitWittSpinMulAction_smul
attribute [local simp] Spinor.wittCliffordAction_sq_apply
attribute [local simp] Spinor.wittSpinMulAction_smul


set_option autoImplicit false
namespace Spinor
noncomputable section
noncomputable abbrev realCl70Form :
    QuadraticForm ℝ ((((((ℝ × ℝ) × ℝ) × ℝ) × ℝ) × ℝ) × ℝ) :=
  -realCl07Form
@[simp] theorem realCl70Form_apply (a b c d e f g : ℝ) :
    realCl70Form ((((((a, b), c), d), e), f), g) =
      a * a + b * b + c * c + d * d + e * e + f * f + g * g := by
  simp [realCl70Form, realCl07Form, realCl06Form, realCl05Form]
  ring
noncomputable def realEvenCl70EquivRealMatrix8 :
    CliffordAlgebra.even realCl70Form ≃ₐ[ℝ] Matrix (Fin 8) (Fin 8) ℝ := by
  simpa [realCl70Form] using
    ((CliffordAlgebra.evenEquivEvenNeg (Q := realCl07Form)).symm.trans
      realEvenCl07EquivRealMatrix8)
noncomputable abbrev realCl80Form :
    QuadraticForm ℝ (((((((ℝ × ℝ) × ℝ) × ℝ) × ℝ) × ℝ) × ℝ) × ℝ) :=
  -realCl08Form
@[simp] theorem realCl80Form_apply (a b c d e f g h : ℝ) :
    realCl80Form (((((((a, b), c), d), e), f), g), h) =
      a * a + b * b + c * c + d * d + e * e + f * f + g * g + h * h := by
  simp [realCl80Form, realCl08Form, realCl07Form, realCl06Form, realCl05Form]
  ring
noncomputable def realEvenCl80EquivRealMatrix8Prod :
    CliffordAlgebra.even realCl80Form ≃ₐ[ℝ]
      Matrix (Fin 8) (Fin 8) ℝ × Matrix (Fin 8) (Fin 8) ℝ := by
  simpa [realCl80Form] using
    ((CliffordAlgebra.evenEquivEvenNeg (Q := realCl08Form)).symm.trans
      realEvenCl08EquivRealMatrix8Prod)
namespace RealClassification
noncomputable abbrev Q_7_0 :
    QuadraticForm ℝ ((((((ℝ × ℝ) × ℝ) × ℝ) × ℝ) × ℝ) × ℝ) :=
  realCl70Form
noncomputable def cl_7_0_even_equivMatrix8 :
    CliffordAlgebra.even Q_7_0 ≃ₐ[ℝ] Matrix (Fin 8) (Fin 8) ℝ := by
  simpa [Q_7_0] using realEvenCl70EquivRealMatrix8
noncomputable abbrev Q_8_0 :
    QuadraticForm ℝ (((((((ℝ × ℝ) × ℝ) × ℝ) × ℝ) × ℝ) × ℝ) × ℝ) :=
  realCl80Form
noncomputable def cl_8_0_even_equivMatrix8Prod :
    CliffordAlgebra.even Q_8_0 ≃ₐ[ℝ]
      Matrix (Fin 8) (Fin 8) ℝ × Matrix (Fin 8) (Fin 8) ℝ := by
  simpa [Q_8_0] using realEvenCl80EquivRealMatrix8Prod
end RealClassification
end
end Spinor


