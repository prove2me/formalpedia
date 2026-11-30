-- Prove2me | solution 1 for Spinor.hyperbolicIsotropicSubmodule_splitIsometryEquivOfIsCompl
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:22:42.203805+00:00
-- url     : https://prove2.me/submissions/d84a9cc8-8d87-4882-881d-999347980ad6

import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
import Theorems.hex_1b.hex_84.Thm_Spinor_coe_basisTransvectionSpinOfDistinctAux
import Theorems.hex_88.hex_52.Thm_Spinor_evenSplitSpin_smul_def
import Theorems.hex_40.hex_d9.Thm_Spinor_oddSplitSpin_smul_def
import Theorems.hex_d4.hex_d5.Thm_Spinor_spinRepresentation_apply
import Theorems.hex_20.hex_1e.Thm_Spinor_spinRepresentation_eq_one_iff
attribute [local simp] QuadraticForm.isTotallyIsotropic_bot
attribute [local simp] Spinor.coe_basisTransvectionSpinOfDistinctAux
attribute [local simp] Spinor.evenSplitSpin_smul_def
attribute [local simp] Spinor.oddSplitSpin_smul_def
attribute [local simp] Spinor.spinRepresentation_apply
attribute [local simp] Spinor.spinRepresentation_eq_one_iff



set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable {Q : QuadraticForm K V} {W : Submodule K V}
namespace Spinor
theorem _root_.solution
    [FiniteDimensional K V] [Invertible (2 : K)] {Q : QuadraticForm K V} {W U : Submodule K V}
    (hQ : Q.Nondegenerate) (hW : Q.IsTotallyIsotropic W)
    (hsplit : Module.finrank K V = 2 * Module.finrank K W) (hWU : IsCompl W U) :
    hyperbolicIsotropicSubmodule (K := K) (Q := Q) (W := W)
      (QuadraticForm.splitIsometryEquivOfIsCompl (K := K) (Q := Q) (W := W) (U := U)
        hQ hW hsplit hWU) = W := by
  ext v
  constructor
  · intro hv
    rcases hv with ⟨x, hx, rfl⟩
    rcases hx with ⟨w, rfl⟩
    simp [QuadraticForm.splitIsometryEquivOfIsCompl_symm_inr
      (K := K) (Q := Q) (W := W) (U := U) hQ hW hsplit hWU w]
  · intro hv
    refine ⟨(0, ⟨v, hv⟩), ?_, ?_⟩
    · exact ⟨⟨v, hv⟩, rfl⟩
    · exact
        (QuadraticForm.splitIsometryEquivOfIsCompl_symm_inr (K := K) (Q := Q) (W := W) (U := U)
          hQ hW hsplit hWU ⟨v, hv⟩)
end Spinor
