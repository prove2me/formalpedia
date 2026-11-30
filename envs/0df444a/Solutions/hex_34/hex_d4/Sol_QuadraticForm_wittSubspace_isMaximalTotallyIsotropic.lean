-- Prove2me | solution 1 for QuadraticForm.wittSubspace_isMaximalTotallyIsotropic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T05:57:52.070032+00:00
-- url     : https://prove2.me/submissions/e4255a69-1b9e-4971-ad24-fc1a64ad9e1b

import Definitions.hex_13.hex_58.Def_Spinor_Isotropic
import Definitions.hex_2d.hex_ba.Def_Spinor_WittDecomp
import Theorems.hex_0d.hex_b2.Thm_QuadraticForm_finrank_le_wittIndex
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
attribute [local simp] QuadraticForm.isTotallyIsotropic_bot



set_option autoImplicit false
open QuadraticForm
open Classical
set_option linter.unusedSectionVars false
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
namespace QuadraticForm
theorem _root_.solution (Q : QuadraticForm K V) :
    Q.IsMaximalTotallyIsotropic Q.wittSubspace := by
  refine ⟨Q.wittSubspace_isTotallyIsotropic, ?_⟩
  intro U hU hWU
  apply (Submodule.eq_of_le_of_finrank_eq hWU ?_).symm
  refine Nat.le_antisymm ?_ ?_
  · exact Submodule.finrank_mono hWU
  · simpa [Q.finrank_wittSubspace] using Q.finrank_le_wittIndex hU
end QuadraticForm
