-- Prove2me | solution 1 for QuadraticForm.isMaximalTotallyIsotropic_of_finrank_eq_wittIndex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T05:57:51.03771+00:00
-- url     : https://prove2.me/submissions/5b9fa693-7ef3-47fc-87e3-faecedfb254f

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
theorem _root_.solution {Q : QuadraticForm K V}
    {W : Submodule K V} (hW : Q.IsTotallyIsotropic W)
    (hWdim : Module.finrank K W = Q.wittIndex) :
    Q.IsMaximalTotallyIsotropic W := by
  refine ⟨hW, ?_⟩
  intro U hU hWU
  refine (Submodule.eq_of_le_of_finrank_eq hWU ?_).symm
  refine Nat.le_antisymm ?_ ?_
  · exact Submodule.finrank_mono hWU
  · simpa [hWdim] using Q.finrank_le_wittIndex hU
end QuadraticForm
