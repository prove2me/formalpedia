-- Prove2me | solution 1 for QuadraticForm.finrank_le_wittIndex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T05:57:25.201659+00:00
-- url     : https://prove2.me/submissions/2ecac39b-6c21-4e8c-a4e3-cdfff8309e09

import Definitions.hex_13.hex_58.Def_Spinor_Isotropic
import Definitions.hex_2d.hex_ba.Def_Spinor_WittDecomp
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
theorem _root_.solution {Q : QuadraticForm K V} {W : Submodule K V}
    (hW : Q.IsTotallyIsotropic W) :
    Module.finrank K W ≤ Q.wittIndex := by
  have hW_top : W ≤ (⊤ : Submodule K V) := by
    intro x hx
    simp
  have hdim : Module.finrank K W ≤ Module.finrank K V := by
    simpa using
      (Submodule.finrank_mono hW_top :
        Module.finrank K W ≤ Module.finrank K (⊤ : Submodule K V))
  have hrange : Module.finrank K W ∈ Finset.range (Module.finrank K V + 1) := by
    exact Finset.mem_range.mpr <| Nat.lt_succ_of_le hdim
  have hmem : Module.finrank K W ∈ Q.isotropicFinranks := by
    exact Finset.mem_filter.mpr ⟨hrange, ⟨W, hW, rfl⟩⟩
  exact Finset.le_max' _ _ hmem
end QuadraticForm
