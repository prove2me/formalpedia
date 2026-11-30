-- Prove2me | solution 1 for PositivityTheory.KReal.hwExist2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T08:43:16.800828+00:00
-- url     : https://prove2.me/submissions/8116d231-d021-4517-9c03-f8310f048836

import Definitions.hex_7d.hex_28.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreCyc
import Definitions.hex_f2.hex_32.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreLie
import Theorems.hex_a7.hex_2f.Thm_PI_FockOneDegW_Swap_isHW_of_map
import Theorems.hex_25.hex_8f.Thm_PI_FockOneDegW_Swap_rename_fockAct2
import Theorems.hex_2d.hex_1e.Thm_PI_FockOneDegW_Swap_rename_sw_injective
import Theorems.hex_c2.hex_7a.Thm_PI_FockOneDegW_hwExist


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ThetaSummability.Real ReciprocityTheory.ChartRestriction.G.ThK.Real FockH1Action MvPolynomial Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.KReal
variable {p q r s : ℕ}
namespace PositivityTheory.KReal
theorem _root_.solution (U : Submodule ℂ (Pol p q r s)) [FiniteDimensional ℂ U] (h0 : U ≠ ⊥)
    (hU : KSt (units (fockAct2 p q r s)) U) : ∃ ν v, v ∈ U ∧ IsHW (fockAct2 p q r s) ν v := by
  have hint : ∀ (Y : Mat r s) (w : Pol p q r s),
      fockAct1 r s p q Y (PI.FockOneDegW.Swap.swL p q r s w) =
        PI.FockOneDegW.Swap.swL p q r s (fockAct2 p q r s Y w) :=
    fun Y w => (PI.FockOneDegW.Swap.rename_fockAct2 Y w).symm
  have hinj : Function.Injective (PI.FockOneDegW.Swap.swL p q r s) :=
    PI.FockOneDegW.Swap.rename_sw_injective p q r s
  obtain ⟨ν, v, hv, hw⟩ := PI.FockOneDegW.hwExist r s p q (U.map (PI.FockOneDegW.Swap.swL p q r s))
    inferInstance (by
      intro h
      apply h0
      rw [eq_bot_iff]
      intro x hx
      have : PI.FockOneDegW.Swap.swL p q r s x ∈ (⊥ : Submodule ℂ (Pol r s p q)) :=
        h ▸ Submodule.mem_map_of_mem hx
      rw [Submodule.mem_bot] at this ⊢
      exact hinj (by rw [this, map_zero])) (by
      rintro a b hab _ ⟨w, hw, rfl⟩
      rw [hint]
      exact Submodule.mem_map_of_mem (hU a b hab w hw))
  obtain ⟨w, hw', rfl⟩ := hv
  exact ⟨ν, w, hw', PI.FockOneDegW.Swap.isHW_of_map _ _ _ hinj hint ν w hw⟩
end PositivityTheory.KReal
