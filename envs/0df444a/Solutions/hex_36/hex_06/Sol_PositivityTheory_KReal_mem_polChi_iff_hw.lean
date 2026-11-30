-- Prove2me | solution 1 for PositivityTheory.KReal.mem_polChi_iff_hw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T07:22:34.493614+00:00
-- url     : https://prove2.me/submissions/55403f53-31ca-46cd-b417-f9ef5075cce5

import Definitions.hex_7d.hex_28.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreCyc
import Definitions.hex_f2.hex_32.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreLie
import Theorems.hex_ae.hex_a0.Thm_PositivityTheory_KReal_scalar_of_hw
import Theorems.hex_6e.hex_4d.Thm_PositivityTheory_KReal_mem_polChi_iff
import Theorems.hex_26.hex_a1.Thm_PI_FJMF_posC_sb
import Theorems.hex_56.hex_d5.Thm_PI_FJMX_posC_ne
import Theorems.hex_0f.hex_ce.Thm_PI_FockOneDegW_Core_posC_ne
import Theorems.hex_c9.hex_d9.Thm_PI_FockOneDegW_Core_posC_sb
import Theorems.hex_de.hex_19.Thm_PI_FockOneDegW_Swap_mem_hwSub_iff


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
theorem _root_.solution (c : ℂ) (c0 : ℚ) (hc : c = c0) (x : Pol p q r s) :
    x ∈ polChi p q r s c ↔ x ∈ hwSub (fockAct1 p q r s) (fun _ => c0) := by
  subst hc
  rw [mem_polChi_iff]
  constructor
  · intro h
    refine (PI.FockOneDegW.Swap.mem_hwSub_iff _ _ _).2 ⟨fun a => ?_, fun a b hab => ?_⟩
    · rw [h a a (by cases a <;> trivial), if_pos rfl]
    · rw [h a b (PI.FockOneDegW.Core.posC_sb a b hab), if_neg (PI.FockOneDegW.Core.posC_ne a b hab), zero_smul]
  · intro h a b hab
    exact scalar_of_hw (μ := fun _ => c0) (fun _ _ _ => rfl) h a b hab
end PositivityTheory.KReal
