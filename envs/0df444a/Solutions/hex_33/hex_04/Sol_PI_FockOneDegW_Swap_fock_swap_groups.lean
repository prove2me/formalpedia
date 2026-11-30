-- Prove2me | solution 1 for PI.FockOneDegW.Swap.fock_swap_groups
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T17:08:15.433424+00:00
-- url     : https://prove2.me/submissions/08951f54-1d43-4c01-9711-8aa8671cd555

import Definitions.hex_2f.hex_03.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockDegreeOne_OneDegOfHalves
import Definitions.hex_81.hex_2f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockDegreeOne_OmEDiagMonomial
import Definitions.hex_0f.hex_d1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockDegreeOne_KroneckerOneRightSwap
import Theorems.hex_00.hex_93.Thm_PI_FockOneDegW_Swap_ofType_map
import Theorems.hex_7e.hex_a6.Thm_PI_FockOneDegW_Swap_minusPart_rename
import Theorems.hex_86.hex_bb.Thm_PI_FockOneDegW_Swap_rename_fockAct1
import Theorems.hex_25.hex_8f.Thm_PI_FockOneDegW_Swap_rename_fockAct2
import Theorems.hex_2d.hex_1e.Thm_PI_FockOneDegW_Swap_rename_sw_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix FockH1Action MvPolynomial
open PI PI.FockOneDegW PI.FockOneDegW.Swap
open PI.FockOneDegW PI.FockOneDegW.Diag
variable {p q r s : ℕ}
namespace PI.FockOneDegW.Swap
theorem _root_.solution : Swap := by
  intro h1 p q r s μ P hP hOT hh
  have hint : ∀ (X : Mat r s) (w : Pol p q r s),
      fockAct1 r s p q X (swL p q r s w) = swL p q r s (fockAct2 p q r s X w) :=
    fun X w => (rename_fockAct2 X w).symm
  have hOT' := ofType_map (fockAct2 p q r s) (fockAct1 r s p q) (swL p q r s)
    (rename_sw_injective p q r s) hint μ P hOT
  have hP' : rename (sw p q r s) P ≠ 0 := fun h =>
    hP (rename_sw_injective p q r s (by rw [h, map_zero]))
  have hh' : ∀ Z : Mat p q, IsPC Z → minusPart (fockAct2 r s p q Z) (rename (sw p q r s) P) = 0 := by
    intro Z hZ
    rw [← minusPart_rename (sw p q r s) (fockAct1 p q r s Z) (fockAct2 r s p q Z)
      (fun Q => (rename_fockAct1 Z Q).symm) P, hh Z hZ, map_zero]
  obtain ⟨d, hd, hmem⟩ := h1 r s p q μ (rename (sw p q r s) P) hP' hOT' hh'
  refine ⟨d, hd, ?_⟩
  have hback : rename (sw p q r s).symm (rename (sw p q r s) P) = P := by
    rw [rename_rename]
    simp
  rw [← hback]
  exact (mem_homogeneousSubmodule _ _).2
    (((mem_homogeneousSubmodule _ _).1 hmem).rename_isHomogeneous)
end PI.FockOneDegW.Swap
