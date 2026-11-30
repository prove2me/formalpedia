-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BH.Sw.longestWeylElementGL_conj_apply_rev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:32:10.765867+00:00
-- url     : https://prove2.me/submissions/7137cb65-130a-4383-a85d-7d992cc81269

import Mathlib
import Definitions.hex_93.hex_91.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHSwA
import Definitions.hex_77.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHLie
import Definitions.hex_be.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHLIso
import Theorems.hex_75.hex_1d.Thm_Formalism_L2_SG_Pf_BH_Sw_long_weyl_element_apply
import Theorems.hex_d7.hex_6d.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_tau_tau


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open MeasureTheory Filter Topology Matrix
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BH Formalism.L2.SG.Pf.BH.Sw
open Formalism.QuantumDeterminants Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BH Formalism.MainNotions.BridgeCSB Formalism.QuantumDeterminants.WeylGroupFacts
variable {k r : ℕ}
namespace Formalism.L2.SG.Pf.BH.Sw
theorem _root_.solution (M : Mat k r) (i j : Fin (2 * r + k + 1)) :
    (w0B k r * M * w0B k r) i j = M (tau k r i) (tau k r j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (tau k r j)]
  · rw [long_weyl_element_apply (tau k r j) j, if_pos rfl, mul_one, Matrix.mul_apply, Finset.sum_eq_single (tau k r i)]
    · rw [long_weyl_element_apply, if_pos (tau_tau i).symm, one_mul]
    · intro m _ hm
      rw [long_weyl_element_apply, if_neg (fun h => hm (by rw [h, tau_tau])), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro m _ hm
    rw [long_weyl_element_apply m j, if_neg hm, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h
end Formalism.L2.SG.Pf.BH.Sw
