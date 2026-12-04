-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Xf.wPhase_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:55:52.750487+00:00
-- url     : https://prove2.me/submissions/72bf1329-946b-4afd-adf7-f33e1b0d45ec

import Definitions.hex_63.hex_55.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_RecursiveLatticeMembership_MemLamOfIff
import Definitions.hex_8a.hex_3c.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_NegOneZpowEqOfParity
import Theorems.hex_70.hex_f2.Thm_Formalism_L2_PairingIndexBounds_Xf_hfInt_of
import Theorems.hex_81.hex_f8.Thm_Formalism_L2_PairingIndexBounds_Xf_qH_nsmul
import Theorems.hex_aa.hex_a9.Thm_Formalism_L2_PairingIndexBounds_Xf_qH_int
import Theorems.hex_01.hex_28.Thm_Formalism_L2_PairingIndexBounds_Xf_wPh_eq_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Xf
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta
variable {D : D7} {N N' : ℕ}
namespace Formalism.L2.PairingIndexBounds.Xf
theorem _root_.solution (hA : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.HfIntRec) (D : D7) : wPhase D := by
  intro p hpF cc δ hcc hδ hp2 N N' L L' hL x ⟨k, hk⟩
  obtain ⟨m, hq, -⟩ := qH_int _ (hfInt_of hA hcc hδ hL) hk
  have h : (p : ℝ) ^ (2 * k) * qH D (tor0 D cc δ) x = (m : ℝ) := by
    rw [← hq, qH_nsmul]; push_cast; ring
  exact ⟨2 * k, m, h, wPh_eq_of _ hpF.out hp2 h⟩
end Formalism.L2.PairingIndexBounds.Xf
