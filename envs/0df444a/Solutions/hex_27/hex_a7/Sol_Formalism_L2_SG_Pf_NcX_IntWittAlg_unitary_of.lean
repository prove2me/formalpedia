-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcX.IntWittAlg.unitary_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:01:52.516134+00:00
-- url     : https://prove2.me/submissions/33f62f36-9e98-4437-9a19-a2b72dbfcb4a

import Mathlib
import Definitions.hex_9a.hex_26.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXIntWittSt
import Definitions.hex_cc.hex_87.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXIntWittAlg
import Theorems.hex_5c.hex_4d.Thm_Formalism_L2_SG_Pf_NcX_IntWittAlg_hform_single
import Theorems.hex_3f.hex_9d.Thm_Formalism_L2_SG_Pf_NcX_IntWittAlg_hform_entry
import Theorems.hex_28.hex_28.Thm_Formalism_UG_P_hform_single


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcX Formalism.L2.SG.Pf.NcX.IntWittAlg
open Matrix Formalism.UG
variable {S : Type} [CommRing S] (s : S →+* S) {n : ℕ} (J : Matrix (Fin n) (Fin n) S)
namespace Formalism.L2.SG.Pf.NcX.IntWittAlg
theorem _root_.solution (T : Matrix (Fin n) (Fin n) S) (h : ∀ z w, hform s J (T *ᵥ z) (T *ᵥ w) = hform s J z w) :
    cT s T * J * T = J := by
  ext i j
  rw [hform_entry, h, hform_single]
end Formalism.L2.SG.Pf.NcX.IntWittAlg
