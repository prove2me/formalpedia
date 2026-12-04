-- Prove2me | solution 1 for P2M_Formalism_L2_SG_Pf_UnipB_JB__mul_JB_83d62f7dad5f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T14:00:42.872866+00:00
-- url     : https://prove2.me/submissions/a4e97294-cbc7-4752-bdb5-e08e8f9c9eee

import Mathlib
import Definitions.hex_3d.hex_28.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipTool
import Definitions.hex_72.hex_61.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SCompact
import Definitions.hex_05.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipBasis
import Theorems.hex_5f.hex_f5.Thm_P2M_Formalism_L2_SG_Pf_UnipB_JB_mul_JB__48d1fe0d1ff3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.UnipB
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.Pf.Unip
variable {D : D7} (X : HidaSetting D)
variable (u : D.what₂.Word)
namespace Formalism.L2.SG.Pf.UnipB
theorem _root_.solution : JB' X * JB X = 1 := by
  rw [← Matrix.inv_eq_right_inv (JB_mul_JB' X)]
  exact Matrix.nonsing_inv_mul _ (Matrix.isUnit_det_of_right_inverse (JB_mul_JB' X))
end Formalism.L2.SG.Pf.UnipB
