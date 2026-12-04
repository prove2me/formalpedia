-- Prove2me | solution 1 for Formalism.L2.SG.Pf.SlabNDensePf.cg_BB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T13:48:20.760183+00:00
-- url     : https://prove2.me/submissions/83004bf2-30ef-4f75-96ee-f0eb1072e333

import Mathlib
import Definitions.hex_e8.hex_35.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabNDenseCong
import Definitions.hex_9b.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SkewHermitianApproximation
import Theorems.hex_5d.hex_5d.Thm_P2M_Formalism_L2_SG_Pf_UnipB_Bm_mul_Bm__5d107ce54eb5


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
open scoped Classical TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.SlabNDensePf
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.Pf.Unip Formalism.L2.SG.Pf.UnipB
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.Pf.SlabNDensePf
theorem _root_.solution : Bf X * Bf' X = 1 := by
  unfold Bf Bf'
  rw [← Matrix.map_mul, Bm_mul_Bm']
  exact Matrix.map_one _ (map_zero _) (map_one _)
end Formalism.L2.SG.Pf.SlabNDensePf
