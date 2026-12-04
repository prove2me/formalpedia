-- Prove2me | solution 1 for P2M_Formalism_L2_SG_Pf_UnipB_Bv__rv_e9aaab2ef549
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T13:53:56.290149+00:00
-- url     : https://prove2.me/submissions/9c18bf9a-026d-4d7e-9c01-0be323b620c6

import Mathlib
import Definitions.hex_3d.hex_28.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipTool
import Definitions.hex_72.hex_61.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SCompact
import Definitions.hex_05.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipBasis
import Theorems.hex_c0.hex_65.Thm_P2M_Formalism_L2_SG_Pf_UnipB_Bv__mul_Bv_8afb7f4bda16
import Theorems.hex_9a.hex_7c.Thm_Formalism_L2_SG_Pf_UnipB_Bv_col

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
variable (v : InfinitePlace X.B.I.F)
namespace Formalism.L2.SG.Pf.UnipB
theorem _root_.solution (k : Kap X) : Bv' X v *ᵥ rv X.B.I v (bv X k) = Pi.single k 1 := by
  rw [← Bv_col, Matrix.mulVec_mulVec, Bv'_mul_Bv, Matrix.one_mulVec]
end Formalism.L2.SG.Pf.UnipB
