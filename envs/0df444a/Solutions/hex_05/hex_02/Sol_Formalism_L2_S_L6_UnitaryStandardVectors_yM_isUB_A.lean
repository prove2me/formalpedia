-- Prove2me | solution 1 for Formalism.L2.S.L6.UnitaryStandardVectors.yM_isUB_A
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:28:48.524486+00:00
-- url     : https://prove2.me/submissions/c8a971c5-a846-4ec8-b5d4-1f825c35069a

import Mathlib
import Definitions.hex_49.hex_0b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ContinuousCw
import Definitions.hex_93.hex_0f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_SubOneMulVec
import Theorems.hex_74.hex_16.Thm_Formalism_L2_S_L6_UnitaryStandardVectors_hZ_w
import Theorems.hex_15.hex_0c.Thm_Formalism_L2_S_L6_UnitaryStandardVectors_isUB_A
import Theorems.hex_00.hex_0d.Thm_Formalism_L2_S_L6_UnitaryStandardVectors_isUB_Cw
import Theorems.hex_52.hex_65.Thm_Formalism_L2_S_L6_UnitaryStandardVectors_piW_anti
import Theorems.hex_f4.hex_8b.Thm_Formalism_L2_S_L6_UnitaryStandardVectors_piW_blk
import Theorems.hex_07.hex_71.Thm_Formalism_L2_S_L6_UnitaryStandardVectors_piW_invol


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Matrix Topology
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.L6 Formalism.L2.S.L6.UnitaryStandardVectors
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.Pf.Carrier.JointQuot
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u u' : D.what₂.Word) (w : Point D.host.E (D.R.rS + 1))
  (v : InfinitePlace X.B.I.F)
variable (hw : OkPt X u u' w)
include hw
namespace Formalism.L2.S.L6.UnitaryStandardVectors
theorem _root_.solution (c : FreeE w → ℂ) : IsUB (blkW w) (Am (X.B.I.ε v) (Fw X u v) (Gw X u u' w v) (Cw w c)) := by
  unfold Am
  exact isUB_A (piW w) (fun a => piW_invol (w := w) a) (fun a => piW_blk (w := w) a)
    (fun a b h hab => piW_anti (w := w) a b h hab) (Zm (X.B.I.ε v) (Fw X u v) (Gw X u u' w v))
    (fun c b => hZ_w (X := X) (u := u) (u' := u') (w := w) hw v c b) (isUB_Cw w c)
end Formalism.L2.S.L6.UnitaryStandardVectors
