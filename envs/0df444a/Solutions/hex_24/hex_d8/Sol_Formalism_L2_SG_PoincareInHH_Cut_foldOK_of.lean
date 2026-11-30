-- Prove2me | solution 1 for Formalism.L2.SG.PoincareInHH.Cut.foldOK_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:52:21.240915+00:00
-- url     : https://prove2.me/submissions/8c81ae06-9cce-4f91-a32e-29927500b7d7

import Mathlib
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
import Definitions.hex_a1.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_WuDecay
import Definitions.hex_5f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHCut

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.PoincareInHH.Cut
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace Formalism.L2.SG.PoincareInHH.Cut
theorem _root_.solution (hK : X.LevelSubgroupCharacter) (hP : PhProps X u hK) (hI : IFinite X u hK) (hR : PhReprod X u hK) :
    WuDecay.FoldOK X u hK := by
  obtain ⟨Ω₀, a, hc, h1, hb⟩ := hR
  refine ⟨hI.1, Ω₀, a, hc, h1, fun T => ⟨fun Ω _ hsub => ⟨(hP T).1, (hP T).2.1, fun y => ?_⟩, hI.2 T⟩⟩
  exact (hb T y).trans (mul_le_mul' le_rfl (lintegral_mono_set hsub))
end Formalism.L2.SG.PoincareInHH.Cut
