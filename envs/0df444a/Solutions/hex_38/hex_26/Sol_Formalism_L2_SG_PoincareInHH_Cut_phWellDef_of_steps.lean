-- Prove2me | solution 1 for Formalism.L2.SG.PoincareInHH.Cut.phWellDef_of_steps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:53:09.023282+00:00
-- url     : https://prove2.me/submissions/d2556e81-3d15-479e-962c-3d0b76363511

import Mathlib
import Definitions.hex_5f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHCut
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Theorems.hex_bb.hex_0f.Thm_Formalism_L2_SG_PoincareInHH_Cut_nfinConj_holds
import Theorems.hex_f6.hex_67.Thm_Formalism_L2_SG_PoincareInHH_Cut_nfinGroup_holds
import Theorems.hex_0a.hex_48.Thm_Formalism_L2_SG_PoincareInHH_Cut_levelDec_of
import Theorems.hex_8c.hex_b1.Thm_Formalism_L2_SG_PoincareInHH_Cut_phWellDef_of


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
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace Formalism.L2.SG.PoincareInHH.Cut
theorem _root_.solution (hK : X.LevelSubgroupCharacter) (hS : KsetSplit X u) (hN : UnipotentConjugateInLevel X u) : PhWellDef X u hK :=
  phWellDef_of X u hK nfinGroup_holds (nfinConj_holds X u) (levelDec_of X u hK hS hN)
end Formalism.L2.SG.PoincareInHH.Cut
