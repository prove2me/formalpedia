-- Prove2me | solution 1 for PositivityTheory.ThKRed.HK.hasProd_euler
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:42:02.324204+00:00
-- url     : https://prove2.me/submissions/1825ec07-20ea-49dd-9f64-b1690b4e34d7

import Mathlib
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFinSetSplitPlacesCoprimeConductor
import Definitions.hex_72.hex_2f.Def_GroundTheory_GlobalFields_TateThesis_Nonvanishing
import Definitions.hex_23.hex_7a.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheorem
import Definitions.hex_6b.hex_78.Def_Development_WeilBound_ThetaLifts_Reductions_WeightConstants_Bridge
import Theorems.hex_34.hex_3d.Thm_PositivityTheory_ThKRed_HK_euler_eq
import Theorems.hex_a7.hex_97.Thm_Formalism_L2_Host_unif_spec
import Theorems.hex_61.hex_bb.Thm_GroundTheory_Global_HeckeCharacter_LFunction_hasProd_all


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKRed PositivityTheory.ThKRed.HK
open NumberField IsDedekindDomain Complex Topology
open NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open GroundTheory.Global GroundTheory.Global.IdeleGroup
open Formalism.L2.Host (HChar atInf atFin unif unif_spec)
open GlobalTheory.CMVal (IsHeckeL IsCMType eulerFactor)
variable {E : Type} [Field E] [NumberField E]
namespace PositivityTheory.ThKRed.HK
theorem _root_.solution (χ : HChar E) (hu : χ.IsUnitary) {s : ℂ} (hs : 1 < s.re) :
    HasProd (eulerFactor χ s) ((hc χ hu).LFunction s) := by
  rw [funext (euler_eq χ hu s)]
  exact (hc χ hu).LFunction_hasProd_all hs
end PositivityTheory.ThKRed.HK
