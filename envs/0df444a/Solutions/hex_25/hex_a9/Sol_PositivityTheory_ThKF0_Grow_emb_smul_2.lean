-- Prove2me | solution 2 for PositivityTheory.ThKF0.Grow.emb_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:42:02.104137+00:00
-- url     : https://prove2.me/submissions/418bf119-95fd-4be1-93ca-fbbfcdf9b91a

import Definitions.hex_b9.hex_83.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowLine
import Definitions.hex_3d.hex_91.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowSplit
import Definitions.hex_2c.hex_1a.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_ContinuousOfMem
import Theorems.hex_15.hex_c4.Thm_PositivityTheory_ThKF0_Grow_inf_smul
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.Grow
open scoped Matrix NNReal ENNReal Classical SchwartzMap LineDeriv
open NumberField IsDedekindDomain MeasureTheory Filter Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open PositivityTheory.ThKF0.Split
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
omit [Fintype κ]
namespace PositivityTheory.ThKF0.Grow
theorem _root_.solution (t : ℝ) (w : V F κ × V F κ) : emb (t • w) = realAd F t • emb w :=
  Prod.ext (funext fun i => inf_smul t (w.1 i)) (funext fun i => inf_smul t (w.2 i))
end PositivityTheory.ThKF0.Grow
