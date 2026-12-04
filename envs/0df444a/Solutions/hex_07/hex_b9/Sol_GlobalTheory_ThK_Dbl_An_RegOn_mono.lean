-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.An.RegOn.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T13:55:43.242143+00:00
-- url     : https://prove2.me/submissions/1b47b99e-f592-46d2-ba6a-4f8fbc1de612

import Definitions.hex_1a.hex_d7.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SWFull
import Definitions.hex_f4.hex_bd.Def_Development_WeilBound_ThetaLifts_LatticeBasics_RegOfBound
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.An
open Filter Topology Metric
open scoped BoundedContinuousFunction
variable {X : Type} {h : X → ℝ}
variable [TopologicalSpace X] {g g' : ℂ → X → ℂ} {S S' : Set ℂ} {s₀ : ℂ}
namespace GlobalTheory.ThK.Dbl.An
namespace RegOn
theorem _root_.solution (a : RegOn h g S) (e : S' ⊆ S) : RegOn h g S' :=
  ⟨fun x => (a.hol x).mono e, a.cont.mono (Set.prod_mono e subset_rfl), a.grow.imp fun _ => .imp fun _ b s hs => b s (e hs)⟩
end RegOn
end GlobalTheory.ThK.Dbl.An
