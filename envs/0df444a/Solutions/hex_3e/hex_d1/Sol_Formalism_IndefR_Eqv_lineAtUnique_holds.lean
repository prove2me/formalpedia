-- Prove2me | solution 1 for Formalism.IndefR.Eqv.lineAtUnique_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:21:43.525183+00:00
-- url     : https://prove2.me/submissions/f0dc4dc7-c66e-4f77-9095-7c2d7b96d693

import Definitions.hex_01.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_AtTauExUniqueHolds
import Definitions.hex_89.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv
import Theorems.hex_e6.hex_5e.Thm_Formalism_IndefR_Eqv_compAt_thetaC
import Theorems.hex_1f.hex_e2.Thm_Formalism_IndefR_Eqv_eq_thetaC


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta NumberField Matrix
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 200000
open Classical
variable (D : D7)
variable (V : HSp D)
namespace Formalism.IndefR.Eqv
theorem _root_.solution : Datum.LineAtUnique D := by
  intro θ hθ m n τ z L L' h h'
  rw [eq_thetaC D hθ] at h h'
  ext1 t
  apply mat_ext D
  · intro τ'
    rw [← compAt_thetaC, ← compAt_thetaC, h.2.2 t τ', h'.2.2 t τ']
  · rw [h.2.1 t, h'.2.1 t]
end Formalism.IndefR.Eqv
