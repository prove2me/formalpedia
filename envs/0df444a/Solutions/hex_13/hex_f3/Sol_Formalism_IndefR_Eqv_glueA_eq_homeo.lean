-- Prove2me | solution 1 for Formalism.IndefR.Eqv.glueA_eq_homeo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:34:00.475783+00:00
-- url     : https://prove2.me/submissions/0996c839-2879-4166-aa80-b50ec3800e0a

import Definitions.hex_01.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_AtTauExUniqueHolds
import Definitions.hex_89.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv
import Theorems.hex_26.hex_16.Thm_Formalism_IndefR_Eqv_G5_tensCoordH_apply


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
namespace Formalism.IndefR.Eqv
theorem _root_.solution (y : Ainf D.host.F ⊗[D.host.F] D.host.E) (z : Af D.host.F ⊗[D.host.F] D.host.E) :
    glueA D y z = (G5.tensCoordH (basE D) (AF D.host.F)).symm
      (fun k => pairA D.host.F ((basA D).repr y k) ((basAf D).repr z k)) := by
  apply (G5.tensCoordH (basE D) (AF D.host.F)).injective
  rw [Homeomorph.apply_symm_apply]
  funext k
  rw [G5.tensCoordH_apply]
  exact repr_glueA D y z k
end Formalism.IndefR.Eqv
