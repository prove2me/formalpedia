-- Prove2me | solution 1 for Formalism.IndefR.Eqv.mem_GinfC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:00:13.849157+00:00
-- url     : https://prove2.me/submissions/cbbc7868-cd7b-4d65-902b-66188f9aba6c

import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
import Definitions.hex_82.hex_65.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousTensMap
import Definitions.hex_01.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_AtTauExUniqueHolds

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
theorem _root_.solution (h : GA D V) : h ∈ GinfC V ↔ (matA D V h).map (finPart D) = 1 := by
  unfold GinfC
  rw [MonoidHom.mem_ker]
  unfold finHom
  rw [Units.ext_iff]
  exact Iff.rfl
end Formalism.IndefR.Eqv
