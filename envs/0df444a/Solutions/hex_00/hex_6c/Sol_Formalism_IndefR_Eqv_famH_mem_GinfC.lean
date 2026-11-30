-- Prove2me | solution 1 for Formalism.IndefR.Eqv.famH_mem_GinfC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:24:47.560844+00:00
-- url     : https://prove2.me/submissions/afc0fcee-5f5d-43d1-8ad7-b9689119fac4

import Definitions.hex_01.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_AtTauExUniqueHolds
import Definitions.hex_89.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv
import Theorems.hex_07.hex_de.Thm_Formalism_IndefR_Eqv_mem_GinfC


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
variable (V : HSp D)
namespace Formalism.IndefR.Eqv
theorem _root_.solution (gs : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ) (hgs : IsUnitFam D V gs) :
    famH D V gs hgs ∈ GinfC V :=
  (mem_GinfC D V _).mpr (fin_famM D V gs)
end Formalism.IndefR.Eqv
