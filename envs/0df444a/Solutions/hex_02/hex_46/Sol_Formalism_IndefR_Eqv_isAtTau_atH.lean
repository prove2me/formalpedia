-- Prove2me | solution 1 for Formalism.IndefR.Eqv.isAtTau_atH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:39:42.517812+00:00
-- url     : https://prove2.me/submissions/37a6e14e-b3d3-4c74-89c2-5898d3639c82

import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
import Definitions.hex_82.hex_65.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousTensMap
import Definitions.hex_01.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_AtTauExUniqueHolds
import Theorems.hex_cd.hex_59.Thm_Formalism_IndefR_Eqv_matA_atH
import Theorems.hex_fe.hex_2f.Thm_Formalism_IndefR_Eqv_infMat_thetaC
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
namespace Formalism.IndefR.Eqv
theorem _root_.solution (τ : D.what₂.Tau) (g : Matrix (Fin V.rank) (Fin V.rank) ℂ) (hg : gᴴ * gramAt D V τ * g = gramAt D V τ) :
    IsAtTau (thetaC D) V τ g (atH D V τ g hg) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_GinfC, matA_atH, fin_atM]
  · rw [infMat_thetaC, matA_atH, psi_atM, if_pos rfl]
  · intro τ' hτ'
    rw [infMat_thetaC, matA_atH, psi_atM, if_neg hτ']
end Formalism.IndefR.Eqv
