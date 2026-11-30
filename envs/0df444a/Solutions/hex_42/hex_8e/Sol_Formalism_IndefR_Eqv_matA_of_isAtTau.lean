-- Prove2me | solution 1 for Formalism.IndefR.Eqv.matA_of_isAtTau
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T13:07:40.788195+00:00
-- url     : https://prove2.me/submissions/9d6ddf3a-ed54-4025-9dc0-996ed74a596d

import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
import Definitions.hex_82.hex_65.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousTensMap
import Definitions.hex_01.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_AtTauExUniqueHolds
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
theorem _root_.solution {τ : D.what₂.Tau} {g : Matrix (Fin V.rank) (Fin V.rank) ℂ} {h : GA D V}
    (hh : IsAtTau (thetaC D) V τ g h) : matA D V h = atM D V τ g := by
  obtain ⟨h1, h2, h3⟩ := hh
  apply mat_ext D
  · intro τ'
    rw [psi_atM, ← infMat_thetaC]
    split_ifs with e
    · subst e
      exact h2
    · exact h3 τ' e
  · rw [fin_atM]
    exact (mem_GinfC D V h).mp h1
end Formalism.IndefR.Eqv
