-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SurjectionOntoH4.wv_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:36:25.735371+00:00
-- url     : https://prove2.me/submissions/62e32eea-03b0-47b7-9af4-11ce569df41a

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_92.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CombinatorialCechAcyclic
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Theorems.hex_82.hex_7f.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_ratE_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4
open CrystallineSemistableComparison.Onto
variable (n d : ℕ)
variable {n d}
variable (K : Type) [Field K]
variable {K}
namespace GlobalTheory.CompanionTheory.SurjectionOntoH4
theorem _root_.solution {S : Finset (Fin d)} {k : Fin d} (hk : k ∈ S) (e : E n d) : wv k e ∈ (cone S : AddSubmonoid (Gam n d)) := by
  rcases e with l | j
  · exact oneE_mem S _
  · simp only [wv]
    split_ifs
    · exact oneE_mem S _
    · exact ratE_mem hk j
end GlobalTheory.CompanionTheory.SurjectionOntoH4
