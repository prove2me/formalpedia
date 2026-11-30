-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SurjectionOntoH4.tdeg_oneE_inr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:27:21.19913+00:00
-- url     : https://prove2.me/submissions/4eaadc69-e161-443c-a53c-d3240f5ec647

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_92.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CombinatorialCechAcyclic
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing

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
theorem _root_.solution (j : Fin d) : tdeg (oneE (Sum.inr j) : Gam n d) = 1 := by
  simp [tdeg, oneE, Pi.single_apply]
end GlobalTheory.CompanionTheory.SurjectionOntoH4
