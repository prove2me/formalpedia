-- Prove2me | solution 1 for QEC.Coding.PeriodicCubical4.fourDimensionalToric_membranePath_linearEnergyBarrier
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-07T06:36:37.713119+00:00
-- url     : https://prove2.me/submissions/00826a34-72ad-4487-8118-4766347ab240

import Definitions.hex_21.hex_7d.Def_QEC_Coding_FourDimensionalToricCode_MembraneSyndrome
import Definitions.hex_25.hex_08.Def_QEC_Coding_Stabilizer_PathEnergy
import Definitions.hex_68.hex_83.Def_QEC_Coding_FourDimensionalToricCode_EnergyBarrierLowerBound
import Theorems.hex_7e.hex_63.Thm_QEC_Coding_PeriodicCubical4_half_le_pathHeight_of_hasPrimalMembraneEndpoint
import Theorems.hex_2b.hex_6e.Thm_QEC_Coding_PeriodicCubical4_half_le_pathHeight_of_hasDualMembraneEndpoint

set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.PeriodicCubical4
open scoped Classical BigOperators
open PauliSymplectic
variable {L : Nat} [NeZero L] [Fact (1 < L)]
namespace QEC.Coding.PeriodicCubical4
theorem _root_.solution
    (γ : PauliErrorPath (ι := Plaquette L))
    (hendpoint : HasPrimalMembraneEndpoint γ ∨ HasDualMembraneEndpoint γ) :
    L / 2 ≤ (toricHamiltonian (L := L)).pathHeight γ := by
  rcases hendpoint with hprimal | hdual
  · exact half_le_pathHeight_of_hasPrimalMembraneEndpoint γ hprimal
  · exact half_le_pathHeight_of_hasDualMembraneEndpoint γ hdual
end QEC.Coding.PeriodicCubical4
