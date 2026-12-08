-- Prove2me | solution 1 for GlobalTheory.VacLoc.pairA_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T00:42:49.448523+00:00
-- url     : https://prove2.me/submissions/1b9d9e82-2abd-4d61-b4aa-d6ba03218ab4

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_a6.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EvalVIndP
import Definitions.hex_94.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HomLatticePlaceCutSmulMemOpenSubgroupStatement
import Definitions.hex_11.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HomLatticeCompletionCutIntegralPropertiesStatement
import Definitions.hex_00.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergOperatorDisjointSupportSmulAddStatement
import Definitions.hex_c9.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaLatticeVacuumOfCarriesLatticeCompletionsStatement
import Definitions.hex_4e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CarriesLatticeCompletionOfTrivialAtPlacesStatement
import Definitions.hex_b2.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatticeVacuumIffPlacewise

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.VacLoc
variable {D : D7}
namespace GlobalTheory.VacLoc
theorem _root_.solution : pairA D.host.F 0 (0 : Af D.host.F) = 0 := rfl
end GlobalTheory.VacLoc
