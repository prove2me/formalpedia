-- Prove2me | solution 1 for GlobalTheory.HeisCoord.mt_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:17:25.98019+00:00
-- url     : https://prove2.me/submissions/240b9a18-3b49-481c-8885-b6c1a51e0188

import Mathlib
import Definitions.hex_b3.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsBesPosOfBesselTied
import Definitions.hex_c7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselCharacterGenericCharacterLaws
import Definitions.hex_99.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ThetaUnipotentConjugation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Per MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.BesselData (hA vecA actV)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HeisCoord
open GlobalTheory.IndefiniteRowSideFullHecke.HeisenbergWeilMatrices (gramA gramInvA)
open Matrix
variable {D : D7}
namespace GlobalTheory.HeisCoord
theorem _root_.solution (B : HSp D) (g : GA D B) :
    Formalism.UG.cT (cA D) (Formalism.L2.Theta.mt B g) * gramA B * Formalism.L2.Theta.mt B g = gramA B := g.2
end GlobalTheory.HeisCoord
