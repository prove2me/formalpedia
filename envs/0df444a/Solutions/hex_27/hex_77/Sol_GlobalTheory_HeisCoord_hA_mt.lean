-- Prove2me | solution 1 for GlobalTheory.HeisCoord.hA_mt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T08:28:43.851034+00:00
-- url     : https://prove2.me/submissions/dc7c9454-e11b-4260-97a1-4c3cd911a1bf

import Mathlib
import Definitions.hex_b3.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsBesPosOfBesselTied
import Definitions.hex_c7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselCharacterGenericCharacterLaws
import Definitions.hex_99.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ThetaUnipotentConjugation
import Theorems.hex_11.hex_ec.Thm_GlobalTheory_HeisCoord_dot_cT
import Theorems.hex_2b.hex_0a.Thm_GlobalTheory_HeisCoord_hA_dot
import Theorems.hex_2e.hex_d0.Thm_GlobalTheory_HeisCoord_mt_unitary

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
theorem _root_.solution (B : HSp D) (g : GA D B) (x y : Fin B.rank → AE D) :
    hA B (Formalism.L2.Theta.mt B g *ᵥ x) (Formalism.L2.Theta.mt B g *ᵥ y) = hA B x y := by
  rw [hA_dot, hA_dot, dot_cT, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mt_unitary]
end GlobalTheory.HeisCoord
