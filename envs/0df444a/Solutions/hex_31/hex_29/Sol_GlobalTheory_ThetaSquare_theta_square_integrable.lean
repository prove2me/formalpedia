-- Prove2me | solution 1 for GlobalTheory.ThetaSquare.theta_square_integrable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:14:41.818487+00:00
-- url     : https://prove2.me/submissions/2ef21520-bb0d-4108-918e-4c0dd16388ca

import Mathlib
import Definitions.hex_97.hex_d5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HermitianSymplecticScalars
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_fe.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfPderivStable
import Definitions.hex_0b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaSquareIntegrable
import Theorems.hex_11.hex_e4.Thm_GlobalTheory_ThetaSquare_cocompact
import Theorems.hex_d6.hex_cc.Thm_GlobalTheory_ThetaSquare_squareIntegrable
import Theorems.hex_f7.hex_56.Thm_GlobalTheory_ThetaSquare_heisUnitary
import Theorems.hex_80.hex_0d.Thm_GlobalTheory_ThetaSquare_derSkew
import Theorems.hex_dd.hex_d4.Thm_GlobalTheory_ThetaSquare_derComm
import Theorems.hex_20.hex_c2.Thm_GlobalTheory_ThetaSquare_finRealComm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.Ker (ipO)
open GlobalTheory.OrientedHeis GlobalTheory.FockCompare GlobalTheory.IndefiniteRowSideFullHecke.HermitianSymplecticScalars
open scoped TensorProduct ComplexConjugate
open GlobalTheory GlobalTheory.ThetaSquare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {V W : HSp D}
namespace GlobalTheory.ThetaSquare
theorem _root_.solution (D : D7) : ThetaSquareIntegrable D :=
  fun V W => ⟨cocompact V W, fun _ hψ => ⟨squareIntegrable hψ, heisUnitary hψ,
    fun _ hθ => ⟨derSkew hψ hθ, derComm hψ hθ, finRealComm hθ⟩⟩⟩
end GlobalTheory.ThetaSquare
