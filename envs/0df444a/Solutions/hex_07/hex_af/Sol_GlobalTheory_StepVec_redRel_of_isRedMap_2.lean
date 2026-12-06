-- Prove2me | solution 2 for GlobalTheory.StepVec.redRel_of_isRedMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T20:43:55.632487+00:00
-- url     : https://prove2.me/submissions/2896d09f-8eb0-43de-95f2-339de237f54e

import Mathlib
import Definitions.hex_38.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsRedMap
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_2d.hex_00.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalLevelDatumEqFunctionOfResidueReduction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor GlobalTheory.StepVec
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.StepVec
variable {D : D7}
namespace GlobalTheory.StepVec
theorem _root_.solution {v : FinPl D} {φ : SplitProj D v} {PP : Formalism.L2.DIV.Pl D.host.E}
    {r : v.adicCompletionIntegers D.host.F →+* Formalism.L2.DIV.kP PP} (hr : IsRedMap φ PP r)
    (x : v.adicCompletionIntegers D.host.F) : RedRel φ PP (x : Fv D.host.F v) (r x) :=
  (hr.2.2.1 _ _).2 ⟨x.2, rfl⟩
end GlobalTheory.StepVec
