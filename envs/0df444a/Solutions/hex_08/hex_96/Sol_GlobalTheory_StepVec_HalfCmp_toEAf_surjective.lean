-- Prove2me | solution 1 for GlobalTheory.StepVec.HalfCmp.toEAf_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T14:01:54.068265+00:00
-- url     : https://prove2.me/submissions/19942477-b3ee-4b02-a449-f535716dd5da

import Definitions.hex_38.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsRedMap
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_79.hex_94.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitProjAdeleComponentChartProperties
import Definitions.hex_3b.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceMatrixCoordinateOnHalf
import Definitions.hex_ee.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitHalfResidueReductionFunctionEqFrameLocal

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
open GlobalTheory GlobalTheory.StepVec GlobalTheory.StepVec.HalfCmp
variable {D : D7}
namespace GlobalTheory.StepVec.HalfCmp
theorem _root_.solution : Function.Surjective (toEAf D) := by
  intro y
  have hs : Function.Surjective (finPart D) := by
    have h1 : Function.Surjective (sndA D.host.F) := fun b => ⟨(0, b), rfl⟩
    exact TensorProduct.map_surjective (g := (sndA D.host.F).toLinearMap) h1
      (g' := (AlgHom.id D.host.F D.host.E).toLinearMap) Function.surjective_id
  obtain ⟨z, hz⟩ := hs ((Algebra.TensorProduct.comm D.host.F (Af D.host.F) D.host.E).symm y)
  refine ⟨z, ?_⟩
  change (Algebra.TensorProduct.comm D.host.F (Af D.host.F) D.host.E) (finPart D z) = y
  rw [hz]; exact AlgEquiv.apply_symm_apply _ _
end GlobalTheory.StepVec.HalfCmp
