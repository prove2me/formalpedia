-- Prove2me | solution 1 for GlobalTheory.PlaceComponent.idem_mul_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T21:22:52.643007+00:00
-- url     : https://prove2.me/submissions/7ad0dfe7-2513-4b7a-8225-2163d304c369

import Mathlib
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_49.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsArchEquivEq
import Definitions.hex_29.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicUnitaryComponentAtPlaceLaws
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_57.hex_0c.Thm_GlobalTheory_AutFunCompare_sgW_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.PlaceComponent
variable {D : D7}
namespace GlobalTheory.PlaceComponent
theorem _root_.solution (p : Place D) : idem D p * idem D p = idem D p := by
  cases p with
  | inl v =>
    change algebraMap (AF D.host.F) (AE D) _ * algebraMap (AF D.host.F) (AE D) _ = algebraMap (AF D.host.F) (AE D) _
    rw [← map_mul]
    refine congrArg _ (Prod.ext (mul_zero _) ?_)
    exact (GlobalTheory.AdelicU.singleFin_mul v 1 1).symm.trans (by rw [mul_one]; rfl)
  | inr τ =>
    change algebraMap (AF D.host.F) (AE D) _ * algebraMap (AF D.host.F) (AE D) _ = algebraMap (AF D.host.F) (AE D) _
    rw [← map_mul]
    refine congrArg _ (Prod.ext ?_ (mul_zero _))
    exact (GlobalTheory.AutFunCompare.sgW_mul (plTau D τ) 1 1).symm.trans (by rw [mul_one]; rfl)
end GlobalTheory.PlaceComponent
