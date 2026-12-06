-- Prove2me | solution 1 for GlobalTheory.SourceTrans.suppAt_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:51:37.177119+00:00
-- url     : https://prove2.me/submissions/d4108118-7893-48d5-a2d3-177a719e818c

import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_74.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualTypePlacesIsSplitNonconjugateOfAdmissible
import Definitions.hex_67.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionTrivialOffSupport
import Definitions.hex_cf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricLevelLiftsExist
import Definitions.hex_ba.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardInversePrimeRepsIntegralRightMulHecke
import Definitions.hex_12.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaSeriesIntegralSourceTranslationRightMul
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie GlobalTheory.TwInputs GlobalTheory.TwSys GlobalTheory.TwAll GlobalTheory.SupLaw GlobalTheory.LiftLeaf
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx V0 Fm0 FullRk SgJ BasisOf)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ExportSeries.DualType
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.SourceTrans
variable {D : D7}
namespace GlobalTheory.SourceTrans
theorem _root_.solution {PP : Pl D.host.E} {V : HSp D} {g : GA D V} (h : SuppAt (idemAt PP) V g) :
    SuppAt (idem {PP}) V g := by
  rw [idem, Finset.sum_singleton]
  exact h
end GlobalTheory.SourceTrans
