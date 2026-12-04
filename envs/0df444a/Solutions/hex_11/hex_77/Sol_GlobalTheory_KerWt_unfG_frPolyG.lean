-- Prove2me | solution 1 for GlobalTheory.KerWt.unfG_frPolyG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T20:19:27.788172+00:00
-- url     : https://prove2.me/submissions/e836cb63-0741-4d6c-9fa7-a3eb77de5fd3

import Mathlib
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ee.hex_32.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_DualWeylPoint
import Definitions.hex_79.hex_7f.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_TensorBasis
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_ac.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ProdFinEqProdCastLE
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaDistributionUnfolded
import Theorems.hex_18.hex_f8.Thm_GlobalTheory_KerWt_frInvG_spec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.KerWt
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Th1.H
open MvPolynomial Formalism.L2.DIV
variable {ι : Type} [Fintype ι] {a b : ℕ} {Y Y' : Type}
namespace GlobalTheory.KerWt
theorem _root_.solution {fr : Y → ι → Matrix (Fin a) (Fin a) ℂ} (hinj : Function.Injective (frPolyG fr)) (fr' : Y' → ι → Matrix (Fin b) (Fin b) ℂ)
    (cD : ι → ℂ) (Θ : VCx ι a b → ℂ) (Q : Pol ℂ ι a) :
    unfG fr fr' cD Θ (frPolyG fr Q) = frPolyG fr' (jetMap (jetC cD Θ) (fun _ => 0) Q) := by
  have h : frInvG fr (frPolyG fr Q) = Q := LinearMap.congr_fun (frInvG_spec hinj) Q
  unfold unfG
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h]
end GlobalTheory.KerWt
