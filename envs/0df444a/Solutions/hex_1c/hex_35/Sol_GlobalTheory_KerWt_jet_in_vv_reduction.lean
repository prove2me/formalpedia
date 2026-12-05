-- Prove2me | solution 1 for GlobalTheory.KerWt.jet_in_vv_reduction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T22:49:41.32506+00:00
-- url     : https://prove2.me/submissions/6a9303ef-a24c-4588-a484-2160fd1042fc

import Mathlib
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ee.hex_32.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_DualWeylPoint
import Definitions.hex_79.hex_7f.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_TensorBasis
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_ac.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ProdFinEqProdCastLE
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaDistributionUnfolded
import Theorems.hex_52.hex_6d.Thm_GlobalTheory_KerWt_jet_weight
import Theorems.hex_31.hex_bc.Thm_GlobalTheory_KerWt_jetMap_shift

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
namespace GlobalTheory.KerWt
theorem _root_.solution : JetInVVRed := by
  intro h1 h2 K _ _ ι _ a b hab lam lam' n hw J P hP
  rw [jetMap_shift]
  apply h2 K ι b lam'
  have e : (fun τ r => (lam' τ).natW r) = extNu b (fun τ r => (lam τ).natW r + n τ) := by
    funext τ r; exact hw τ r
  rw [e]
  exact jet_weight K ι a b hab J _ _ (h1 K ι a lam n P hP)
end GlobalTheory.KerWt
