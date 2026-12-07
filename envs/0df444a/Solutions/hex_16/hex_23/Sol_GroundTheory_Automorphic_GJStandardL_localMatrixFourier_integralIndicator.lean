-- Prove2me | solution 1 for GroundTheory.Automorphic.GJStandardL.localMatrixFourier_integralIndicator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:25:28.295926+00:00
-- url     : https://prove2.me/submissions/23e3135d-3dc1-4971-a7b8-9e13768e5f19

import Mathlib
import Definitions.hex_b6.hex_82.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLTensor
import Definitions.hex_8c.hex_fb.Def_GroundTheory_AutomorphicForms_RestrictedAddHaarProduct
import Definitions.hex_17.hex_fd.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixLocal
import Definitions.hex_4e.hex_d7.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalPlace
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Definitions.hex_b5.hex_6e.Def_GroundTheory_LocalFields_LocalZetaEpsilon
import Definitions.hex_dc.hex_bc.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLFourier
import Theorems.hex_5d.hex_0a.Thm_GroundTheory_Automorphic_GJStandardL_localMatrixFourier_integralIndicator_of_conductor
import Theorems.hex_e1.hex_33.Thm_GroundTheory_Automorphic_GJStandardL_addCharConductor_eq_zero
import Theorems.hex_31.hex_f4.Thm_GroundTheory_Global_continuous_localAdelicChar
import Theorems.hex_2e.hex_d0.Thm_GroundTheory_Global_localAdelicChar_ne_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set Topology IsDedekindDomain NumberField NumberField.mixedEmbedding Matrix
open scoped NumberField.AdeleRing RestrictedProduct SchwartzMap Classical ENNReal NNReal ValuativeRel nonZeroDivisors
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJStandardL
open GodementJacquet GLnLocal GJMatrix GroundTheory.Global GroundTheory.LocalField
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.GJStandardL
theorem _root_.solution {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ ramifiedPlaces K) :
    localMatrixFourier (localAdelicChar K v) (integralIndicator (v.adicCompletion K) n) =
      integralIndicator (v.adicCompletion K) n :=
  localMatrixFourier_integralIndicator_of_conductor (continuous_localAdelicChar v)
    (localAdelicChar_ne_one v) (addCharConductor_eq_zero hv)
end GroundTheory.Automorphic.GJStandardL
