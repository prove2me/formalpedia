-- Prove2me | solution 1 for GlobalTheory.TorRef.polGlueSt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:11:50.590179+00:00
-- url     : https://prove2.me/submissions/f6c5235f-39dc-4d4a-ab93-09d543ea949e

import Mathlib
import Definitions.hex_20.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsChartOf
import Definitions.hex_a6.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialMapHoldsStatement
import Definitions.hex_dd.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationRayEventuallyStatement
import Definitions.hex_fb.hex_64.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConeConditionsCoverModelsStatement
import Definitions.hex_cd.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationOnCoverGluesStatement
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationCoverTwistedInvariantStatement
import Definitions.hex_5b.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationGlueHolds
import Theorems.hex_a5.hex_60.Thm_GlobalTheory_TorRef_isTwInv_comb
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_25.hex_5a.Thm_GlobalTheory_T_cone_conditions_cover_models
import Theorems.hex_9d.hex_06.Thm_GlobalTheory_T_polarization_cover_twisted_invariant
import Theorems.hex_75.hex_3a.Thm_GlobalTheory_T_polarization_on_cover_glues
import Theorems.hex_c3.hex_ca.Thm_GlobalTheory_T_polarization_ray_eventually
import Theorems.hex_d4.hex_6c.Thm_GlobalTheory_T_polynomial_map_holds
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.TorRef
open GlobalTheory GlobalTheory.TorRef
namespace GlobalTheory.TorRef
theorem _root_.solution : PolGlueSt := by
  intro E _ _ _ H D l Xo c I _ R _ a b ω C ψ φ k Cn hψ hφ hcov hC
  obtain ⟨bb, N, T₀, hb, hN, hp⟩ := GlobalTheory.T.polarization_ray_eventually C ψ φ k (fun i => (hC i).2)
  choose BD hBD using hp T₀ le_rfl
  have htw := fun T => isTwInv_comb hψ hφ (N * T) bb
  obtain ⟨Z, u, hu⟩ := GlobalTheory.T.polarization_cover_twisted_invariant GlobalTheory.T.polynomial_map_holds C _ _ BD (htw T₀) hcov hBD
  refine ⟨Z, GlobalTheory.T.cone_conditions_cover_models Cn Z C u hcov hu (fun i => (hC i).1), bb, N, T₀, hb, hN, fun T hT => ?_⟩
  choose BD' hBD' using hp T hT
  exact GlobalTheory.T.polarization_on_cover_glues GlobalTheory.T.polynomial_map_holds Z C u _ _ BD' (htw T) hcov hu hBD'
end GlobalTheory.TorRef
