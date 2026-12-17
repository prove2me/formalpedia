-- Prove2me | solution 1 for GlobalTheory.ChernConj.det_re_cHess_comp_conjV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T02:04:34.653782+00:00
-- url     : https://prove2.me/submissions/630be2cf-962f-4d28-ae75-9b27d6864f07

import Mathlib
import Definitions.hex_0b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualRef
import Definitions.hex_2e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousAndExistsConjChart
import Definitions.hex_12.hex_57.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjSmoothOnPreimageCharts
import Definitions.hex_fc.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChIntInvariantUnderConjugation
import Theorems.hex_d0.hex_8e.Thm_GlobalTheory_ChernConj_cHess_comp_conjV
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField MeasureTheory Set Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.ConjChart GlobalTheory.ShFam
open ReciprocityTheory.L2DbarEstimates (V cHess wd wdb)
open scoped ENNReal
open GlobalTheory GlobalTheory.ChernConj
namespace GlobalTheory.ChernConj
theorem _root_.solution (n : ℕ) (g : V n → ℝ) (y : V n) :
    (cHess n ((fun v => (g v : ℂ)) ∘ conjV n) y).det.re =
      (cHess n (fun v => (g v : ℂ)) (conjV n y)).det.re := by
  rw [cHess_comp_conjV]
  have := RingHom.map_det (starRingEnd ℂ) (cHess n (fun v => (g v : ℂ)) (conjV n y))
  rw [RingHom.mapMatrix_apply] at this
  rw [← this, Complex.conj_re]
end GlobalTheory.ChernConj
