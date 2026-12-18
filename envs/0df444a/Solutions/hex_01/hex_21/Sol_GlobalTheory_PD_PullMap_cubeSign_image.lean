-- Prove2me | solution 1 for GlobalTheory.PD.PullMap.cubeSign_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T00:59:28.019545+00:00
-- url     : https://prove2.me/submissions/95bd7797-0f47-48f0-931d-9b2b31f54f57

import Mathlib
import Definitions.hex_80.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SortSign
import Definitions.hex_17.hex_74.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FlatHermRootLineDegree
import Theorems.hex_0a.hex_c7.Thm_GlobalTheory_PD_PullMap_cubeSign_eq_prod
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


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
open CategoryTheory AlgebraicGeometry KaehlerDifferential GlobalTheory GlobalTheory.PD GlobalTheory.CechDR GlobalTheory.HodgeCoh ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PD GlobalTheory.PD.PullMap
variable {ι κ : Type} [LinearOrder ι] [LinearOrder κ]
namespace GlobalTheory.PD.PullMap
theorem _root_.solution {τ : κ → ι} {t : Finset κ} (h : Set.InjOn τ t) (i : κ) :
    cubeSign (t.image τ) (τ i) = ∏ a ∈ t, (if τ a < τ i then (-1 : ℤ) else 1) := by
  rw [cubeSign_eq_prod, Finset.prod_image (by intro x hx y hy hxy; exact h hx hy hxy)]
end GlobalTheory.PD.PullMap
