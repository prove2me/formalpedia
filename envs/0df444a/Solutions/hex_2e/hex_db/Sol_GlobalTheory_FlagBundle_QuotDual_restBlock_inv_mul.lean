-- Prove2me | solution 1 for GlobalTheory.FlagBundle.QuotDual.restBlock_inv_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:36:58.33616+00:00
-- url     : https://prove2.me/submissions/26143881-117e-41c6-9df9-03d283ebd6c9

import Mathlib
import Definitions.hex_0d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValRSpMapFromSpecStalk
import Definitions.hex_99.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLatticeDualBasisQuotientFrameBlock
import Theorems.hex_07.hex_9a.Thm_GlobalTheory_FlagBundle_QuotDual_restBlock_mul
import Theorems.hex_78.hex_77.Thm_GlobalTheory_FlagBundle_QuotDual_restBlock_one
import Theorems.hex_41.hex_ed.Thm_GlobalTheory_FlagBundle_Fr_det_ne
import Theorems.hex_aa.hex_1f.Thm_GlobalTheory_FlagBundle_Mat_inv_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH GlobalTheory.Cartier GlobalTheory.FlagBundle
noncomputable section
open GlobalTheory GlobalTheory.FlagBundle GlobalTheory.FlagBundle.QuotDual
variable {ι : Type} {m k : ι → ℕ} {K : Type} [Field K]
namespace GlobalTheory.FlagBundle.QuotDual
theorem _root_.solution {O : Subring K} (τ : ι) {g : Mat m K} (hg : Par k O g) :
    restBlock k τ g⁻¹ * restBlock k τ g = 1 := by
  rw [← restBlock_mul τ _ hg, Mat.inv_mul hg.det_ne, restBlock_one]
end GlobalTheory.FlagBundle.QuotDual
