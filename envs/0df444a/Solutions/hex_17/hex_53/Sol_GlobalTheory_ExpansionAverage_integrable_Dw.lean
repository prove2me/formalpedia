-- Prove2me | solution 1 for GlobalTheory.ExpansionAverage.integrable_Dw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:58:48.931698+00:00
-- url     : https://prove2.me/submissions/963c97f6-6c84-491d-b1bc-23f9a8071dd8

import Mathlib
import Definitions.hex_63.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormDwLeSobNorm
import Definitions.hex_96.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAndHasSumKAvg
import Theorems.hex_87.hex_0f.Thm_GlobalTheory_ExpansionAverage_integrable_K
import Theorems.hex_52.hex_55.Thm_GlobalTheory_ExpansionAverage_toMK_mem
import Theorems.hex_6e.hex_7d.Thm_GlobalTheory_TypeSum_Std_continuousOn_Dw
import Theorems.hex_66.hex_b3.Thm_GlobalTheory_TypeSum_continuous_toMK


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined GlobalTheory.TypeSum
open scoped InnerProductSpace Topology
open GlobalTheory GlobalTheory.ExpansionAverage
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {σ : Mx n → (H →L[ℂ] H)}
namespace GlobalTheory.ExpansionAverage
theorem _root_.solution (h : Std ε σ) {e : KG ε → ℂ} (he : Continuous e) {l : List (Mx n)}
    (hl : ∀ X ∈ l, X ∈ lieSet ε) {w : H} (hw : Sm ε σ w) :
    Integrable (fun k : KG ε => e k • Dw σ l (σ (toMK k) w)) (muK ε) :=
  integrable_K (he.smul ((h.continuousOn_Dw hl hw).comp_continuous (continuous_toMK ε) toMK_mem))
end GlobalTheory.ExpansionAverage
