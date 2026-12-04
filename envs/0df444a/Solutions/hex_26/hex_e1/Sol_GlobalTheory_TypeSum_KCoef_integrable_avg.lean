-- Prove2me | solution 1 for GlobalTheory.TypeSum.KCoef.integrable_avg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:07:15.986183+00:00
-- url     : https://prove2.me/submissions/b1b5e617-068d-451d-9e99-55117fd613ba

import Mathlib
import Definitions.hex_63.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormDwLeSobNorm
import Definitions.hex_81.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InnerKAvgNeZero
import Theorems.hex_76.hex_aa.Thm_GlobalTheory_TypeSum_KCoef_continuous_orbit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined GlobalTheory.TypeSum
open scoped InnerProductSpace Topology
open GlobalTheory GlobalTheory.TypeSum GlobalTheory.TypeSum.KCoef
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Mx n → (H →L[ℂ] H)}
namespace GlobalTheory.TypeSum.KCoef
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) {e : KG ε → ℂ} (he : Continuous e) (w : H) :
    Integrable (fun k : KG ε => e k • σ (toMK k) w) (muK ε) :=
  (he.smul (continuous_orbit hσ w)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
end GlobalTheory.TypeSum.KCoef
