-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.adAd_val_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T16:01:47.808269+00:00
-- url     : https://prove2.me/submissions/d6f56435-d251-4ae3-a061-a8c6e5ff1244

import Mathlib
import Definitions.hex_5d.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IsSplitFrame
import Definitions.hex_d4.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxDAdP
import Theorems.hex_3e.hex_b9.Thm_PI_UnitaryDimensionFormula_adAd_val_g

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open NumberField IsDedekindDomain
open PI PI.UnitaryDimensionFormula
variable {F : Type} [Field F] [NumberField F]
namespace PI.UnitaryDimensionFormula
theorem _root_.solution (g : ℕ) (v : HeightOneSpectrum (𝓞 F)) (h : (g : 𝓞 F) ∈ v.asIdeal) :
    Valued.v (g : v.adicCompletion F) < 1 := by
  rw [adAd_val_g]; exact (v.intValuation_lt_one_iff_mem _).2 h
end PI.UnitaryDimensionFormula
