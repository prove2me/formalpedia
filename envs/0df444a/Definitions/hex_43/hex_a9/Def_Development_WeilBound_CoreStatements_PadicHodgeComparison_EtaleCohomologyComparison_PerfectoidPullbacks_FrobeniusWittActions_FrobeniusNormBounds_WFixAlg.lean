-- Prove2me | Definitions.hex_43.hex_a9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_FrobeniusNormBounds_WFixAlg
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_FrobeniusNormBounds_WFixAlg
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T14:44:49.710529+00:00
-- url     : https://prove2.me/theorems/43a96e92-1da9-5a54-9df7-c678b880f397
-- title:
--   WFix Alg
-- statement:
--   Definitions and structural lemmas for WFix Alg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/FrobeniusWittActions/FrobeniusNormBounds/WFixAlg.lean

import Mathlib
import Definitions.hex_6f.hex_d3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_IsUnitWitt
import Definitions.hex_a8.hex_0c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BcrisRegularPeriodRing
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GroundTheory.PAdicHodge
namespace CrystallineSemistableComparison.Pb.G3
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
variable (K) in

def iZ : ℤ_[l] →+* OK l K :=
  ((algebraMap ℚ_[l] K).comp PadicInt.Coe.ringHom).codRestrict (OK l K) fun a => by
    show K.val.toRingHom (algebraMap ℚ_[l] K a) ∈ normInteger (PadicAlgCl l)
    rw [mem_normInteger]
    change ‖K.val (algebraMap ℚ_[l] K a)‖ ≤ 1
    rw [K.val.commutes, PadicAlgCl.norm_extends]
    exact a.2
end CrystallineSemistableComparison.Pb.G3


