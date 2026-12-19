-- Prove2me | Definitions.hex_14.hex_ea.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_TeichmullerRootsUnity_RootsUnityPullback_MmPull
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_TeichmullerRootsUnity_RootsUnityPullback_MmPull
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-19T00:24:31.225435+00:00
-- url     : https://prove2.me/theorems/14eae96c-e26f-56c8-b6f1-b33881d51444
-- title:
--   Mm Pull
-- statement:
--   Definitions and structural lemmas for Mm Pull, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/TeichmullerRootsUnity/RootsUnityPullback/MmPull.lean

import Definitions.hex_b5.hex_79.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_TeichmullerRootsUnity_TUnit
import Definitions.hex_6f.hex_4c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusFactorisation_PullT
import Theorems.hex_e2.hex_8c.Thm_CrystallineSemistableComparison_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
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
set_option maxHeartbeats 1000000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct GroundTheory.PAdicHodge GlobalTheory.LogCris DividedPowers
namespace CrystallineSemistableComparison.crystallineComparison.PinP
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
def mm (r : Res l K) (M : Model l K) (n : ℕ) {N : ℕ} (hT : Pb.Mid.TeichmullerCongruence r N) : MuMor r M n :=
  (Pb.bWMor r M n).comp (σ'' := r.w) (Pb.Mid.muMor r M n hT)
end CrystallineSemistableComparison.crystallineComparison.PinP


