-- Prove2me | Definitions.hex_10.hex_ff.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_RhoActionCup_RHofTrGen
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_RhoActionCup_RHofTrGen
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T06:41:52.564785+00:00
-- url     : https://prove2.me/theorems/10fff339-2eaf-5dd2-941c-1e5ba0468c6f
-- title:
--   RHof Tr Gen
-- statement:
--   Definitions and structural lemmas for RHof Tr Gen, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/LevelChainValuations/RhoActionCup/RHofTrGen.lean

import Mathlib
import Definitions.hex_b4.hex_09.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_RhoFirstChernLaw
import Definitions.hex_dd.hex_8f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_DividedPowerReduction_CoefficientReductionFirstChernClassTateTwist
import Definitions.hex_40.hex_a6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_ValuationChainProofs_RHofTrSurj
import Theorems.hex_7b.hex_28.Thm_CrystallineSemistableComparison_B_dd_red

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
set_option maxHeartbeats 1000000
open CategoryTheory AlgebraicGeometry Limits GlobalTheory.LogCris DividedPowers
namespace CrystallineSemistableComparison.Pb.Kap
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
def trMor (M : Model l K) (n : ℕ) :
    Mor (nlFun (B.DD false (PAlg.base l) (n + 1)) l M.X M.p (B.κb (okToOC l K) false (n + 1)))
      (nlFun (B.DD false (PAlg.base l) n) l M.X M.p (B.κb (okToOC l K) false n)) ((PAlg.base l).red n.le_succ) :=
  B.crMor (F := B.schFn M.p) (F' := B.schFn M.p) (b := B.bs l false (n + 1)) (b' := B.bs l false n) (ht := rfl) (ht' := rfl)
    ((PAlg.base l).red n.le_succ) rfl (B.dd_red false _ n.le_succ) (B.basePt _ _ (B.red_κb (okToOC l K) false n.le_succ))
    fun _ _ _ => rfl
end CrystallineSemistableComparison.Pb.Kap


