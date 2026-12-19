-- Prove2me | Definitions.hex_60.hex_69.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_CrisSurj
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_CrisSurj
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-19T01:35:20.074725+00:00
-- url     : https://prove2.me/theorems/606936f3-fc15-5383-b418-f18ae9f3b887
-- title:
--   Cris Surj
-- statement:
--   Definitions and structural lemmas for Cris Surj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/CrisSurj.lean

import Mathlib
import Definitions.hex_71.hex_f5.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_ToYIsFirstChernIff
import Definitions.hex_2f.hex_30.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_GaloisTTransform
import Definitions.hex_a4.hex_77.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_SmoothQ
import Definitions.hex_c7.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_DividedPowerReduction_RedInEx
import Definitions.hex_58.hex_48.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_ChainOf
import Theorems.hex_c8.hex_61.Thm_CrystallineSemistableComparison_HT_th_alg
import Theorems.hex_69.hex_1f.Thm_period_ring_base_BaseB_th_alg
import Theorems.hex_97.hex_30.Thm_period_ring_base_base

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris DividedPowers GroundTheory.PAdicHodge Formalism.Per6 DeRhamPotentiallySemistable.DRPst
namespace CrystallineSemistableComparison.HT
open Pb Pb.Kap PAlg
variable (l : ℕ) [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l))
def thP : period_ring_base.Plus l →+* ℂ_[l] where
  toFun x := period_ring_base.th l x.1
  map_one' := by
    have h := th_alg (l := l) 1
    rw [map_one, map_one] at h
    exact h
  map_mul' x y := (period_ring_base.base l).th_mul _ x.2 _ y.2
  map_zero' := by
    have h := th_alg (l := l) 0
    rw [map_zero, map_zero] at h
    exact h
  map_add' x y := (period_ring_base.base l).th_add _ x.2 _ y.2
end CrystallineSemistableComparison.HT


