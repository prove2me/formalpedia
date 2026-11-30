-- Prove2me | solution 1 for GlobalTheory.GoodDepth.thl_nonneg_leaf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:25:41.328325+00:00
-- url     : https://prove2.me/submissions/80e8e9ad-e6a2-48eb-afed-a21ad4b62b6c

import Mathlib
import Definitions.hex_36.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_Jets_DepthNumbersThresholdEq
import Definitions.hex_7e.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormalizedLatticeExponentEqRoundedDepthGoodPlaceStatement
import Definitions.hex_de.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ForcedContentBoundsProgrammeValueGoodPrimeStatement
import Definitions.hex_cf.hex_52.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_GoodPlaceDepthBoundProofStatement
import Definitions.hex_2a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SumLevelTailMulLogPrimesLeStatement
import Definitions.hex_9f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DepthTableGoodPrimeLeaf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.GoodDepth
open Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.UnitaryBoundIntegral Formalism.L2.DIV Formalism.L2.Pj Formalism.BasicNotions NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.L2.Indef.Tree.DepthCond
namespace GlobalTheory.GoodDepth
theorem _root_.solution (k l : ℕ) : 0 ≤ thl k l := by
  unfold thl
  apply Real.sSup_nonneg
  rintro t ⟨i, -, -, -, rfl⟩
  positivity
end GlobalTheory.GoodDepth
