-- Prove2me | solution 1 for GlobalTheory.InertContent.logb_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:47:57.240184+00:00
-- url     : https://prove2.me/submissions/db22b1d3-c7db-435b-bce3-fd49facefb7f

import Mathlib
import Definitions.hex_36.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_Jets_DepthNumbersThresholdEq
import Definitions.hex_09.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_OddLevelBlockBoundAttainedStatement
import Definitions.hex_ba.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_LevelsUsedBalancedValueOrbitSumsStatement
import Definitions.hex_b4.hex_70.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FlowProgrammeBoundsAndLowLevelOptimumStatement
import Definitions.hex_43.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsGoodIntegerPlanLowLevelsBoundStatement
import Definitions.hex_e5.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_InertPrimeValueLePlanBlocksStatement
import Definitions.hex_a4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_InertPrimeDepthContentBoundProof
import Theorems.hex_24.hex_be.Thm_GlobalTheory_InertContent_one_le_log
import Theorems.hex_66.hex_bd.Thm_Formalism_LatticeIndexTer_one_le_log
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.UnitaryBoundIntegral Formalism.L2.DIV Formalism.L2.Pj Formalism.BasicNotions GlobalTheory.GoodDepth NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped BigOperators
open GlobalTheory GlobalTheory.InertContent
namespace GlobalTheory.InertContent
theorem _root_.solution {l : ℕ} (hl : 5 ≤ l) {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) : Real.logb l x ≤ Real.log y := by
  have h5 : (5 : ℝ) ≤ l := by exact_mod_cast hl
  have h1 : 1 ≤ Real.log l := one_le_log (by linarith)
  have h2 : 0 ≤ Real.log x := Real.log_nonneg hx
  have h3 : Real.log x ≤ Real.log y := Real.log_le_log (by linarith) hxy
  unfold Real.logb
  exact (div_le_self h2 h1).trans h3
end GlobalTheory.InertContent
