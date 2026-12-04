-- Prove2me | solution 1 for Formalism.L2.SG.IntegralApproximation.aPD_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:31:42.686149+00:00
-- url     : https://prove2.me/submissions/40f07387-4b84-412b-b869-bcdf12b52943

import Mathlib
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_e6.hex_85.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IntegralApproximation
import Theorems.hex_a8.hex_be.Thm_Formalism_L2_SG_IntegralApproximation_prod_bounds
import Theorems.hex_e6.hex_cc.Thm_Formalism_L2_SG_IntegralApproximation_etaP_pm
import Theorems.hex_9e.hex_08.Thm_Formalism_L2_SG_IntegralApproximation_absNorm_two_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.IntegralApproximation
open Formalism.L2.SG.DataInst Formalism.MainNotions.S.LocalSplitGroups
namespace Formalism.L2.SG.IntegralApproximation
theorem _root_.solution {D : Formalism.BasicNotions.D7} (p : PlF D) (T : ℕ) (hk : 1 ≤ D.R.k) :
    Real.exp (-(4 * ((Ideal.absNorm p.asIdeal : ℕ) : ℝ)⁻¹ ^ D.R.k)) ≤ aPD p T ∧
      aPD p T ≤ Real.exp (4 * ((Ideal.absNorm p.asIdeal : ℕ) : ℝ)⁻¹ ^ D.R.k) := by
  unfold aPD
  apply prod_bounds _ (absNorm_two_le p) _ (etaP_pm p) _ _ _ hk
  split_ifs <;> omega
end Formalism.L2.SG.IntegralApproximation
