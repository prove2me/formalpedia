-- Prove2me | solution 1 for Formalism.MainNotions.Lnk.winB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:17:34.836552+00:00
-- url     : https://prove2.me/submissions/ba86e089-f06f-48e1-8bf8-bfa450f8b3df

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_7d.hex_4e.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_JointDModelAppliesUnitLattice
import Definitions.hex_e4.hex_41.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SubThreeMulLogTwoLe
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Theorems.hex_ca.hex_cd.Thm_P2M_Formalism_MainNotions_Lnk_rpow_mono__bf202abde2c4
import Theorems.hex_9f.hex_b9.Thm_Formalism_MainNotions_Lnk_m_le
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.BasicNotions Formalism.D5 Formalism.FrobeniusOrbits Formalism.LFunctionChainParameters.LHost Formalism.RankGapBounds.WeightedMeanData
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.Lnk
theorem _root_.solution (sM : SizeM L) (sK : SizeK L) : L.sc.x * D.R.m ≤ D.R.k := by
  have hx : 0 < L.sc.x := lt_trans one_pos L.sc.one_lt_alt
  calc L.sc.x * D.R.m ≤ L.sc.x * L.sc.x ^ (szTh L + ((1 : ℝ) / 2 - L.sc.eps / 16)) :=
        mul_le_mul_of_nonneg_left (m_le sM) hx.le
    _ = L.sc.x ^ (1 + (szTh L + ((1 : ℝ) / 2 - L.sc.eps / 16))) := by
        rw [Real.rpow_add hx 1, Real.rpow_one]
    _ ≤ L.sc.x ^ (9 / 2 + 10 * L.sc.eps - szTh L) :=
        rpow_mono' _ (by unfold szTh; linarith [L.sc.eps_pos])
    _ ≤ D.R.k := sK.1
end Formalism.MainNotions.Lnk
