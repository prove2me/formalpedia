-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.kap_margin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:43:11.388106+00:00
-- url     : https://prove2.me/submissions/1160afa1-dfdc-40a0-ae32-334128b60156

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_a4.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_CovariantDegrees
import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_85.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSystems
import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_25.hex_d9.Def_Formalism_SharpRestriction_GrowthBounds_ConclusionA2
import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_b4.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_DefsInst
import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_3d.hex_41.Def_Formalism_LocalRingCardinality_ColumnWeightSpreadOffTop
import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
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
open Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
open Formalism.MainNotions.G MvPolynomial
open Formalism.MainNotions.G Formalism.BasicNotions
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution (Ck N k Q m0 mm N1 b' Y E0 a La Cs : ℝ) (hCk : 0 ≤ Ck) (hN : 0 ≤ N) (hk : 0 < k) (hQ : 0 < Q)
    (hb : 0 < b') (hY : 0 < Y) (hN1 : 1 ≤ N1) (hm0 : 0 ≤ m0) (hmm : mm ≤ b' / (k * Q * Y))
    (h0 : kappaMarginBound Ck N k Q m0 N1 b' Y E0 a La ≤ Cs * N * N1 / Y) :
    kappaMarginBound Ck N k Q mm N1 b' Y E0 a La ≤ (Cs + Ck) * N * N1 / Y := by
  unfold kappaMarginBound at *
  have hCN : 0 ≤ Ck * N := mul_nonneg hCk hN
  have h1 : k * Q * mm / b' ≤ 1 / Y := by
    rw [div_le_div_iff₀ hb hY]
    have := (le_div_iff₀ (by positivity)).mp hmm
    nlinarith
  have h2 : k * Q * (mm + N1 * k) / b' ≤ k * Q * (m0 + N1 * k) / b' + 1 / Y := by
    have e1 : k * Q * (mm + N1 * k) / b' = k * Q * mm / b' + k * Q * (N1 * k) / b' := by ring
    have e2 : k * Q * (m0 + N1 * k) / b' = k * Q * m0 / b' + k * Q * (N1 * k) / b' := by ring
    have : 0 ≤ k * Q * m0 / b' := by positivity
    linarith
  have key : Ck * N * (Real.exp (-La / 8) + k * Q * (mm + N1 * k) / b' + 1 / Y + k * E0 / a) ≤
      Ck * N * (Real.exp (-La / 8) + k * Q * (m0 + N1 * k) / b' + 1 / Y + k * E0 / a) + Ck * N / Y := by
    have := mul_le_mul_of_nonneg_left h2 hCN
    calc _ = Ck * N * (Real.exp (-La / 8) + 1 / Y + k * E0 / a) + Ck * N * (k * Q * (mm + N1 * k) / b') := by
          ring
      _ ≤ Ck * N * (Real.exp (-La / 8) + 1 / Y + k * E0 / a) +
            Ck * N * (k * Q * (m0 + N1 * k) / b' + 1 / Y) := by linarith
      _ = _ := by ring
  have h3 : Ck * N / Y ≤ Ck * N * N1 / Y :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_right hCN hN1) hY.le
  calc _ ≤ _ := key
    _ ≤ Cs * N * N1 / Y + Ck * N * N1 / Y := add_le_add h0 h3
    _ = (Cs + Ck) * N * N1 / Y := by ring
end Formalism.MainNotions.G.Joints
