-- Prove2me | solution 1 for Formalism.MainNotions.Lnk.winO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:24:37.793211+00:00
-- url     : https://prove2.me/submissions/ba24e372-4c1c-40a7-ba62-81ea97d60f5f

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_7d.hex_4e.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_JointDModelAppliesUnitLattice
import Definitions.hex_e4.hex_41.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SubThreeMulLogTwoLe
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Theorems.hex_47.hex_59.Thm_Formalism_MainNotions_Lnk_sc_pos
import Theorems.hex_ca.hex_cd.Thm_P2M_Formalism_MainNotions_Lnk_rpow_mono__bf202abde2c4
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
theorem _root_.solution (L : SizeData₂ D) (t : D.host.TT) : |(L.aT t : ℝ) / L.sc.b - L.sc.x| ≤ 1 := by
  obtain ⟨hx, hb, ha, -, -⟩ := sc_pos L.sc
  have h := L.aT_win t
  have hab : L.sc.a / L.sc.b = L.sc.x := by unfold Scale.a; field_simp
  have hk : (1 : ℝ) ≤ D.R.k := by
    have : 1 ≤ D.R.k := by have := D.R.m_add_three_le_k; omega
    exact_mod_cast this
  have hxA : L.sc.x ≤ L.sc.x ^ (Scale.A / 2) := by
    have := rpow_mono' L.sc (a := 1) (b := Scale.A / 2) (by unfold Scale.A; norm_num)
    rwa [Real.rpow_one] at this
  have hden : L.sc.x ≤ (D.R.k : ℝ) * L.sc.x ^ (Scale.A / 2) := by nlinarith
  have hdpos : 0 < (D.R.k : ℝ) * L.sc.x ^ (Scale.A / 2) := lt_of_lt_of_le hx hden
  have h1 : L.sc.x ≤ (L.aT t : ℝ) / L.sc.b := by
    rw [← hab]; exact div_le_div_of_nonneg_right h.1 hb.le
  have h2 : (L.aT t : ℝ) / L.sc.b ≤ L.sc.x + 1 := by
    have h3 : (L.aT t : ℝ) / L.sc.b ≤ (L.sc.a + L.sc.a / ((D.R.k : ℝ) * L.sc.x ^ (Scale.A / 2))) / L.sc.b :=
      div_le_div_of_nonneg_right h.2 hb.le
    have h4 : (L.sc.a + L.sc.a / ((D.R.k : ℝ) * L.sc.x ^ (Scale.A / 2))) / L.sc.b =
        L.sc.x + L.sc.x / ((D.R.k : ℝ) * L.sc.x ^ (Scale.A / 2)) := by
      rw [add_div, hab, div_div, mul_comm _ L.sc.b, ← div_div, hab]
    have h5 : L.sc.x / ((D.R.k : ℝ) * L.sc.x ^ (Scale.A / 2)) ≤ 1 := (div_le_one hdpos).2 hden
    linarith
  rw [abs_le]; constructor <;> linarith
end Formalism.MainNotions.Lnk
