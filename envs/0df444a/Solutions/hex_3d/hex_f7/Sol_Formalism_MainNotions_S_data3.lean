-- Prove2me | solution 1 for Formalism.MainNotions.S.data3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:21:17.801974+00:00
-- url     : https://prove2.me/submissions/8d27cf9b-bdea-43b2-b930-b622173bede8

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_0d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeSCSCl
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_16.hex_cc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AdmissibleBoundsFromSource
import Definitions.hex_c2.hex_5d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusProjectedBounds
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_c8.hex_aa.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ResidualIrreducibilityFormsEquivalent
import Definitions.hex_d6.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JointEvBounds
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Theorems.hex_e7.hex_c2.Thm_Formalism_MainNotions_S_five_le_k
import Theorems.hex_d4.hex_81.Thm_Formalism_MainNotions_S_vOne_succ
import Theorems.hex_04.hex_dc.Thm_Formalism_MainNotions_S_uOne_succ
import Theorems.hex_fc.hex_4a.Thm_Formalism_MainNotions_S_isTop_iff
import Theorems.hex_97.hex_55.Thm_P2M_Formalism_MainNotions_S_Sc_eq__8a72022c0bed
import Theorems.hex_f8.hex_dd.Thm_P2M_Formalism_MainNotions_S_w___le_a_6a2d7fabe92e
import Theorems.hex_64.hex_73.Thm_Formalism_MainNotions_five_le_k


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S
open Formalism.BasicNotions Formalism.MainNotions
variable {D : D7}
variable (L : SizeData₂ D)
variable (P : ParameterChoice' D L)
include P
namespace Formalism.MainNotions.S
theorem _root_.solution (u : D.what₂.Word) (τ : D.what₂.Tau) :
    4 * (D.R.k : ℝ) * (D.s.Del : ℝ) ≤ uOne D u τ 1 - vOne D τ 1 := by
  have hk := D.R.m_add_three_le_k
  have hm := D.R.two_le_m
  have e1 : uOne D u τ 1 = (((D.hc τ).u ⟨0, k_pos⟩ : ℚ) : ℝ) := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, uOne_succ u τ 0 k_pos, D.hcW_first u τ k_pos]
  have e2 : vOne D τ 1 = (((D.hc τ).v ⟨0, by omega⟩ : ℚ) : ℝ) := vOne_succ τ 0 (by omega)
  rw [e1, e2, ← Sc_eq' L]
  by_cases ht : IsTop D τ
  · obtain ⟨t, ht⟩ := ht
    have h1 := (L.top_u τ t k_pos ht).1
    have h2 := (L.cloud_v τ ⟨0, by omega⟩).2
    have h3 := (L.aT_win t).1
    have h4 := P.kS_le
    have h5 := w''_le_a L
    have hk5 := five_le_k (D := D)
    have hS := L.Sc_pos
    rw [h1]
    nlinarith
  · have := (L.cloud_gap τ (by omega) (fun h => ht ((isTop_iff τ).2 h))).1
    push_cast at this
    exact this
end Formalism.MainNotions.S
