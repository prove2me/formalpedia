-- Prove2me | solution 1 for Formalism.MainNotions.S.data6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:47:02.221231+00:00
-- url     : https://prove2.me/submissions/443046c9-1b09-4a71-bbf1-504e85d19c0b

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
import Theorems.hex_82.hex_14.Thm_Formalism_MainNotions_S_bOne_succ
import Theorems.hex_63.hex_34.Thm_Formalism_MainNotions_S_uOne_last
import Theorems.hex_64.hex_73.Thm_Formalism_MainNotions_five_le_k
import Theorems.hex_fe.hex_15.Thm_P2M_Formalism_BasicNotions_ParameterChoice__bT_ge_half_91011bc64bf4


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
theorem _root_.solution (τ : D.what₂.Tau) (ht : IsTop D τ) :
    3 ≤ bOne D τ 1 - bTop D τ ∧ bOne D τ 1 / 2 ≤ bTop D τ := by
  obtain ⟨t, ht⟩ := ht
  have hm := D.R.two_le_m
  have hk5 := five_le_k (D := D)
  have e1 : bOne D τ 1 = (((D.hc τ).b ⟨0, by omega⟩ : ℚ) : ℝ) := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, bOne_succ τ 0 (by omega)]
  have e2 : bTop D τ = (L.bT t : ℝ) + ((D.R.k : ℝ) - 1) / 2 := by
    unfold bTop
    rw [uOne_last D.u₀ τ, (L.top_u τ t k_pos ht).2]; ring
  have h1 := L.top_b τ t (by omega) ht
  have h2 := P.bT_ge_half τ t (by omega) ht
  rw [e1, e2]
  constructor <;> linarith
end Formalism.MainNotions.S
