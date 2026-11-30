-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel.norm_Wfrac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:05:49.666556+00:00
-- url     : https://prove2.me/submissions/f9fef561-6476-428f-afe6-f2ba82977552

import Definitions.hex_30.hex_52.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_DworkPowerSeriesWeights
import Definitions.hex_78.hex_6d.Def_Formalism_GaussJetBounds_GaussJetProofs_LogarithmWeightComparison
import Definitions.hex_86.hex_84.Def_Formalism_GaussJetBounds_GaussJetProofs_OrbMul
import Definitions.hex_50.hex_5e.Def_Formalism_GaussJetBounds_GaussJetProofs_OneGauss
import Definitions.hex_96.hex_ea.Def_Formalism_GaussJetBounds_GaussJetProofs_ConstantCoeffAevalLinP
import Definitions.hex_47.hex_d4.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_OneLetterJetKernel
import Theorems.hex_58.hex_42.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_norm_adjoin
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
set_option linter.unusedVariables false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Bridge Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel
open Formalism.MainNotions Formalism.DworkPowerSeriesWeights Formalism.IncomingBounds Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights
variable (l : ℕ) [Fact l.Prime]
namespace Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel
theorem _root_.solution (hl2 : l ≠ 2) {x : ℂ_[l]} (hx : x ∈ product_zeroth_first_parts.Wfrac l) (hx0 : x ≠ 0) :
    ∃ k : ℤ, ‖x‖ = ‖(l : ℂ_[l])‖ ^ k := by
  have hx' : x ∈ closure (Algebra.adjoin ℚ_[l] (product_zeroth_first_parts.rootsPrimeTo l) : Set ℂ_[l]) := by
    rw [← Subalgebra.topologicalClosure_coe]; exact hx
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hx' ‖x‖ hpos
  rw [dist_eq_norm] at hxy
  have h1 : ‖y‖ ≤ ‖x‖ := by
    have := IsUltrametricDist.norm_add_le_max x (y - x)
    rw [add_sub_cancel, norm_sub_rev] at this
    exact this.trans (max_le le_rfl hxy.le)
  have h2 : ‖x‖ ≤ ‖y‖ := by
    have := IsUltrametricDist.norm_add_le_max y (x - y)
    rw [add_sub_cancel] at this
    rcases le_max_iff.mp this with h | h
    · exact h
    · exact absurd h (not_le.mpr hxy)
  have hyx : ‖y‖ = ‖x‖ := le_antisymm h1 h2
  have hy0 : y ≠ 0 := by
    intro h; rw [h, norm_zero] at hyx; exact hpos.ne hyx
  obtain ⟨k, hk⟩ := norm_adjoin l hl2 hy hy0
  exact ⟨k, by rw [← hyx, hk]⟩
end Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel
