-- Prove2me | solution 1 for GlobalTheory.Core.RkOverModel.lower_end
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:08:32.623175+00:00
-- url     : https://prove2.me/submissions/f675617d-9a3b-45d3-9920-c1716e738650

import Mathlib
import Definitions.hex_4c.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealisedChainTorusEq
import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RankConditionRankOneIffEqZero
import Definitions.hex_32.hex_eb.Def_Formalism_SharpRestriction_FamCore
import Definitions.hex_1b.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership
import Definitions.hex_e7.hex_7d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowGat
import Definitions.hex_8d.hex_af.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowW
import Definitions.hex_bc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyRecordOfLocStage
import Definitions.hex_17.hex_62.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HypOver
import Theorems.hex_48.hex_ce.Thm_GlobalTheory_Core_RkOverModel_log_T_le
import Theorems.hex_c1.hex_23.Thm_GlobalTheory_Core_RkOverModel_ev_lt
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.RkOverModel
open Formalism.BasicNotions GlobalTheory.Core.Rk GlobalTheory.Core.Rk.FamInh
namespace GlobalTheory.Core.RkOverModel
theorem _root_.solution (p : LvP) (q : ℝ → LvP) (hq : ∀ x, Real.exp x < (q x).T) {ε : ℝ} (hε : ε < 1 / 52) :
    ¬ (famQ q).RKWeakOver (cls p 0 1) ε := by
  rintro ⟨CT, h⟩
  obtain ⟨x₀, h⟩ := h.exists
  obtain ⟨x₁, hx₁⟩ := ev_lt 1 (1 + Real.log p.T) (by linarith : 13 * ε < 1)
  obtain ⟨i, u, D', u', ⟨t, rfl⟩, -, ⟨h3, -⟩, -⟩ := h (max x₀ x₁) (le_max_left _ _) ⟨(0 : Formalism.BasicNotions.Examples₂.R0.A)⟩
  have h1 := hx₁ _ (le_max_right x₀ x₁)
  have h4 := log_T_le ((famQ q).D (max x₀ x₁) i) u
  have h5 := hq (max x₀ x₁)
  have h6 : max x₀ x₁ < Real.log ((q (max x₀ x₁)).T : ℝ) := (Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos _) h5)).2 h5
  have h7 : Real.log ((q (max x₀ x₁)).T : ℝ) ≤ Real.log (((famQ q).D (max x₀ x₁) i).mem u).A.Xu + 1 := h4
  have h8 : Real.log (((famQ q).D (max x₀ x₁) i).mem u).A.Xu - (max x₀ x₁) ^ (13 * ε) ≤ Real.log (p.T : ℝ) := h3
  linarith
end GlobalTheory.Core.RkOverModel
