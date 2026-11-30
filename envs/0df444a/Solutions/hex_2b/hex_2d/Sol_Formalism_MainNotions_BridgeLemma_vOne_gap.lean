-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.vOne_gap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:41:22.325205+00:00
-- url     : https://prove2.me/submissions/b168fb9a-0e74-40ab-ad1f-8af791ee749f

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_1c.hex_96.Def_Formalism_HermitianCurvature_StatementSz
import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Theorems.hex_79.hex_30.Thm_Formalism_MainNotions_BridgeLemma_vOne_succ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.FourierDecayAlt Finset
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (D : D7) (τ : D.what₂.Tau) (j : ℕ) (h : j + 1 < D.R.k - 1) :
    vOne D τ (j + 1) = vOne D τ (j + 2) + 4 * (D.s.Del : ℝ) := by
  have hj : j < D.R.k - 1 := by omega
  rw [vOne_succ D τ j hj, show j + 2 = j + 1 + 1 from rfl, vOne_succ D τ (j + 1) h]
  have g := D.s.cloud_gap D.u₀ τ j h
  rw [D.hcW_base] at g
  have g2 : (((D.hc τ).v ⟨j, hj⟩ : ℚ) : ℝ) - (((D.hc τ).v ⟨j + 1, h⟩ : ℚ) : ℝ) = 4 * (D.s.Del : ℝ) := by
    exact_mod_cast g
  linarith
end Formalism.MainNotions.BridgeLemma
