-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.Vand_lam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:51:33.264414+00:00
-- url     : https://prove2.me/submissions/2a9b6c3b-0fa7-4d8f-8542-0dcbd481b1ad

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_1c.hex_96.Def_Formalism_HermitianCurvature_StatementSz
import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Theorems.hex_dc.hex_31.Thm_Formalism_MainNotions_BridgeLemma_m_eq
import Theorems.hex_bd.hex_f3.Thm_Formalism_MainNotions_BridgeLemma_cfg_lamH
import Theorems.hex_6c.hex_15.Thm_Formalism_MainNotions_BridgeLemma_Vand_eq_vand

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
theorem _root_.solution (D : D7) (τ : D.what₂.Tau) :
    Sz.Vand ((cfgOf D τ).k + (cfgOf D τ).m - 1) (cfgOf D τ).lam = vand (lamSH D.R (D.hc τ)) := by
  have hp : (cfgOf D τ).k + (cfgOf D τ).m - 1 = 2 * D.R.rS + D.R.k + 1 := by
    show D.R.k + D.R.m - 1 = 2 * D.R.rS + D.R.k + 1
    have := m_eq D
    omega
  rw [hp]
  apply Vand_eq_vand
  intro a
  exact cfg_lamH D τ a
end Formalism.MainNotions.BridgeLemma
