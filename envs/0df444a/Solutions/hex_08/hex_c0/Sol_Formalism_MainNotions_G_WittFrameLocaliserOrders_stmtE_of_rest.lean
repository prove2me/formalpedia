-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.stmtE_of_rest
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:11:23.359627+00:00
-- url     : https://prove2.me/submissions/67ac1ec5-30c9-42a3-9c05-6a8598a46b9f

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_a9.hex_d4.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_stmt_of_rest

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution (D : Formalism.BasicNotions.D7)
    (hS : ∃ CLa' CD Csz : ℝ, 0 < CLa' ∧ 0 < CD ∧ 0 < Csz ∧ SymbolRealisabilityRemaining D CLa' CD Csz) : ClosedFormOfAdmitted D := by
  intro CLa Ck Crk Cdeg hA
  obtain ⟨CLa', CD, Csz, h1, h2, h3, hS'⟩ := hS
  exact ⟨CLa', CD, Csz, h1, h2, h3, stmt_of_rest D CLa Ck Crk Cdeg CLa' CD Csz hS' hA⟩
end Formalism.MainNotions.G.WittFrameLocaliserOrders
