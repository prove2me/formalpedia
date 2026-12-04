-- Prove2me | solution 2 for GlobalTheory.T.divPowerEnvelope_mem_ainfAdjoinBeta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T08:00:56.981649+00:00
-- url     : https://prove2.me/submissions/459ed094-c6d9-4c9d-b2b2-dddcf710c135

import Mathlib
import Definitions.hex_36.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DivPowerEnvelopeMemAinfAdjoinBeta
import Mathlib
import Definitions.hex_88.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LMulBeta
import Definitions.hex_12.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DivPowerEnvelopeMemAinfAdjoinBetaStatement
import Theorems.hex_46.hex_51.Thm_GlobalTheory_Pst_StLat_acris0_le_sa


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial GlobalTheory.Pst GlobalTheory.MemLoc GlobalTheory.Pst.StLat GlobalTheory.Pst.NoLog
open scoped Formalism.Per
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (ϖ : Per.Fl l), ϖ.untilt = ((l : ℕ) : Per.OC l) →
  ∀ a : Per.Acris0 l, (a : Per.AinfP l) ∈ Sa ϖ := by
  first | exact @GlobalTheory.Pst.StLat.acris0_le_sa | exact GlobalTheory.Pst.StLat.acris0_le_sa | (intros; apply GlobalTheory.Pst.StLat.acris0_le_sa <;> assumption)
end _root_.GlobalTheory.T
