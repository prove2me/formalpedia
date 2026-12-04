-- Prove2me | solution 1 for CompanionTheory.D.gk.HC.mem_UJC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:06:18.156922+00:00
-- url     : https://prove2.me/submissions/ded4895f-a12a-4f78-8846-bf7d2a50d130

import Definitions.hex_4b.hex_ce.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_Clause1
import Definitions.hex_8c.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentCorrectionU1_DjCurveA
import Definitions.hex_77.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExpFromBlocks
import Definitions.hex_1e.hex_7a.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_PCDesc
import Theorems.hex_5c.hex_4f.Thm_CompanionTheory_D_gk_HC_rx_mulC
import Theorems.hex_7d.hex_ed.Thm_CompanionTheory_D_gk_HC_rx_ctC
import Theorems.hex_2c.hex_24.Thm_CompanionTheory_D_gk_HC_rx_JC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.HC
open Formalism.BasicNotions.TH (GrpData URep GKMod)
variable {p q : ℕ} (T : GrpData p q)
namespace CompanionTheory.D.gk.HC
theorem _root_.solution (x : T.G) : rx (covC T x) ∈ Formalism.MainNotions.S.UJset (epq p q) := by
  have h : (covC T x)ᴴ * Formalism.UG.Jpq p q * covC T x = Formalism.UG.Jpq p q := T.cov_mem x
  show (rx (covC T x))ᴴ * Formalism.REAL.Jm (epq p q) * rx (covC T x) = Formalism.REAL.Jm (epq p q)
  rw [← rx_JC, ← rx_ctC, ← rx_mulC, ← rx_mulC, h]
end CompanionTheory.D.gk.HC
