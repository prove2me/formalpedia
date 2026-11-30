-- Prove2me | solution 1 for Formalism.MainNotions.product_zeroth_first_parts.kvalGe_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:15:11.768142+00:00
-- url     : https://prove2.me/submissions/824a3b9d-565b-494d-b4b6-e251d841d899

import Definitions.hex_ac.hex_e7.Def_Formalism_SharpRestriction_Divisibility_ProductZerothFirstParts
import Definitions.hex_4c.hex_91.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_LogbAddOneNonneg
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
open Formalism Formalism.MainNotions Formalism.MainNotions.product_zeroth_first_parts
namespace Formalism.MainNotions.product_zeroth_first_parts
theorem _root_.solution {Lt : Type} [Fintype Lt] [DecidableEq Lt] (N0 N1 l : ℕ) [Fact l.Prime] (nu : Lt → YoungDiagram)
    (Th : MvPowerSeries (Lt × Fin N0 × Fin N1) ℂ_[l]) {B B' : ℝ} (hB : B' ≤ B) (h : KvalGe N0 N1 l nu Th B) :
    KvalGe N0 N1 l nu Th B' := by
  intro I m
  have hl : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
  exact (h I m).trans (Real.rpow_le_rpow_of_exponent_le hl (neg_le_neg hB))
end Formalism.MainNotions.product_zeroth_first_parts
