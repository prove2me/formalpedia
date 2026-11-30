-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.quots_isGr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:44:30.273572+00:00
-- url     : https://prove2.me/submissions/0941eebc-c9b6-429f-ad9d-c22cc24e4f71

import Mathlib
import Definitions.hex_fb.hex_c6.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerAdditivityDegreeZero
import Definitions.hex_49.hex_ea.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleGr
import Definitions.hex_bd.hex_2d.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_UZGen
import Theorems.hex_61.hex_5d.Thm_Formalism_MainNotions_V_Pf_V2_Calc_ruleGr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.V Formalism.MainNotions.V.Pf Formalism.MainNotions.V.Pf.V2 Formalism.MainNotions.V.Pf.V2.Calc
open IsLocalRing Filter
namespace Formalism.MainNotions.V.Pf.V2.Calc
theorem _root_.solution {k : ℕ} (X : HidaSetting k) (ts : List (Deg k × X.R)) (F : X.Mod) (hv : Valid X.𝒜 ts)
    (hF : F.IsGr X.𝒜) : (F.quots ts).IsGr X.𝒜 := by
  induction ts generalizing F with
  | nil => exact hF
  | cons p ts ih =>
    obtain ⟨d, s⟩ := p
    exact ih (F.quot s) (fun p hp => hv p (List.mem_cons_of_mem _ hp))
      ((ruleGr k X F hF).2.2 d s (hv (d, s) List.mem_cons_self).2).1
end Formalism.MainNotions.V.Pf.V2.Calc
