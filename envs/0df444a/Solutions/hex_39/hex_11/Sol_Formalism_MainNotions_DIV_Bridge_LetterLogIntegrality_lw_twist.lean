-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Bridge.LetterLogIntegrality.lw_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T08:38:14.578385+00:00
-- url     : https://prove2.me/submissions/087c6786-1063-4608-8b22-021b54de53b4

import Definitions.hex_30.hex_52.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_DworkPowerSeriesWeights
import Definitions.hex_44.hex_64.Def_Formalism_GaussJetBounds_GaussJetProofs_ConstantCoeffEvenDerivativeEqZero
import Definitions.hex_b4.hex_d1.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_LetterLogIntegrality

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Bridge Formalism.MainNotions.DIV.Bridge.LetterLogIntegrality
open Formalism.MainNotions Formalism.DworkPowerSeriesWeights Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights
namespace Formalism.MainNotions.DIV.Bridge.LetterLogIntegrality
theorem _root_.solution (l d : ℕ) [Fact l.Prime] [NeZero d] (ζ : ℂ_[l]) (s : ZMod d) : ζ ^ lw l s = product_zeroth_first_parts.twist l d ζ s := by
  unfold lw product_zeroth_first_parts.twist
  by_cases h : Even s.val
  · have h' : s.val % 2 = 0 := Nat.even_iff.mp h
    rw [if_pos h', if_pos h, one_mul]
    exact_mod_cast zpow_natCast ζ (l ^ s.val)
  · have h' : ¬ s.val % 2 = 0 := fun e => h (Nat.even_iff.mpr e)
    rw [if_neg h', if_neg h, neg_one_mul, zpow_neg]
    congr 1
end Formalism.MainNotions.DIV.Bridge.LetterLogIntegrality
