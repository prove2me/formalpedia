-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.Ne_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:41:24.246313+00:00
-- url     : https://prove2.me/submissions/71bbb3a2-f086-429b-ac43-8e5ba3a25dc5

import Definitions.hex_5a.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FamilyFourthBound
import Definitions.hex_8f.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdLowerBounds
import Definitions.hex_31.hex_02.Def_Formalism_PolynomialDimension_MultinomialKLog
import Definitions.hex_8e.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ExtendedStatementOfParts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {p n' k : ℕ} (hp : 2 ≤ p) (hn : 1 ≤ n') (hk : 1 ≤ k) : 0 < gaussianNumber (p ^ n') k := by
  have h1 : (1 : ℝ) < ((p ^ n' : ℕ) : ℝ) := by
    have : 1 < p ^ n' := Nat.one_lt_pow (by omega) (by omega)
    exact_mod_cast this
  unfold gaussianNumber
  apply div_pos
  · have := one_lt_pow₀ h1 (n := k) (by omega)
    linarith
  · linarith
end Formalism.MainNotions.ColumnSystems.Pf
