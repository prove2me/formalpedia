-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_polyDiff_tanLinPoly_48d3c8eed1d2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T03:59:18.265204+00:00
-- url     : https://prove2.me/submissions/15cf7505-db88-4e98-89e3-3ebe23933705

import Mathlib
import Definitions.hex_a6.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsPolyLocalGenerators
import Definitions.hex_c9.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PPolyLocalGeneratorsDiff
import Theorems.hex_05.hex_68.Thm_P2M_GroundTheory_Heights__Heights_polyDiff_apply_f452501de9f2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial Module
noncomputable section
variable {n : ℕ}
namespace GroundTheory.Heights₂.Heights
theorem _root_.solution (p w : Fin n → ℂ) : polyDiff p (tanLinPoly p w) = w := by
  classical
  ext i
  simp [polyDiff_apply, tanLinPoly, Pi.single_apply]
end GroundTheory.Heights₂.Heights
