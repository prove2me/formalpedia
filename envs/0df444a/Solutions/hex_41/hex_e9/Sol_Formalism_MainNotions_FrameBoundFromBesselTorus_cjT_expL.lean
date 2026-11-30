-- Prove2me | solution 1 for Formalism.MainNotions.FrameBoundFromBesselTorus.cjT_expL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:09:13.950695+00:00
-- url     : https://prove2.me/submissions/9ef21e6a-b3b7-421f-ab6f-f3154e4f8231

import Definitions.hex_62.hex_12.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StarVecMulDM
import Definitions.hex_ee.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SpanMemOfImage
import Theorems.hex_7c.hex_4a.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_unrealify_scE
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
noncomputable section
set_option linter.unusedVariables false
open Formalism Formalism.MainNotions Formalism.MainNotions.FrameBoundFromBesselTorus
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates
variable {k r : ℕ} {κ τ : ℝ}
namespace Formalism.MainNotions.FrameBoundFromBesselTorus
theorem _root_.solution (hκ : 0 < κ) (hτ : 0 < τ) (x : lieE (Nset k r)) :
    cjT k r κ τ (expL (Nset k r) x) = expL (Nset k r) ((scE k r κ τ).restrict (scE_mem hκ hτ) x) := by
  funext i j
  show cj k r κ τ (NormedSpace.exp (unrealify (x : EuclideanSpace ℝ (IxE k r)))) i j =
    NormedSpace.exp (unrealify (((scE k r κ τ).restrict (scE_mem hκ hτ) x : lieE (Nset k r)) :
      EuclideanSpace ℝ (IxE k r))) i j
  rw [LinearMap.coe_restrict_apply, unrealify_scE, exp_cj hκ hτ]
end Formalism.MainNotions.FrameBoundFromBesselTorus
