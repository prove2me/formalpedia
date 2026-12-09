-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.exists_alg_of_geQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T18:40:38.266498+00:00
-- url     : https://prove2.me/submissions/0166d95a-8fa5-4341-b1fa-d7a0e350a93a

import Definitions.hex_ab.hex_4a.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_TwiceValuationFactorialProduct
import Definitions.hex_10.hex_7a.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_ValLeOfVK
import Definitions.hex_e0.hex_d3.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_FockRLinDual
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_bc.hex_66.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_DecompositionOfThreeParts
import Theorems.hex_80.hex_e1.Thm_Formalism_G0_WalkSharpP_le_top
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_74.hex_44.Thm_Formalism_MainNotions_G_GLWeightTheory_valuation_nonneg_iff_integral


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.G.GLWeightTheory
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.MainNotions.Proposition5Numerics
theorem _root_.solution (S : UniformizedDVR p O) (x : KK O) (h : geQ (vK p x) 0) :
    ∃ o : O, x = algebraMap O (KK O) o := by
  apply (valuation_nonneg_iff_integral S x).1
  induction hx : vK p x using WithTop.recTopCoe with
  | top => exact le_top
  | coe q =>
    have := h q hx
    have h2 : (0 : ℚ) ≤ q := by exact_mod_cast this
    exact_mod_cast h2
end Formalism.MainNotions.Proposition5Numerics
