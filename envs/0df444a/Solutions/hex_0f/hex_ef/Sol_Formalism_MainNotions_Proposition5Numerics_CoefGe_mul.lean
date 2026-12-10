-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.CoefGe.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T04:46:21.238007+00:00
-- url     : https://prove2.me/submissions/4f75b99c-7852-46d8-ac80-07983546c20c

import Definitions.hex_ab.hex_4a.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_TwiceValuationFactorialProduct
import Definitions.hex_10.hex_7a.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_ValLeOfVK
import Definitions.hex_e0.hex_d3.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_FockRLinDual
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_bc.hex_66.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_DecompositionOfThreeParts
import Theorems.hex_4a.hex_bf.Thm_Formalism_MainNotions_Proposition5Numerics_geQ_mul
import Theorems.hex_38.hex_5e.Thm_Formalism_MainNotions_Proposition5Numerics_geQ_sum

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
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {σ τ : Type}
namespace Formalism.MainNotions.Proposition5Numerics
namespace CoefGe
theorem _root_.solution {F G : MvPolynomial σ (KK O)} {s t : ℝ} (hF : CoefGe p F s) (hG : CoefGe p G t) :
    CoefGe p (F * G) (s + t) := by
  intro mo
  rw [coeff_mul]
  exact geQ_sum _ _ fun x _ => geQ_mul _ _ (hF x.1) (hG x.2)
end CoefGe
end Formalism.MainNotions.Proposition5Numerics
