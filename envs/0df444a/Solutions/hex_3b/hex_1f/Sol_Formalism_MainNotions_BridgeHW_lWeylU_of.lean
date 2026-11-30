-- Prove2me | solution 1 for Formalism.MainNotions.BridgeHW.lWeylU_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:56:13.638041+00:00
-- url     : https://prove2.me/submissions/9e4f53eb-02d0-4964-a512-688297628225

import Definitions.hex_c0.hex_e3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiscreteSeriesWeylDimension
import Definitions.hex_64.hex_2f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeHW
import Theorems.hex_83.hex_b0.Thm_Formalism_MainNotions_BridgeHW_highest_weight_exists_bis
import Theorems.hex_7f.hex_1c.Thm_Formalism_MainNotions_DiscreteSeriesWeylDimension_lWeylU_of_open
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeHW
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
variable {eps : ℝ} (Fm : FamP eps)
variable [Fact Formalism.MainNotions.DiscreteSeriesWeylDimension.HighestWeightExists]
namespace Formalism.MainNotions.BridgeHW
theorem _root_.solution (weylLawBound : LocalBesselAndTopKernel.FirstSizeStatement) : ∀ Cg cb Cu cT CT C0, VanishingOnXAndXPlus.FamilyWeylDimensionVandermondeQuotient Fm Cg cb Cu cT CT C0 :=
  DiscreteSeriesWeylDimension.lWeylU_of_open Fm weylLawBound highest_weight_exists_bis
end Formalism.MainNotions.BridgeHW
