-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.volRatioTrue_of_named
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:44:20.28507+00:00
-- url     : https://prove2.me/submissions/8654cf7a-1ffc-43c2-b21c-913d751deb0f

import Definitions.hex_be.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_DiscreteSeriesOfFormalDegree
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_1a.hex_41.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CardinalityOfBand
import Definitions.hex_03.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PNamed
import Theorems.hex_62.hex_b1.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_volRatioTrue_of_indep
import Theorems.hex_d5.hex_6c.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_unitSplit_of_landherr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable [Fact Formalism.HermitianLattices.Ext.L3.HermRepUnram]
namespace Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
theorem _root_.solution (D : D7) (hT : VolTie D) (hI : VolSigIndep D) (hL : LandherrSig D)
    (hC : ∀ n, 2 ≤ n → ClassItemsAt D n) : VolRatioTrue D :=
  volRatioTrue_of_indep D hT hI hC (unitSplit_of_landherr D hL)
end Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
