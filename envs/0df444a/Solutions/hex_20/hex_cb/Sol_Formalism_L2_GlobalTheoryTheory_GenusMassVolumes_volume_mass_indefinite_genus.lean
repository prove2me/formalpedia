-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.volume_mass_indefinite_genus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:36:58.444052+00:00
-- url     : https://prove2.me/submissions/b6b5b941-8a38-414d-8c61-40326c7eea13

import Definitions.hex_e5.hex_ac.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UJClassFin
import Definitions.hex_f4.hex_01.Def_Formalism_PeriodIntegrals_UJClassMassAlt
import Definitions.hex_49.hex_ce.Def_Formalism_PeriodIntegrals_MassRankOne
import Definitions.hex_53.hex_38.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_FiniteDimensionalOfOrtho
import Definitions.hex_7a.hex_4e.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassZero
import Definitions.hex_9a.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassSteps
import Definitions.hex_d5.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassItems
import Theorems.hex_85.hex_87.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_classItemsAt_of_UJ
import Theorems.hex_23.hex_53.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_classItemsAt_one_of_UJ
import Theorems.hex_eb.hex_4d.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_volume_mass_of_low_ranks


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
open Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable [Fact Formalism.HermitianLattices.Ext.L3.HermRepUnram]
namespace Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
theorem _root_.solution (D : D7) (hT : VolTie D) (hV : VolRatioTrue D) (hG2 : GenusMassAt D 2)
    (hR : PI.MassRankOne.MassRankOne) (hM : PI.UJClassMass2.UJClassMass) : VolumeEqMass₂ D :=
  volume_mass_of_low_ranks D hT hV (classItemsAt_one_of_UJ hR hM D) (classItemsAt_of_UJ hM D 2 hG2)
end Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
