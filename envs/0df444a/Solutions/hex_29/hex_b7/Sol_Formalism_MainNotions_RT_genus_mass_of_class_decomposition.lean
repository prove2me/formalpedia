-- Prove2me | solution 1 for Formalism.MainNotions.RT.genus_mass_of_class_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T20:30:18.175745+00:00
-- url     : https://prove2.me/submissions/b2e965a8-87bd-4c05-a7c8-d91fca933865

import Definitions.hex_f8.hex_7d.Def_Formalism_SharpRestriction_GlobalSchurBounds_LinkMin
import Definitions.hex_d7.hex_4f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_PartFiveExplicitOfPropositions
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_c7.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_Lemmas
import Definitions.hex_08.hex_88.Def_Formalism_SharpRestriction_GlobalSchurBounds_MassRatioUnfoldedOfTheoremTwo
import Theorems.hex_c2.hex_df.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_mass_volume_identity_of_class_decomp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RT
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Lnk Formalism.MainNotions.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory
namespace Formalism.MainNotions.RT
theorem _root_.solution (D : D7) (hG : Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.GenusMassStd D)
    (hC : Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.DefClassDecomp D) : GenusMassUnderVolume D :=
  fun hT => Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.mass_volume_identity_of_class_decomp D hT hG hC
end Formalism.MainNotions.RT
