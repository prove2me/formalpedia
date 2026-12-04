-- Prove2me | solution 1 for Formalism.MainNotions.RT.volumeY0EqualsMass_of_massRatio_of_genusMass
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:31:43.449085+00:00
-- url     : https://prove2.me/submissions/1f894eaf-d21c-4f2d-85a9-af3e8169318c

import Definitions.hex_f8.hex_7d.Def_Formalism_SharpRestriction_GlobalSchurBounds_LinkMin
import Definitions.hex_d7.hex_4f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_PartFiveExplicitOfPropositions
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_c7.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_Lemmas
import Definitions.hex_08.hex_88.Def_Formalism_SharpRestriction_GlobalSchurBounds_MassRatioUnfoldedOfTheoremTwo
import Theorems.hex_c7.hex_49.Thm_Formalism_MainNotions_StandardLattice_volumeMass_of_unfolding
import Theorems.hex_51.hex_4e.Thm_Formalism_MainNotions_StandardLattice_volumeY0EqualsMass_of_aux2v
import Theorems.hex_11.hex_a5.Thm_Formalism_MainNotions_StandardLattice_volume_eq_mass_of_definite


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
theorem _root_.solution (D : D7) (hU : MassRatioUnderVolume D) (hv : GenusMassUnderVolume D) (hT : StandardLattice.VolTie D) : StandardLattice.BaseVolumeEqualsMass D :=
  StandardLattice.volumeY0EqualsMass_of_aux2v D (StandardLattice.volume_eq_mass_of_definite D (StandardLattice.volumeMass_of_unfolding D (hU hT)) (hv hT))
end Formalism.MainNotions.RT
