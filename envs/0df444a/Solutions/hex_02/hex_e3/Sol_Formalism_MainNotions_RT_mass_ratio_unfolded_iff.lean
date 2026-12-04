-- Prove2me | solution 1 for Formalism.MainNotions.RT.mass_ratio_unfolded_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:42:19.288499+00:00
-- url     : https://prove2.me/submissions/9bfdf707-74cc-4293-b297-9e6fff9ff6f8

import Definitions.hex_f8.hex_7d.Def_Formalism_SharpRestriction_GlobalSchurBounds_LinkMin
import Definitions.hex_d7.hex_4f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_PartFiveExplicitOfPropositions
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_c7.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_Lemmas
import Definitions.hex_08.hex_88.Def_Formalism_SharpRestriction_GlobalSchurBounds_MassRatioUnfoldedOfTheoremTwo
import Theorems.hex_95.hex_c1.Thm_Formalism_MainNotions_RT_mass_ratio_unfolded_of_theorem_two
import Theorems.hex_c7.hex_49.Thm_Formalism_MainNotions_StandardLattice_volumeMass_of_unfolding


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
theorem _root_.solution (D : D7) : StandardLattice.VolumeRatio₂ D ↔ StandardLattice.Conclusion2 D :=
  ⟨StandardLattice.volumeMass_of_unfolding D, mass_ratio_unfolded_of_theorem_two D⟩
end Formalism.MainNotions.RT
