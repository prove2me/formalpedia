-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.theorem_two_family_of_volume
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:19:18.353725+00:00
-- url     : https://prove2.me/submissions/199952c9-392c-4f19-87e5-89ff36d2cfab

import Definitions.hex_cf.hex_50.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_TheoremThreeAllUnitary
import Definitions.hex_3a.hex_d9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_TheoremTwoFamilyOfVolume
import Theorems.hex_97.hex_35.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_theorem_two_of_volume_ratio
import Theorems.hex_2a.hex_b2.Thm_Formalism_L2_Theta_VolTieG_volTie
import Theorems.hex_2f.hex_a2.Thm_Formalism_MainNotions_StandardLattice_volumeMass_of_definiteVolume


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
open Formalism.BasicNotions Formalism.MainNotions.StandardLattice
namespace Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (hR : TiedRealF Fm) (hV : VolRatioTrueF Fm)
    (v0 : ∀ x (i : Fm.Ix x), DefiniteVolumeEqMass (Fm.D x i)) : FamilyMassVolumeBounds Fm :=
  fun x i => volumeMass_of_definiteVolume (Fm.D x i)
    (theorem_two_of_volume_ratio (Fm.D x i) (hV x i) (Formalism.L2.Theta.VolTieG.volTie (hR x i).vol)) (v0 x i)
end Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
