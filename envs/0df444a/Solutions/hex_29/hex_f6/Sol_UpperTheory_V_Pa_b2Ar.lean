-- Prove2me | solution 1 for UpperTheory.V.Pa.b2Ar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:01:32.900014+00:00
-- url     : https://prove2.me/submissions/940cf95e-08ee-4b06-9350-4eec877a6256

import Definitions.hex_d3.hex_83.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ArchimedeanH0Cards_ObstructionBoundOfDuality
import Definitions.hex_a9.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ArchimedeanH0Cards_CardOfAddEquiv
import Definitions.hex_1d.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ArchimedeanH0Cards_ArGlob
import Definitions.hex_6d.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ArchimedeanH0Cards_ArchH0Card
import Definitions.hex_48.hex_df.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ArchimedeanH0Cards_CkCastMod
import Definitions.hex_66.hex_ef.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ArchimedeanH0Cards_ArUr
import Definitions.hex_d8.hex_b8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ArchimedeanH0Cards_DegSplit
import Definitions.hex_1e.hex_91.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ArchimedeanH0Cards_CohAxIso
import Definitions.hex_c8.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AutomorphicDetection_TaylorWilesObstructionBound
import Theorems.hex_56.hex_bc.Thm_UpperTheory_V_Pa_B2_cohAxAr
import Theorems.hex_be.hex_86.Thm_GlobalTheory_Published_PoitouTateDuality_odd
import Theorems.hex_b0.hex_e6.Thm_UpperTheory_V_Pa_B2_cohAxIso
import Theorems.hex_60.hex_8c.Thm_UpperTheory_V_Pa_B2_obstructionBound_of_duality


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V.W UpperTheory.V.Pa.B2
open UpperTheory UpperTheory.V UpperTheory.V.Pa
namespace UpperTheory.V.Pa
theorem _root_.solution : TaylorWilesObstructionBound := fun hP l _ L Ω _ _ _ _ _ _ s V0 O _ _ _ _ _ n r T P x k al _ _ hPL hE =>
  obstructionBound_of_duality l _ _ T n x k al (Module.finrank ℚ (Lp L)) s.odd ⟨_, B2.cohAxAr hP l L Ω s V0 V0 O n r⟩
    (fun N => ⟨_, cohAxIso l _ _ _ (P.e N) _ _ (P.e_inj N) (B2.cohAxAr hP l L Ω s V0 (P.V N) O n r)⟩) hPL hE
end UpperTheory.V.Pa
