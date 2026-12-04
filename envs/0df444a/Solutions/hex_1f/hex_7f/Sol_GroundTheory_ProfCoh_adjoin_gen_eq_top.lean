-- Prove2me | solution 1 for GroundTheory.ProfCoh.adjoin_gen_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:40:27.812379+00:00
-- url     : https://prove2.me/submissions/d2a9ced3-ba07-4a9a-bbb1-ded4717f1f36

import Mathlib
import Definitions.hex_f1.hex_db.Def_GroundTheory_GlobalFields_SUnits
import Definitions.hex_c5.hex_72.Def_GroundTheory_GlobalFields_KummerTheory_Unramified
import Definitions.hex_d1.hex_6a.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_IsUnramifiedOutsideIffLeMaxUnramifiedOutside
import Definitions.hex_d1.hex_84.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SUnitsDefs
import Definitions.hex_cf.hex_a7.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Kummer
import Definitions.hex_01.hex_56.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SUnits

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum CategoryTheory
universe u
variable {F : Type u} [Field F] [NumberField F] {Ω : Type u} [Field Ω] [Algebra F Ω]
variable (S : Set (HeightOneSpectrum (𝓞 F)))
namespace GroundTheory.ProfCoh
theorem _root_.solution (L : Type u) [Field L] [Algebra L Ω] (α : Ω) :
    IntermediateField.adjoin L {IntermediateField.AdjoinSimple.gen L α} = ⊤ := by
  apply IntermediateField.map_injective (IntermediateField.adjoin L {α}).val
  rw [IntermediateField.adjoin_map, Set.image_singleton, IntermediateField.val_mk,
    IntermediateField.AdjoinSimple.coe_gen, ← AlgHom.fieldRange_eq_map,
    IntermediateField.fieldRange_val]
end GroundTheory.ProfCoh
