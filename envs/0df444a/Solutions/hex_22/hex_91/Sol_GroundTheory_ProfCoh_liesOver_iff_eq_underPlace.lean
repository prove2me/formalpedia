-- Prove2me | solution 1 for GroundTheory.ProfCoh.liesOver_iff_eq_underPlace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T21:09:33.880445+00:00
-- url     : https://prove2.me/submissions/6fee483a-fa3f-40cd-b4a5-552f48e371ca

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
variable {F : Type u} [Field F] [NumberField F] {L : Type u} [Field L] [NumberField L] [Algebra F L]
variable (S : Set (HeightOneSpectrum (𝓞 F)))
omit [NumberField F] [NumberField L]
namespace GroundTheory.ProfCoh
theorem _root_.solution {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)} :
    w.asIdeal.LiesOver v.asIdeal ↔ v = underPlace w :=
  ⟨fun h => HeightOneSpectrum.ext h.over, fun h => h ▸ ⟨rfl⟩⟩
end GroundTheory.ProfCoh
