-- Prove2me | Definitions.hex_1f.hex_35.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Brauer
-- name    : GroundTheory_ProfiniteCohomology_GaloisCohomology_Brauer
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T07:46:41.703819+00:00
-- url     : https://prove2.me/theorems/1f356f55-94ad-5d89-bd5e-22d2ab9e423e
-- title:
--   Brauer
-- statement:
--   Definitions and structural lemmas for Brauer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GaloisCohomology/Brauer.lean

import Mathlib
import Definitions.hex_af.hex_8d.Def_GroundTheory_ProfiniteCohomology_Colimit
import Definitions.hex_69.hex_f3.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_UnitsInflationCochainsFHomApply
import Definitions.hex_57.hex_27.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_IsZeroGroupCohomologyQuotientToInvariantsGalAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.ProfCoh
open CategoryTheory groupCohomology IntermediateField
universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L] [IsGalois K L]
noncomputable def unitsInflation (E : IntermediateField K L) [FiniteDimensional K E] [Normal K E]
    (n : ℕ) : groupCohomology (galUnits.{u} K E) n ⟶ cohomology (galUnits.{u} K L) n :=
  HomologicalComplex.homologyMap (unitsInflationCochains E) n
noncomputable abbrev brauerInflation (E : IntermediateField K L) [FiniteDimensional K E]
    [Normal K E] : groupCohomology (galUnits.{u} K E) 2 ⟶ galoisBrauerGroup K L :=
  unitsInflation E 2
end GroundTheory.ProfCoh


