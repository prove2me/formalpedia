-- Prove2me | Definitions.hex_98.hex_d6.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleHerbrand
-- name    : GroundTheory_GlobalFields_IdeleGroups_SIdeleHerbrand
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T11:43:38.619301+00:00
-- url     : https://prove2.me/theorems/98d62ba4-e836-56ab-ab76-1e00e9874f13
-- title:
--   SIdele Herbrand
-- statement:
--   Definitions and structural lemmas for SIdele Herbrand, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/SIdeleHerbrand.lean

import Mathlib
import Definitions.hex_a2.hex_98.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleHerbrand_Places
import Definitions.hex_1d.hex_d4.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Finite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.Global
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum GroundTheory.GroupCoh
open scoped NumberField.LiesOver
open SemiLocal (PlacesOver)
noncomputable section
namespace IdeleGroup
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable [IsGalois K L] [Fintype Gal(L/K)]
end IdeleGroup
end
end GroundTheory.Global


