-- Prove2me | Definitions.hex_8a.hex_43.Def_GroundTheory_GlobalFields_HerbrandQuotients_SUnits
-- name    : GroundTheory_GlobalFields_HerbrandQuotients_SUnits
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-25T05:54:47.352531+00:00
-- url     : https://prove2.me/theorems/8a43681d-f6a5-5e2c-933e-79abbae22d3a
-- title:
--   SUnits
-- statement:
--   Definitions and structural lemmas for SUnits, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/HerbrandQuotients/SUnits.lean

import Mathlib
import Definitions.hex_f1.hex_db.Def_GroundTheory_GlobalFields_SUnits
import Definitions.hex_db.hex_b7.Def_GroundTheory_GlobalFields_HerbrandQuotients_Lattice
import Definitions.hex_e2.hex_cb.Def_GroundTheory_GlobalFields_HerbrandQuotients_SUnitsExact
import Definitions.hex_41.hex_fa.Def_GroundTheory_GlobalFields_HerbrandQuotients_SUnitsPerm
import Definitions.hex_7c.hex_28.Def_GroundTheory_GlobalFields_HerbrandQuotients_SUnitsRep
import Definitions.hex_23.hex_5e.Def_GroundTheory_GlobalFields_HerbrandQuotients_UnitsHerbrandValue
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
open NumberField IsDedekindDomain MulAction Module
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]
variable (S : Set (HeightOneSpectrum (𝓞 L))) [Finite S]
end
end GroundTheory.Global


