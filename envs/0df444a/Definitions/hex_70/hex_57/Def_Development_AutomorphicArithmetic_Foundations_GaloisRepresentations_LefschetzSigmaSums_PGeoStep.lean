-- Prove2me | Definitions.hex_70.hex_57.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LefschetzSigmaSums_PGeoStep
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LefschetzSigmaSums_PGeoStep
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T08:57:03.349595+00:00
-- url     : https://prove2.me/theorems/70574cfb-f4f5-5eae-ac76-1d4cb65c86e3
-- title:
--   PGeo Step
-- statement:
--   Definitions and structural lemmas for PGeo Step, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LefschetzSigmaSums/PGeoStep.lean

import Mathlib
import Definitions.hex_69.hex_db.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LefschetzSigmaSums_HodgeTraceFromLefschetzAndGroupSide
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_d1.hex_4e.Thm_GlobalTheory_WeilDeligne_WD_ind

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open GlobalTheory.HodgeCoh
open UpperTheory.Gal.G3 (hodge ind)
open UpperTheory.Gal.Int.Geo (KS Lv Sc)
open scoped Classical
namespace UpperTheory.Gal.LocalSmoothExtension
end UpperTheory.Gal.LocalSmoothExtension


