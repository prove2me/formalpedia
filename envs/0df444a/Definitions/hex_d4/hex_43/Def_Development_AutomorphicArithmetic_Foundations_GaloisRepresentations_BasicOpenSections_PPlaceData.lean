-- Prove2me | Definitions.hex_d4.hex_43.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_PPlaceData
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_PPlaceData
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T01:38:37.265942+00:00
-- url     : https://prove2.me/theorems/d4438900-efe5-5ce4-81e1-74a92bf6cb7c
-- title:
--   PPlace Data
-- statement:
--   Definitions and structural lemmas for PPlace Data, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/BasicOpenSections/PPlaceData.lean

import Definitions.hex_39.hex_50.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_PlaceData
import Definitions.hex_c7.hex_2d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_AllHolds
import Definitions.hex_35.hex_d4.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PowSubMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC GlobalTheory.Et NumberField IsDedekindDomain TensorProduct
open GlobalTheory.GalV (HTower Htot hop galV Splits IsCorrOp IsGalois pullTot)
open UpperTheory.Gal.TranscendenceTraces (Wt trHQ)
open UpperTheory.Gal UpperTheory.Gal.Mod UpperTheory.Gal.Int.Geo
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
namespace UpperTheory.Gal.Mod.PlaceDataValuations
end UpperTheory.Gal.Mod.PlaceDataValuations


