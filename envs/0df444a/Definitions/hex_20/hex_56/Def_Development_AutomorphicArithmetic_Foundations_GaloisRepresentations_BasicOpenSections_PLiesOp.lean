-- Prove2me | Definitions.hex_20.hex_56.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_PLiesOp
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_PLiesOp
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T01:37:51.261478+00:00
-- url     : https://prove2.me/theorems/20565f36-b33a-5399-bdbe-298565601a1f
-- title:
--   PLies Op
-- statement:
--   Definitions and structural lemmas for PLies Op, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/BasicOpenSections/PLiesOp.lean

import Definitions.hex_39.hex_50.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_PlaceData
import Definitions.hex_c7.hex_2d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_AllHolds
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
open UpperTheory.Gal.TranscendenceTraces (Wt trHQ gp fib IsWt)
open UpperTheory.Gal UpperTheory.Gal.Mod UpperTheory.Gal.Int.Geo
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
namespace UpperTheory.Gal.Mod.LiesOverOperations
section Geo
variable {k : Type} [Field k] (Ω : Type) [Field Ω] [Algebra k Ω]
end Geo
end UpperTheory.Gal.Mod.LiesOverOperations


