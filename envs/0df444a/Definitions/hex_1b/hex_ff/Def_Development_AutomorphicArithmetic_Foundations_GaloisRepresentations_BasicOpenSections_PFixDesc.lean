-- Prove2me | Definitions.hex_1b.hex_ff.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_PFixDesc
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_PFixDesc
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T01:37:17.435362+00:00
-- url     : https://prove2.me/theorems/1bff8708-6a1f-5035-a563-e98c86e26ca2
-- title:
--   PFix Desc
-- statement:
--   Definitions and structural lemmas for PFix Desc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/BasicOpenSections/PFixDesc.lean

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
open UpperTheory.Gal.TranscendenceTraces (Wt trHQ IsWt fib)
open UpperTheory.Gal UpperTheory.Gal.Mod UpperTheory.Gal.Int.Geo
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
namespace UpperTheory.Gal.Mod.FixedDescent
section Geo
variable {k : Type} [Field k] (Ω : Type) [Field Ω] [Algebra k Ω]
end Geo
end UpperTheory.Gal.Mod.FixedDescent


