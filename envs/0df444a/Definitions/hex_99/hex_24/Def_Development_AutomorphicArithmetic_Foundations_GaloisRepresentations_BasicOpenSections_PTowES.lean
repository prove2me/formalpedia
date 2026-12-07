-- Prove2me | Definitions.hex_99.hex_24.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_PTowES
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_PTowES
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T01:36:07.997167+00:00
-- url     : https://prove2.me/theorems/9924aa44-03d5-5709-8753-a66760c3445a
-- title:
--   PTow ES
-- statement:
--   Definitions and structural lemmas for PTow ES, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/BasicOpenSections/PTowES.lean

import Definitions.hex_39.hex_50.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_PlaceData
import Definitions.hex_c7.hex_2d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_AllHolds
import Definitions.hex_f8.hex_d5.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_PResClosed
import Definitions.hex_fe.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProperSemiAbelianFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC GlobalTheory.Et NumberField IsDedekindDomain TensorProduct
open GlobalTheory.GalV (HTower Htot hop galV Splits IsCorrOp IsGalois pullTot galTot galTotRep pullTot_comp)
open UpperTheory.Gal.TranscendenceTraces (Wt trHQ)
open UpperTheory.Gal UpperTheory.Gal.Mod UpperTheory.Gal.Int.Geo
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
namespace UpperTheory.Gal.Mod.EtaleTowerBaseChange
section Lin
variable {R : Type*} [CommSemiring R] {ι : Type*} {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
end Lin
section Core
variable {Q L A B : Type*} [Field Q] [Field L] [Algebra Q L] [CharZero L]
  [AddCommGroup A] [Module Q A] [AddCommGroup B] [Module Q B]
end Core
section Geo
variable {k : Type} [Field k] (Ω : Type) [Field Ω] [Algebra k Ω]
end Geo
end UpperTheory.Gal.Mod.EtaleTowerBaseChange


