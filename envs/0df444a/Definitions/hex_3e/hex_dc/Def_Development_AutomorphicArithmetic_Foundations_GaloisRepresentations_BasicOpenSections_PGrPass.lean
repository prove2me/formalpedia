-- Prove2me | Definitions.hex_3e.hex_dc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_PGrPass
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_PGrPass
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T01:35:50.94299+00:00
-- url     : https://prove2.me/theorems/3edc7710-cf87-5261-8d26-a4cad39613d5
-- title:
--   PGr Pass
-- statement:
--   Definitions and structural lemmas for PGr Pass, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/BasicOpenSections/PGrPass.lean

import Definitions.hex_39.hex_50.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_PlaceData
import Definitions.hex_c7.hex_2d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_AllHolds
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
namespace UpperTheory.Gal.Mod.BlockProjectionMultiplicative
variable {d : ℕ} {L : Type} [Field L]
def blkPart (c : Fin d → ℕ) (M : Matrix (Fin d) (Fin d) L) : Matrix (Fin d) (Fin d) L :=
  fun i j => if c i = c j then M i j else 0
end UpperTheory.Gal.Mod.BlockProjectionMultiplicative


