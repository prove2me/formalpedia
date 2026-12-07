-- Prove2me | Definitions.hex_4c.hex_e2.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalGaloisCompatibility_Chl
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalGaloisCompatibility_Chl
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T23:02:19.356331+00:00
-- url     : https://prove2.me/theorems/4ce25d7f-3e57-5d65-bd4d-e896b298ac73
-- title:
--   Chl
-- statement:
--   Definitions and structural lemmas for Chl, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalGaloisCompatibility/Chl.lean

import Mathlib
import Definitions.hex_40.hex_6a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_CrystallineInputs_OfInputs
import Definitions.hex_08.hex_86.Def_Development_AbelianVarietyTheory_Statements_EllipticCurveLevels_IsQg
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GlobalTheory.GalCut GlobalTheory.RoadU
namespace UpperTheory.Gal.ToralGalois
structure Inq : Prop extends UpperTheory.Gal.Int.Inp.Inp where
  chl : ∀ (K M : Type) [Field K] [NumberField K] [IsTotallyComplex K] [Field M] [NumberField M] [IsTotallyComplex M] [Algebra K M]
    [IsGalois K M], (Module.finrank K M).Prime → ∀ (a : ℕ), 1 ≤ a → ∀ (π : CuspSub K a) (P : CuspSub M a), IsLift π P → CharLift π P
end UpperTheory.Gal.ToralGalois


