-- Prove2me | Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocToFracAlgebraMap
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocToFracAlgebraMap
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T10:22:43.324208+00:00
-- url     : https://prove2.me/theorems/9e2572f3-eb82-45ed-8aba-5c928deff7ff
-- title:
--   Loc To Frac Algebra Map
-- statement:
--   Definitions and structural lemmas for Loc To Frac Algebra Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocToFracAlgebraMap.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.LocM.Lift
variable {R : Type} [CommRing R] [IsDomain R]
def locToFrac (P : Ideal R) [P.IsPrime] : Localization.AtPrime P →+* FractionRing R :=
  (Localization.mapToFractionRing (FractionRing R) P.primeCompl (Localization.AtPrime P)
    (Ideal.primeCompl_le_nonZeroDivisors P)).toRingHom
end GlobalTheory.LocM.Lift


