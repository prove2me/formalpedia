-- Prove2me | Definitions.hex_30.hex_7d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_SelfTwistEigenvalues_IwasawaVal
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_SelfTwistEigenvalues_IwasawaVal
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T11:15:24.833893+00:00
-- url     : https://prove2.me/theorems/307db2bc-11d8-5904-89c0-6d87051716eb
-- title:
--   Iwasawa Val
-- statement:
--   Definitions and structural lemmas for Iwasawa Val, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/SelfTwistEigenvalues/IwasawaVal.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Matrix
namespace UpperTheory.V.Pr.T
def IwReach {K : Type} [Field K] (V : ValuationSubring K) {n : ℕ} (Y Z : Matrix (Fin n) (Fin n) K) : Prop :=
  ∃ k : GL (Fin n) V, ((k : Matrix (Fin n) (Fin n) V).map V.subtype) * Y = Z
section
variable {K : Type} [Field K] (V : ValuationSubring K) {n : ℕ}
end
end UpperTheory.V.Pr.T


