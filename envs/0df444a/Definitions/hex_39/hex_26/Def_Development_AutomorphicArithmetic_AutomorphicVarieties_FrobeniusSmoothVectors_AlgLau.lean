-- Prove2me | Definitions.hex_39.hex_26.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_AlgLau
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_AlgLau
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T14:00:20.48851+00:00
-- url     : https://prove2.me/theorems/39263aba-7237-5575-a80f-99ec47865143
-- title:
--   Alg Lau
-- statement:
--   Definitions and structural lemmas for Alg Lau, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/AlgLau.lean

import Definitions.hex_f7.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_AlgDefs
import Definitions.hex_ee.hex_67.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_AlgTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr
noncomputable def UpperTheory.V.Fr.lauT (K : Type) [CommRing K] : Multiplicative ℤ →* (AddMonoidAlgebra K ℤ)ˣ :=
  (AddMonoidAlgebra.of K ℤ).toHomUnits


