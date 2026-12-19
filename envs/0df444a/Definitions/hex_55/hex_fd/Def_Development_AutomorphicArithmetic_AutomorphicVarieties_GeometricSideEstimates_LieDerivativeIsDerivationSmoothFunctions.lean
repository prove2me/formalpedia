-- Prove2me | Definitions.hex_55.hex_fd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_LieDerivativeIsDerivationSmoothFunctions
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_LieDerivativeIsDerivationSmoothFunctions
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-19T00:56:19.001248+00:00
-- url     : https://prove2.me/theorems/55fddb68-a74d-5c5e-ab01-885390671745
-- title:
--   Lie Derivative Is Derivation Smooth Functions
-- statement:
--   Definitions and structural lemmas for Lie Derivative Is Derivation Smooth Functions, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GeometricSideEstimates/LieDerivativeIsDerivationSmoothFunctions.lean

import Definitions.hex_21.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_ThStmt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.Lit.Geo
open NumberField Matrix GlobalTheory.CuspRep
section
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
end


