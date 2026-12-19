-- Prove2me | Definitions.hex_e2.hex_5d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_DerivSimilitudeCharAtOneEqTrace
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_DerivSimilitudeCharAtOneEqTrace
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-19T00:56:49.842543+00:00
-- url     : https://prove2.me/theorems/e25db9ab-2ac4-5f88-a72d-b61524b52055
-- title:
--   Deriv Similitude Char At One Eq Trace
-- statement:
--   Definitions and structural lemmas for Deriv Similitude Char At One Eq Trace, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GeometricSideEstimates/DerivSimilitudeCharAtOneEqTrace.lean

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
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.Af GlobalTheory.UnitaryBC UpperTheory.V.Lit.Dr UpperTheory.V.Lit.Bor
open scoped ContDiff
variable {E : Type} [Field E] [NumberField E] {a : ℕ}


