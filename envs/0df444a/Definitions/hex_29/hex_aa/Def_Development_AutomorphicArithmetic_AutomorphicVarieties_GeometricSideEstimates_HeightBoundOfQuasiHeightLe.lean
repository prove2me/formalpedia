-- Prove2me | Definitions.hex_29.hex_aa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_HeightBoundOfQuasiHeightLe
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_HeightBoundOfQuasiHeightLe
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-19T00:56:33.304544+00:00
-- url     : https://prove2.me/theorems/29aa6e1b-81f6-588f-8f84-ba57f0dfc192
-- title:
--   Height Bound Of Quasi Height Le
-- statement:
--   Definitions and structural lemmas for Height Bound Of Quasi Height Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GeometricSideEstimates/HeightBoundOfQuasiHeightLe.lean

import Definitions.hex_21.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_ThStmt
import Definitions.hex_43.hex_46.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_QhtFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.Lit.Geo
section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.Af GlobalTheory.UnitaryBC UpperTheory.V
open GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
end


