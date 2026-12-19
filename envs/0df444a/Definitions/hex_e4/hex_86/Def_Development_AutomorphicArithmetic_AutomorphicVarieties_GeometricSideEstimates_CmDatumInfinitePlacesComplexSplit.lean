-- Prove2me | Definitions.hex_e4.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_CmDatumInfinitePlacesComplexSplit
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_CmDatumInfinitePlacesComplexSplit
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-19T00:57:53.524947+00:00
-- url     : https://prove2.me/theorems/e486ca01-70a3-5639-9a52-dfc0365f8219
-- title:
--   Cm Datum Infinite Places Complex Split
-- statement:
--   Definitions and structural lemmas for Cm Datum Infinite Places Complex Split, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GeometricSideEstimates/CmDatumInfinitePlacesComplexSplit.lean

import Definitions.hex_21.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_ThStmt
import Definitions.hex_0e.hex_00.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_L2Cusps_SplitEq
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
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open GroundTheory.Automorphic GroundTheory.Automorphic.CuspidalSpectrum GroundTheory.Global
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
end


