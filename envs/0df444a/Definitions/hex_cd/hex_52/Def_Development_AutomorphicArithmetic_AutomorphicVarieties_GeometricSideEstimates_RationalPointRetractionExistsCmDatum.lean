-- Prove2me | Definitions.hex_cd.hex_52.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_RationalPointRetractionExistsCmDatum
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_RationalPointRetractionExistsCmDatum
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-19T00:55:11.19206+00:00
-- url     : https://prove2.me/theorems/cd529820-3b5c-5179-b817-8d9e7a055475
-- title:
--   Rational Point Retraction Exists Cm Datum
-- statement:
--   Definitions and structural lemmas for Rational Point Retraction Exists Cm Datum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GeometricSideEstimates/RationalPointRetractionExistsCmDatum.lean

import Definitions.hex_21.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_ThStmt
import Definitions.hex_0e.hex_00.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_L2Cusps_SplitEq
import Definitions.hex_f2.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_InfEmbGrpEq
import Definitions.hex_70.hex_2a.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsAreCuspForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum
open UpperTheory.V UpperTheory.V.Lit.Geo
section
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
variable [IsTotallyComplex E]
end


