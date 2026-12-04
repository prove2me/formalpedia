-- Prove2me | Definitions.hex_5f.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLinearSystemConeAlgebraIffCoeff
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLinearSystemConeAlgebraIffCoeff
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T11:32:36.345509+00:00
-- url     : https://prove2.me/theorems/5f7262cc-3d75-51e3-bf15-2222f20c3775
-- title:
--   Mem Linear System Cone Algebra Iff Coeff
-- statement:
--   Definitions and structural lemmas for Mem Linear System Cone Algebra Iff Coeff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemLinearSystemConeAlgebraIffCoeff.lean

import Mathlib
import Definitions.hex_84.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Multiplier
import Definitions.hex_a3.hex_30.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsAlgebraicIndependentGenericPoint
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjPointIdealMemProjComponentsOfIsProjPureDim
import Definitions.hex_b8.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFormDegreeLeHilbertDegreeEvalNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.ChowHt GlobalTheory.CompHt GlobalTheory.DegCmp Filter
open scoped ENNReal
set_option autoImplicit false
namespace GlobalTheory.DegCmp
end GlobalTheory.DegCmp


