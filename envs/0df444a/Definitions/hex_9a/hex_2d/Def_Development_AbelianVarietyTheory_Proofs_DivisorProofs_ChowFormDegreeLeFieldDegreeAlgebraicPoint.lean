-- Prove2me | Definitions.hex_9a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChowFormDegreeLeFieldDegreeAlgebraicPoint
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChowFormDegreeLeFieldDegreeAlgebraicPoint
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T00:29:02.567699+00:00
-- url     : https://prove2.me/theorems/9a2d7d3f-5f6a-5974-aeca-77096494683b
-- title:
--   Chow Form Degree Le Field Degree Algebraic Point
-- statement:
--   Definitions and structural lemmas for Chow Form Degree Le Field Degree Algebraic Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChowFormDegreeLeFieldDegreeAlgebraicPoint.lean

import Mathlib
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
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
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.ChowHt GlobalTheory.CompHt
namespace GlobalTheory.CompHt.PointUp
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {N : ℕ}
end GlobalTheory.CompHt.PointUp


