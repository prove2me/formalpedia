-- Prove2me | Definitions.hex_32.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHomogeneousAndHilbertPolyEqOfPrimeInSaturation
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHomogeneousAndHilbertPolyEqOfPrimeInSaturation
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T00:33:25.764398+00:00
-- url     : https://prove2.me/theorems/324e41fc-67c5-579e-9f97-6e83b8abc537
-- title:
--   Is Homogeneous And Hilbert Poly Eq Of Prime In Saturation
-- statement:
--   Definitions and structural lemmas for Is Homogeneous And Hilbert Poly Eq Of Prime In Saturation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHomogeneousAndHilbertPolyEqOfPrimeInSaturation.lean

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
open MvPolynomial Filter
namespace GlobalTheory
namespace SatHilb
attribute [local instance] MvPolynomial.gradedAlgebra
variable {ι K : Type*} [Field K]
end SatHilb
end GlobalTheory


