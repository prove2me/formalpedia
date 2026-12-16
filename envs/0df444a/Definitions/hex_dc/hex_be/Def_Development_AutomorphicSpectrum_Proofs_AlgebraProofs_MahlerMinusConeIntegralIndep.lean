-- Prove2me | Definitions.hex_dc.hex_be.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MahlerMinusConeIntegralIndep
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MahlerMinusConeIntegralIndep
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T20:40:09.280507+00:00
-- url     : https://prove2.me/theorems/dcbea26b-b5bf-51e2-8ac2-7926423fa036
-- title:
--   Mahler Minus Cone Integral Indep
-- statement:
--   Definitions and structural lemmas for Mahler Minus Cone Integral Indep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/MahlerMinusConeIntegralIndep.lean

import Mathlib
import Definitions.hex_5a.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsSigmaCompactConeInter
import Definitions.hex_ec.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IntegralFubiniStudySumConeStatement
import Definitions.hex_68.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SphereMeanNormalizedGroupsStatement
import Definitions.hex_17.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AePolynomialNonvanishingRowsStatement
import Definitions.hex_4e.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChowFormFibreSpecializationStatement
import Definitions.hex_ee.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AeFibrePointsCardEqDegreeStatement
import Definitions.hex_00.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GaussianMatrixMeasurePosFiniteStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Heights₂.Heights MeasureTheory MvPolynomial Matrix GlobalTheory.CompanionTheory.Ar.Short.Crofton
open scoped ENNReal
namespace GlobalTheory.CompanionTheory.Ar.Short.Crofton
end GlobalTheory.CompanionTheory.Ar.Short.Crofton


