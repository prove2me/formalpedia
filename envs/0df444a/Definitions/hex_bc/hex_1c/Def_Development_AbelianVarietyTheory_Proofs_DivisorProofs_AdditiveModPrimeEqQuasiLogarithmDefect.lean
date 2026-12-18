-- Prove2me | Definitions.hex_bc.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveModPrimeEqQuasiLogarithmDefect
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveModPrimeEqQuasiLogarithmDefect
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T03:09:15.055363+00:00
-- url     : https://prove2.me/theorems/bc1c631c-9827-57de-a341-6f0f99f3b556
-- title:
--   Additive Mod Prime Eq Quasi Logarithm Defect
-- statement:
--   Definitions and structural lemmas for Additive Mod Prime Eq Quasi Logarithm Defect, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditiveModPrimeEqQuasiLogarithmDefect.lean

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_b7.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricCocycleModIdealEqCoboundaryQuasiLogStatement
import Definitions.hex_85.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCoboundaryRepresentativeCocycleRulesStatement
import Definitions.hex_61.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefectCompatStatement
import Definitions.hex_c4.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffsInIdealOfPowerSeriesIffImage
import Definitions.hex_03.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPowerSeriesLiftQuotient
import Definitions.hex_91.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffMemIdealOfFormalGroupCoboundaryOneCoeffMemAStatement
import Definitions.hex_28.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFormalSeriesOfCoboundaryDvdPStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
namespace GlobalTheory.QLog
namespace DefectSurj
variable {R : Type} [CommRing R] {d : ℕ}
end DefectSurj
end GlobalTheory.QLog


