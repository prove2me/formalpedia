-- Prove2me | Definitions.hex_00.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankinSelbergKernelZeroCoeffTwoCentralCharsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankinSelbergKernelZeroCoeffTwoCentralCharsStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-17T22:33:59.069894+00:00
-- url     : https://prove2.me/theorems/00aedf4e-2c54-5468-8f5c-67a5d6e08c52
-- title:
--   Rankin Selberg Kernel Zero Coeff Two Central Chars Statement
-- statement:
--   Definitions and structural lemmas for Rankin Selberg Kernel Zero Coeff Two Central Chars Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RankinSelbergKernelZeroCoeffTwoCentralCharsStatement.lean

import Mathlib
import Definitions.hex_84.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankinSelbergKernelZeroCoeffTwoCentralChars
import Mathlib
import Definitions.hex_3e.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOfMemSmoothSpan
import Definitions.hex_ba.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemMspan
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_05.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNormRsHatLeConst
import Definitions.hex_ec.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaIntegralUpperMspan
import Definitions.hex_3e.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousIntegralOfCompact
import Definitions.hex_59.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SetIntegralRsHatZero
import Definitions.hex_b4.hex_45.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspFormRapidKernelSmoothSpanSmoothCuspidalBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CuspRep GlobalTheory.UnitaryBC GroundTheory.Global.IdeleGroup Formalism.L2.Host
open scoped nonZeroDivisors ComplexConjugate


