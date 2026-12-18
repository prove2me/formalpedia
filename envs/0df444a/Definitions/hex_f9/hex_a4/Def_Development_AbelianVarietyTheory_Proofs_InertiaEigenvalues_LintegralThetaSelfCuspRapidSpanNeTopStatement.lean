-- Prove2me | Definitions.hex_f9.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LintegralThetaSelfCuspRapidSpanNeTopStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LintegralThetaSelfCuspRapidSpanNeTopStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-17T22:39:28.766496+00:00
-- url     : https://prove2.me/theorems/f9a4c11c-e44e-565c-9e07-3c3f2d094288
-- title:
--   Lintegral Theta Self Cusp Rapid Span Ne Top Statement
-- statement:
--   Definitions and structural lemmas for Lintegral Theta Self Cusp Rapid Span Ne Top Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LintegralThetaSelfCuspRapidSpanNeTopStatement.lean

import Mathlib
import Definitions.hex_94.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LintegralThetaSelfCuspRapidSpanNeTop
import Definitions.hex_b7.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurDir
import Definitions.hex_ba.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemMspan
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_3d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicUnitriangularMulMemUnipotentTimesIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.CuspRep GlobalTheory.JSW GroundTheory.Global.IdeleGroup Formalism.L2.Host
open scoped ENNReal nonZeroDivisors


