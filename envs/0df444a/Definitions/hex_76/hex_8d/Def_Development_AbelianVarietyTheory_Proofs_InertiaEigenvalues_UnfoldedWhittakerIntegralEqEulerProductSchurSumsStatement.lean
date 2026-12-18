-- Prove2me | Definitions.hex_76.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnfoldedWhittakerIntegralEqEulerProductSchurSumsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnfoldedWhittakerIntegralEqEulerProductSchurSumsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:27:34.830286+00:00
-- url     : https://prove2.me/theorems/768d816c-d85b-5f53-8a11-d5de19bd34d1
-- title:
--   Unfolded Whittaker Integral Eq Euler Product Schur Sums Statement
-- statement:
--   Definitions and structural lemmas for Unfolded Whittaker Integral Eq Euler Product Schur Sums Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnfoldedWhittakerIntegralEqEulerProductSchurSumsStatement.lean

import Mathlib
import Definitions.hex_89.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnfoldedWhittakerIntegralEqEulerProductSchurSums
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


