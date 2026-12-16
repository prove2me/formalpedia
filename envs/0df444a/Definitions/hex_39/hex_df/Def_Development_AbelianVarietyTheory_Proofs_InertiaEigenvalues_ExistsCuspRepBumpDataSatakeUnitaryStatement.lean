-- Prove2me | Definitions.hex_39.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCuspRepBumpDataSatakeUnitaryStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCuspRepBumpDataSatakeUnitaryStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:48:50.473488+00:00
-- url     : https://prove2.me/theorems/39df2c40-1941-5958-ac7c-bde825ff0d2d
-- title:
--   Exists Cusp Rep Bump Data Satake Unitary Statement
-- statement:
--   Definitions and structural lemmas for Exists Cusp Rep Bump Data Satake Unitary Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCuspRepBumpDataSatakeUnitaryStatement.lean

import Mathlib
import Definitions.hex_b6.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCuspRepBumpDataSatakeUnitary
import Mathlib
import Definitions.hex_ec.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocFacOfNeg
import Definitions.hex_ba.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemMspan
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_36.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnrOutside
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.CuspRep GlobalTheory.JSW GroundTheory.Global.IdeleGroup Formalism.L2.Host Formalism.UG GlobalTheory.LFun
open scoped ENNReal nonZeroDivisors Classical


