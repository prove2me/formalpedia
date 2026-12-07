-- Prove2me | Definitions.hex_cc.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitOfFrobeniusDvdEisensteinPowMulStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitOfFrobeniusDvdEisensteinPowMulStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T11:30:42.442334+00:00
-- url     : https://prove2.me/theorems/cc30b02f-0c6c-5bfe-80f9-89d7c4a65428
-- title:
--   Is Unit Of Frobenius Dvd Eisenstein Pow Mul Statement
-- statement:
--   Definitions and structural lemmas for Is Unit Of Frobenius Dvd Eisenstein Pow Mul Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsUnitOfFrobeniusDvdEisensteinPowMulStatement.lean

import Mathlib
import Definitions.hex_8d.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitOfFrobeniusDvdEisensteinPowMul
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open Matrix


