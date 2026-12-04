-- Prove2me | Definitions.hex_2b.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StratPeriodMatrixEquivariantHomCommFrobenius
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StratPeriodMatrixEquivariantHomCommFrobenius
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T11:39:00.950053+00:00
-- url     : https://prove2.me/theorems/2b83dd2a-6d51-5e8a-a9a8-1ef6adeca983
-- title:
--   Strat Period Matrix Equivariant Hom Comm Frobenius
-- statement:
--   Definitions and structural lemmas for Strat Period Matrix Equivariant Hom Comm Frobenius, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/StratPeriodMatrixEquivariantHomCommFrobenius.lean

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_a6.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinEvWIsUnitInjectiveDvdStatement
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
namespace GlobalTheory.BSP
end GlobalTheory.BSP


