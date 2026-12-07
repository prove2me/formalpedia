-- Prove2me | Definitions.hex_b6.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StratifiedCrystalValueMapCommFrobenius
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StratifiedCrystalValueMapCommFrobenius
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T00:13:16.003339+00:00
-- url     : https://prove2.me/theorems/b62190fa-be13-5e0f-857e-0dd1b3404d7f
-- title:
--   Stratified Crystal Value Map Comm Frobenius
-- statement:
--   Definitions and structural lemmas for Stratified Crystal Value Map Comm Frobenius, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/StratifiedCrystalValueMapCommFrobenius.lean

import Mathlib
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdIPowLe
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_95.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FramedCrystalFrobeniusCoordinatesStatement
import Definitions.hex_e2.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrismCoverReceivingBreuilKisinStatement
import Definitions.hex_bb.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InjectiveAndRangeOfPrismCoverStatement
import Definitions.hex_44.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinHomEisensteinSpanAndNonZeroDivisorStatement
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


