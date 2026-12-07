-- Prove2me | Definitions.hex_ee.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinPrismCoproductIsPushoutBaseChangeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinPrismCoproductIsPushoutBaseChangeStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T09:39:13.746567+00:00
-- url     : https://prove2.me/theorems/eef8951f-2408-5fd4-af8c-02e87b74d2da
-- title:
--   Breuil Kisin Prism Coproduct Is Pushout Base Change Statement
-- statement:
--   Definitions and structural lemmas for Breuil Kisin Prism Coproduct Is Pushout Base Change Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinPrismCoproductIsPushoutBaseChangeStatement.lean

import Mathlib
import Definitions.hex_35.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinPrismCoproductIsPushoutBaseChange
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdIPowLe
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


