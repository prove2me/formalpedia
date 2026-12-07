-- Prove2me | Definitions.hex_99.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinCoproductUnitCocycleIdentitiesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinCoproductUnitCocycleIdentitiesStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T09:51:43.073325+00:00
-- url     : https://prove2.me/theorems/99ccc0fd-9869-5884-96b7-7c88f2e374e5
-- title:
--   Breuil Kisin Coproduct Unit Cocycle Identities Statement
-- statement:
--   Definitions and structural lemmas for Breuil Kisin Coproduct Unit Cocycle Identities Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinCoproductUnitCocycleIdentitiesStatement.lean

import Mathlib
import Definitions.hex_47.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinCoproductUnitCocycleIdentities
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_fc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Imports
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


