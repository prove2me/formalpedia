-- Prove2me | Definitions.hex_d6.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LadicDescentStepToOEStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LadicDescentStepToOEStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T04:02:07.256469+00:00
-- url     : https://prove2.me/theorems/d610409f-0cef-561c-92cb-5810ce5910be
-- title:
--   Ladic Descent Step To OEStatement
-- statement:
--   Definitions and structural lemmas for Ladic Descent Step To OEStatement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LadicDescentStepToOEStatement.lean

import Mathlib
import Definitions.hex_6a.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LadicDescentStepToOE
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


