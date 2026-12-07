-- Prove2me | Definitions.hex_4d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EnvRingExistsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EnvRingExistsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T09:25:02.660276+00:00
-- url     : https://prove2.me/theorems/4d139707-b5e0-501e-8001-15d53dd2baf6
-- title:
--   Env Ring Exists Statement
-- statement:
--   Definitions and structural lemmas for Env Ring Exists Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EnvRingExistsStatement.lean

import Mathlib
import Definitions.hex_c5.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EnvRingExists
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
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


