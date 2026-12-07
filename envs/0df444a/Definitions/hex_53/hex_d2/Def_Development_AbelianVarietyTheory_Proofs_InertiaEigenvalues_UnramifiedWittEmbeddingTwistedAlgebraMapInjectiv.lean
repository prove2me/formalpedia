-- Prove2me | Definitions.hex_53.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedWittEmbeddingTwistedAlgebraMapInjectiv
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedWittEmbeddingTwistedAlgebraMapInjectiv
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T11:18:54.300607+00:00
-- url     : https://prove2.me/theorems/53d22145-8419-564d-9675-c4b882db519e
-- title:
--   Unramified Witt Embedding Twisted Algebra Map Injectiv
-- statement:
--   Definitions and structural lemmas for Unramified Witt Embedding Twisted Algebra Map Injectiv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnramifiedWittEmbeddingTwistedAlgebraMapInjectiv.lean

import Mathlib
import Definitions.hex_06.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffOfW
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Filter GlobalTheory.CrysPrism
open scoped Formalism.Per
namespace GlobalTheory.CrysPrism
end GlobalTheory.CrysPrism


