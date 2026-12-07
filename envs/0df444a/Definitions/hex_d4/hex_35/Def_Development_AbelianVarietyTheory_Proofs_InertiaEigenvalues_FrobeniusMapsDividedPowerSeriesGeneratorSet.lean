-- Prove2me | Definitions.hex_d4.hex_35.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusMapsDividedPowerSeriesGeneratorSet
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusMapsDividedPowerSeriesGeneratorSet
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T11:19:01.95148+00:00
-- url     : https://prove2.me/theorems/d4354d52-b4e2-554d-a432-2cc28312161e
-- title:
--   Frobenius Maps Divided Power Series Generator Set
-- statement:
--   Definitions and structural lemmas for Frobenius Maps Divided Power Series Generator Set, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusMapsDividedPowerSeriesGeneratorSet.lean

import Mathlib
import Definitions.hex_4e.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CstSApply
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


