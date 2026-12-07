-- Prove2me | Definitions.hex_8c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisElementMovingTiltedUniformizer
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisElementMovingTiltedUniformizer
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T11:18:17.971243+00:00
-- url     : https://prove2.me/theorems/8c578068-89ed-5a01-b7e8-4e074e592c6c
-- title:
--   Exists Galois Element Moving Tilted Uniformizer
-- statement:
--   Definitions and structural lemmas for Exists Galois Element Moving Tilted Uniformizer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsGaloisElementMovingTiltedUniformizer.lean

import Mathlib
import Definitions.hex_4a.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanOfPowMul
import Definitions.hex_60.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormPowRamifiedUniformizerFieldZpow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
namespace GlobalTheory.KummerMove
section
variable {l : ℕ} [hl : Fact l.Prime]
variable {e : ℕ} [NeZero e]
end
end GlobalTheory.KummerMove


