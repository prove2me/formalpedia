-- Prove2me | Definitions.hex_e7.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntertwinerNonzeroOnGeneratingSet
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntertwinerNonzeroOnGeneratingSet
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T03:34:24.67105+00:00
-- url     : https://prove2.me/theorems/e70f951a-23da-48b9-b0f3-6b412e75f2a0
-- title:
--   Intertwiner Nonzero On Generating Set
-- statement:
--   Definitions and structural lemmas for Intertwiner Nonzero On Generating Set, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntertwinerNonzeroOnGeneratingSet.lean

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S
open scoped InnerProductSpace
namespace GlobalTheory.GraphIntertwiner
noncomputable def inlL (H V : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] : H →L[ℂ] WithLp 2 (H × V) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H V).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℂ H V)
noncomputable def sumL {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (a : H →L[ℂ] H) (b : V →L[ℂ] V) :
    WithLp 2 (H × V) →L[ℂ] WithLp 2 (H × V) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H V).symm.toContinuousLinearMap.comp
    ((a.prodMap b).comp (WithLp.prodContinuousLinearEquiv 2 ℂ H V).toContinuousLinearMap)
end GlobalTheory.GraphIntertwiner


