-- Prove2me | Definitions.hex_68.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlNormOneAdelicQuotientVolumeOneEqResidue
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlNormOneAdelicQuotientVolumeOneEqResidue
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T05:31:02.318107+00:00
-- url     : https://prove2.me/theorems/681aa006-a0a1-467f-a5c2-13d6743df836
-- title:
--   Gl Norm One Adelic Quotient Volume One Eq Residue
-- statement:
--   Definitions and structural lemmas for Gl Norm One Adelic Quotient Volume One Eq Residue, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GlNormOneAdelicQuotientVolumeOneEqResidue.lean

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
namespace GlobalTheory.NormOneVol
section Lattices
variable {E : Type} [Field E] [NumberField E]
open scoped nonZeroDivisors
end Lattices
section Transport
variable (E : Type) [Field E] [NumberField E]
open NumberField.mixedEmbedding NumberField.InfinitePlace
noncomputable def act (u : (𝓞 E)ˣ) (x : InfinitePlace E → Fin 1 → Fin 1 → ℂ) :
    InfinitePlace E → Fin 1 → Fin 1 → ℂ := fun w => w.embedding ((u : 𝓞 E) : E) • x w
noncomputable def toMixed (x : InfinitePlace E → Fin 1 → Fin 1 → ℂ) : mixedSpace E :=
  (0, fun w => x w.1 0 0)
variable {E}
end Transport
end GlobalTheory.NormOneVol


