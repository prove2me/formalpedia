-- Prove2me | Definitions.hex_60.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameLeviNormalizesRadicalProperties
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameLeviNormalizesRadicalProperties
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-08T04:19:47.453275+00:00
-- url     : https://prove2.me/theorems/60417ead-ab86-57e1-954b-d6e5f27c9cc4
-- title:
--   Witt Frame Levi Normalizes Radical Properties
-- statement:
--   Definitions and structural lemmas for Witt Frame Levi Normalizes Radical Properties, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittFrameLeviNormalizesRadicalProperties.lean

import Mathlib
import Definitions.hex_90.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ScalesBy
import Definitions.hex_60.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviNormalizesUnipotentRadicalBis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.ResLine GlobalTheory.ResidueEisenstein
open GlobalTheory.Doubling (absE)
open Formalism.UG (cT)
open Matrix
noncomputable section
namespace GlobalTheory.ResidueEisenstein.FrameLeviFacts
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
end GlobalTheory.ResidueEisenstein.FrameLeviFacts
namespace GlobalTheory.ResidueEisenstein
end GlobalTheory.ResidueEisenstein
end


