-- Prove2me | Definitions.hex_1a.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalLFactorProductBounded
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalLFactorProductBounded
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T11:01:22.671174+00:00
-- url     : https://prove2.me/theorems/1a0eb748-a63a-5fda-8df3-79c417583037
-- title:
--   Local LFactor Product Bounded
-- statement:
--   Definitions and structural lemmas for Local LFactor Product Bounded, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalLFactorProductBounded.lean

import Mathlib
import Definitions.hex_40.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormEulerPolySubOneLe
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
namespace GlobalTheory.ZetaPartial
open Formalism.L2.Host (aboveF)
variable {E : Type} [Field E] [NumberField E]
def invSq (w : HeightOneSpectrum (𝓞 E)) : ℝ := ((Ideal.absNorm w.asIdeal : ℕ) : ℝ) ^ (-(2 : ℝ))
end GlobalTheory.ZetaPartial


