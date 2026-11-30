-- Prove2me | Definitions.hex_01.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OneLeHtE
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_OneLeHtE
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T13:33:55.618049+00:00
-- url     : https://prove2.me/theorems/01fb8dd6-de40-5231-8173-348ec4ee4c1e
-- title:
--   One Le Ht E
-- statement:
--   Definitions and structural lemmas for One Le Ht E, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/OneLeHtE.lean

import Mathlib
import Definitions.hex_4a.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyNormFinLeOne
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.RatCount
open NumberField GlobalTheory.AdelicU Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain
open scoped TensorProduct
open scoped NNReal
variable (F : Type) [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
open Classical in

def htE (x : E) : ℝ≥0 :=
  (∏ w : InfinitePlace F, max 1 (Finset.univ.sup fun τ : EmbOver E w => ‖τ.1 x‖₊)) *
    ∏ᶠ v : HeightOneSpectrum (𝓞 F), max 1 (absFin F v ((1 : Fv F v) ⊗ₜ[F] x))
end GlobalTheory.RatCount


