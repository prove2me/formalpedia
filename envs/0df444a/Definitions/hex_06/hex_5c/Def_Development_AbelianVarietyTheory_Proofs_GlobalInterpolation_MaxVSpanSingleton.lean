-- Prove2me | Definitions.hex_06.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MaxVSpanSingleton
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MaxVSpanSingleton
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T10:48:00.252677+00:00
-- url     : https://prove2.me/theorems/065ca9eb-be4f-52c2-9605-8b56212dc2d3
-- title:
--   Max VSpan Singleton
-- statement:
--   Definitions and structural lemmas for Max VSpan Singleton, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MaxVSpanSingleton.lean

import Mathlib
import Definitions.hex_96.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_CharacterValuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
namespace GlobalTheory.CharVal
open Formalism.HermitianLatticesTheory Formalism.L2.Col
variable {E : Type} [Field E] [NumberField E]
def detLat [StarRing E] {n : ℕ} (N : Submodule (𝓞 E) (Sp E n)) : Submodule (𝓞 E) E :=
  Submodule.span (𝓞 E) {x | ∃ A : Matrix (Fin n) (Fin n) E, (∀ v ∈ stdLat E n, A.mulVec v ∈ N) ∧ x = A.det}
def MaxV (P : HeightOneSpectrum (𝓞 E)) (I : Submodule (𝓞 E) E) (γ : WithZero (Multiplicative ℤ)) : Prop :=
  (∀ a ∈ I, P.valuation E a ≤ γ) ∧ ∃ a ∈ I, P.valuation E a = γ
variable {P : HeightOneSpectrum (𝓞 E)} {I J : Submodule (𝓞 E) E} {γ δ : WithZero (Multiplicative ℤ)}
end GlobalTheory.CharVal


