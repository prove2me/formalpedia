-- Prove2me | Definitions.hex_24.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IndexRangeMatrix
-- name    : Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IndexRangeMatrix
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T04:50:43.987322+00:00
-- url     : https://prove2.me/theorems/24aa7d43-0ade-5f5a-94d1-8b8b96f3a6e3
-- title:
--   Index Range Matrix
-- statement:
--   Definitions and structural lemmas for Index Range Matrix, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/IndexRangeMatrix.lean

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PlaceInt
namespace GlobalTheory.LatticeIndex
section Idx
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
def incl (E : Type) [Field E] [NumberField E] (n : ℕ) : (Fin n → 𝓞 E) →ₗ[𝓞 E] (Fin n → E) :=
  (Algebra.linearMap (𝓞 E) E).compLeft (Fin n)
variable [IsCMField E]
end Idx
section Val
variable {R K Γ : Type} [CommRing R] [Field K] [Algebra R K] [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ)
def HasMax (I : Submodule R K) (x : Γ) : Prop := (∀ y ∈ I, w y ≤ x) ∧ ∃ y ∈ I, w y = x
variable {w}
end Val
section Det
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
variable [IsCMField E] {Λ : GenLat E n} {N ℓ : ℕ} (A : Adapt Λ N ℓ)
  {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (w : Valuation E Γ) (hw : ∀ r : 𝓞 E, w (algebraMap (𝓞 E) E r) ≤ 1)
include hw
end Det
end GlobalTheory.LatticeIndex


