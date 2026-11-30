-- Prove2me | Definitions.hex_c4.hex_14.Def_Formalism_PolynomialDimension_MultinomialDepth_LemmaS
-- name    : Formalism_PolynomialDimension_MultinomialDepth_LemmaS
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-22T23:02:16.684686+00:00
-- url     : https://prove2.me/theorems/c41401b2-d441-4934-a861-afe2285dc667
-- title:
--   Lemma S
-- statement:
--   Definitions and structural lemmas for Lemma S, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PolynomialDimension/MultinomialDepth/LemmaS.lean

import Mathlib
import Definitions.hex_a1.hex_e9.Def_Formalism_PolynomialDimension_DigitClassSize
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module
namespace Formalism.CountingSumsFrames
namespace GoodRankMultinomialDepth
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
def GR {A B : Type} [AddCommGroup A] [Module O A] [AddCommGroup B] [Module O B]
    (ι : Type) (π : O) (f : A →ₗ[O] B) (D : ℕ) : Prop :=
  ∃ (u : (ι → O) →ₗ[O] A) (v : B →ₗ[O] (ι → O)), v ∘ₗ f ∘ₗ u = (π ^ D) • LinearMap.id
end GoodRankMultinomialDepth
end Formalism.CountingSumsFrames


