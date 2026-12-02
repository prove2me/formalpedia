-- Prove2me | Definitions.hex_25.hex_7e.Def_Development_EtaleCohomology_TateTwists_EtaleCechConerveImageIsoCechNerveOfPreservesWide
-- name    : Development_EtaleCohomology_TateTwists_EtaleCechConerveImageIsoCechNerveOfPreservesWide
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-02T15:16:48.424156+00:00
-- url     : https://prove2.me/theorems/257e5547-3c58-5e0b-8e74-745229afff5c
-- title:
--   Etale Cech Conerve Image Iso Cech Nerve Of Preserves Wide
-- statement:
--   Definitions and structural lemmas for Etale Cech Conerve Image Iso Cech Nerve Of Preserves Wide, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleCechConerveImageIsoCechNerveOfPreservesWide.lean

import Definitions.hex_5b.hex_57.Def_Development_EtaleCohomology_TateTwists_HypercoverCechComparison
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC
def LateralTheory.EtaleFoundations.EtaleCechConerveImageIsoCechNerveOfPreservesWidePushouts : Prop :=
  ∀ (T : Type 1) [Category.{0} T] [HasFiniteWidePushouts T] (Ψ : T ⥤ PShᵒᵖ),
    (∀ n : ℕ, PreservesColimitsOfShape (WidePushoutShape (Fin (n + 1))) Ψ) → ∀ (U V : T) (g : U ⟶ V),
    ∃ e : ((Arrow.mk g).cechConerve ⋙ Ψ).leftOp ≅ (Arrow.mk (Ψ.map g).unop).cechNerve,
      lev Ψ (coAug g) = e.hom ≫ (Arrow.mk (Ψ.map g).unop).augmentedCechNerve.hom
def LateralTheory.EtaleFoundations.CechQuasiIsoOfLocallySurjective : Prop :=
  ∀ (R : Type) [CommRing R] (P Q : PSh) (f : P ⟶ Q), Presheaf.IsLocallySurjective Scheme.etaleTopology.{0} f →
    QuasiIso ((chains R).map (Arrow.mk f).augmentedCechNerve.hom)


