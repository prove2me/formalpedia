-- Prove2me | Definitions.hex_a6.hex_16.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PropZ
-- name    : Development_AutomorphicSpectrum_Statements_GeometryStatements_PropZ
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T09:01:12.786578+00:00
-- url     : https://prove2.me/theorems/a6163785-26cb-57d3-a833-307a526def7c
-- title:
--   Prop Z
-- statement:
--   Definitions and structural lemmas for Prop Z, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Statements/GeometryStatements/PropZ.lean

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Flat
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
def PropZ : Prop :=
  ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X)
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra O Ω]
    (s : X ⟶ Spec (CommRingCat.of O)) [IsProper s] (ϖ : O), Irreducible ϖ →
    Function.Injective (algebraMap O Ω) → ξ ≫ s = Spec.map (CommRingCat.ofHom (algebraMap O Ω)) →
    IsCptGen ξ → NormalCpt ξ → _root_.IsConnected (zeroSet ξ (algebraMap O Ω ϖ)) →
    ∀ (L : Lat ξ Ω) (σ : Ω), L.IsVB 1 ⊤ → TrivMod L (algebraMap O Ω ϖ) →
      (∀ p ∈ genFibre O ξ, L.IsGenAt p σ) →
      ∃ (M : ℕ) (a : ℤ), 0 < M ∧ ∀ p : Cpt ξ, OrderAt L σ (algebraMap O Ω ϖ) M a p
end GlobalTheory.CompanionTheory.Ar.Flat


