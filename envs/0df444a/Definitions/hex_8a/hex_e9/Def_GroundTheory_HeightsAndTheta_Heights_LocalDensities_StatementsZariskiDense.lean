-- Prove2me | Definitions.hex_8a.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_StatementsZariskiDense
-- name    : GroundTheory_HeightsAndTheta_Heights_LocalDensities_StatementsZariskiDense
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T00:29:13.359684+00:00
-- url     : https://prove2.me/theorems/8ae945f9-f45a-4b03-890a-0e97113ae5f8
-- title:
--   Statements Zariski Dense
-- statement:
--   Definitions and structural lemmas for Statements Zariski Dense, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/LocalDensities/StatementsZariskiDense.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.FourB
def ZariskiDense.Hyp (A : Type*) [CommRing A] [Algebra ℂ A] (g : A) : Prop :=
  Algebra.FiniteType ℂ A ∧ IsDomain A ∧ g ≠ 0
def ZariskiDense.Statement : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra ℂ A] (g : A), ZariskiDense.Hyp A g →
    ∀ (x : A →ₐ[ℂ] ℂ) (s : Finset A) (ε : ℝ), 0 < ε →
      ∃ y : A →ₐ[ℂ] ℂ, (∀ a ∈ s, ‖y a - x a‖ < ε) ∧ y g ≠ 0
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.FourB


