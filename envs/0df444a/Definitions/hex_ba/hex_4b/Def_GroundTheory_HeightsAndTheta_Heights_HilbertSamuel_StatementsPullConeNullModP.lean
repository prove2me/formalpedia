-- Prove2me | Definitions.hex_ba.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullConeNullModP
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullConeNullModP
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T09:12:20.229446+00:00
-- url     : https://prove2.me/theorems/ba4beded-3555-58e0-8afe-6ade26effbe0
-- title:
--   Statements Pull Cone Null Mod P
-- statement:
--   Definitions and structural lemmas for Statements Pull Cone Null Mod P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsPullConeNullModP.lean

import Mathlib
import Definitions.hex_3f.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreNormBadPrimesFinite
import Definitions.hex_a8.hex_3a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullConeNull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MvPolynomial
noncomputable section
def coneNullIdealZ {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
    (y : (Σ k, ι k) → Ω) {D : ℕ} (L : Fin (D + 1) → MRing ι) : Ideal (MRing ι) :=
  Ideal.span ((mCoordIdeal y : Set (MRing ι)) ∪ Set.range L)
def PullConeNullModP.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω]
    (y : (Σ k, ι k) → Ω) (D : ℕ) (L : Fin (D + 1) → MRing ι),
    (∀ z ∈ mcPts (mCoordIdeal y), ∃ j, eval z (map (Int.castRingHom ℂ) (L j)) ≠ 0) →
    ∀ (p : ℕ) (hp : p.Prime), ¬ HasCommonZeroModP y L p hp →
      ∃ N M : ℕ, ¬ p ∣ M ∧ ∀ c : ∀ k, ι k,
        (M : MRing ι) * (∏ k, (X ⟨k, c k⟩ : MRing ι)) ^ N ∈ coneNullIdealZ y L
section Inhabitants
open ProjLine
end Inhabitants
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


