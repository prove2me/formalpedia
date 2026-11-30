-- Prove2me | Definitions.hex_46.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsProjFullRankDense
-- name    : GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsProjFullRankDense
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-25T12:52:49.567848+00:00
-- url     : https://prove2.me/theorems/460738ca-7a61-5904-b7de-663ffe44f44f
-- title:
--   Statements Proj Full Rank Dense
-- statement:
--   Definitions and structural lemmas for Statements Proj Full Rank Dense, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/StatementsProjFullRankDense.lean

import Mathlib
import Definitions.hex_41.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsProjRegular
import Definitions.hex_a2.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_DivPushResSideInhabitants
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
namespace GroundTheory.Heights₂.Heights.Targets
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.AnForm.M
def projFullRank {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {P J : Ideal (MRing ι)}
    {n : ℕ} (R : AnLogRes P J (n + 1)) {V : Set R.X} (BV : FinHolAtlas n V) : Set V :=
  {x | ∃ p : (k : K) → ι k, (∀ k, R.lift x.1 x.1 ⟨k, p k⟩ ≠ 0) ∧ ∃ j, x ∈ (BV.chart j).source ∧
    Module.finrank ℂ (LinearMap.range (fderiv ℂ
      (fun y => ReciprocityTheory.ChartRestriction.G.Geo.affCoord p (R.lift x.1 ((BV.chart j).symm y).1)) (BV.chart j x) :
        (Fin n → ℂ) →ₗ[ℂ] ((Σ k, ι k) → ℂ))) = n}
def ProjFullRankDense.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (P J : Ideal (MRing ι)) (n : ℕ)
    (R : AnLogRes P J (n + 1)) (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ))
    (V : Set R.X) (BV : FinHolAtlas n V),
    HoloMap BV R.A Subtype.val → IsClosed V → (∀ x ∈ V, Ψ (segre (R.lift x x)) ≠ 0) →
    ∀ x ∈ projFullRank R BV, x ∈ interior (closure (projRegular R Ψ BV))
end GroundTheory.Heights₂.Heights.Targets


