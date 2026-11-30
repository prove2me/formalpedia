-- Prove2me | Definitions.hex_ab.hex_d7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRelSectionsLarge
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRelSectionsLarge
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T13:22:07.469068+00:00
-- url     : https://prove2.me/theorems/abd75d67-108e-5947-84e6-e5b0152155d5
-- title:
--   Statements Rel Sections Large
-- statement:
--   Definitions and structural lemmas for Statements Rel Sections Large, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsRelSectionsLarge.lean

import Mathlib
import Definitions.hex_6a.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRelSecM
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
def RelSectionsLarge.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω]
    (R : Subalgebra ℤ Ω), IsNoetherianRing R → ∀ y : (Σ k, ι k) → Ω, (∀ k, ∃ i, y ⟨k, i⟩ ≠ 0) →
      ∃ n₁ : ℕ, ∀ b : K → ℕ, (∀ k, n₁ ≤ b k) → relChartLat R y (fun k => (b k : ℤ)) 1 ≤ relSecM R y b
section Inhabitants
open ProjLine
end Inhabitants
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


