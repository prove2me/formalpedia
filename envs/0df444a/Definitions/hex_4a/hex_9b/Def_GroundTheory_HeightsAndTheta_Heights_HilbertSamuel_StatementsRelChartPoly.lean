-- Prove2me | Definitions.hex_4a.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRelChartPoly
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRelChartPoly
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T13:22:19.045069+00:00
-- url     : https://prove2.me/theorems/4a9b492c-ddba-53ab-a3c8-b73c20470ad9
-- title:
--   Statements Rel Chart Poly
-- statement:
--   Definitions and structural lemmas for Statements Rel Chart Poly, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsRelChartPoly.lean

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
def RelChartPoly.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] (R : Subalgebra ℤ Ω)
    (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k),
    ∀ σ ∈ Algebra.adjoin R (Set.range fun p : Σ k, ι k => y p / y ⟨p.1, c p.1⟩),
      ∃ N : ℕ, σ * (∏ k, y ⟨k, c k⟩) ^ N ∈ relSecM R y (fun _ => N)
section Inhabitants
open ProjLine
end Inhabitants
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


