-- Prove2me | Definitions.hex_de.hex_87.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsClosedPtChartUnit
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsClosedPtChartUnit
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T13:33:10.281245+00:00
-- url     : https://prove2.me/theorems/de87b1f8-2920-5bd0-8d2d-b8510d8a31e3
-- title:
--   Statements Closed Pt Chart Unit
-- statement:
--   Definitions and structural lemmas for Statements Closed Pt Chart Unit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsClosedPtChartUnit.lean

import Mathlib
import Definitions.hex_d6.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenNear
import Definitions.hex_12.hex_36.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenSESStep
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
def ClosedPtChartUnit.Statement : Prop :=
  ∀ (S : Type) [CommRing S] (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)]
    (P : Ideal (MRingOver S ι)), IsClosedMultiPt P →
    ∀ I : ∀ k, Finset (ι k), (∀ k, (I k).Nonempty) → (∀ k, ∀ i ∈ I k, (X ⟨k, i⟩ : MRingOver S ι) ∉ P) →
    ∀ (f : MRingOver S ι) (a : K → ℕ), IsMultiHomog f a → f ∉ P →
      ∃ t ∈ KH.cellMon S I, ∃ (g : MRingOver S ι) (b : K → ℕ),
        IsMultiHomog t (a + b) ∧ IsMultiHomog g b ∧ t - g * f ∈ P
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


