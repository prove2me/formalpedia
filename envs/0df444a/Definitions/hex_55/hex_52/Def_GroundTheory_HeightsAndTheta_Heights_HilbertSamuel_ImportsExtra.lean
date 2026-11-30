-- Prove2me | Definitions.hex_55.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ImportsExtra
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ImportsExtra
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T05:06:29.988276+00:00
-- url     : https://prove2.me/theorems/55526438-b876-4964-b04a-734e636fbfa6
-- title:
--   Imports Extra
-- statement:
--   Definitions and structural lemmas for Imports Extra, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ImportsExtra.lean

import Mathlib
import Definitions.hex_61.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_GeneratedModOfSubsingleton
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
def GenerationOfH1GenAmple.Statement : Prop :=
  ∀ (S : Type) [CommRing S] (K : Type) [Fintype K] [LinearOrder K] (ι : K → Type)
    [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)] (V : Ideal (MRingOver S ι)) (N : K → ℤ),
    IsMultiHomogIdeal V → H1GenAmple S V N →
    ∀ e : K → ℤ, ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c → KH.GeneratedV S V (e + c • N)
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


