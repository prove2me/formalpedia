-- Prove2me | Definitions.hex_73.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StListProductMass
-- name    : GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StListProductMass
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T08:30:29.014892+00:00
-- url     : https://prove2.me/theorems/736e03c8-729d-5341-893a-3ea757f6baa0
-- title:
--   St List Product Mass
-- statement:
--   Definitions and structural lemmas for St List Product Mass, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/StListProductMass.lean

import Mathlib
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot mInt)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (RegChartData)
def ListProductMass.Statement : Prop :=
  ∀ {D : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] (A : FinHolAtlas D X)
    (R : RegChartData A) (Om : KaehlerForm A) (C₁ : ℝ) (th : Fin D → LocPot X)
    (u : Fin D → X → ℝ), (∀ i, IsSmoothPotForm A R.Yo R.r Om C₁ (th i) (u i)) →
      mInt A (fun i => potForm (th i) (u i)) (fun _ => 1) ≤ Om.vol
section Inhabitants
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (projLineChartData)
end Inhabitants
end GroundTheory.Heights₂.Heights.AnalyticLimit


