-- Prove2me | Definitions.hex_b4.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ImportsTerSide
-- name    : GroundTheory_HeightsAndTheta_Heights_Intersections_ImportsTerSide
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T00:48:57.36164+00:00
-- url     : https://prove2.me/theorems/b44b4330-a097-457b-8ea3-5640c28409aa
-- title:
--   Imports Ter Side
-- statement:
--   Definitions and structural lemmas for Imports Ter Side, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/ImportsTerSide.lean

import Mathlib
import Definitions.hex_1f.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_LocRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
def regularityLocalCardinality_holds.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (P : Ideal (MRing ι))
    (s : MRing ι) (a : K → ℕ) (W : Ideal (MRing ι)) (b : Fin 0 → K → ℤ) (y : FractionRing (MRing ι ⧸ P)),
    IsArithVar P 1 → IsMultiHomog s a → s ∉ P → W ∈ divSupp P s → y ∈ locRing P W → y ≠ 0 →
    ((Module.length (locRing P W) (locRing P W ⧸ locIdeal P W y)).toNat : ℝ) *
        ((geoNum 0 W b : ℝ) * Real.log (charOf W)) =
      Real.log (Nat.card (locRing P W ⧸ locIdeal P W y))
end
end GroundTheory.Heights₂.Heights.Inter


