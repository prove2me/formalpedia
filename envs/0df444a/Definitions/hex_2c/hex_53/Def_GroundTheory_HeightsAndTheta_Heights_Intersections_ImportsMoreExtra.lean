-- Prove2me | Definitions.hex_2c.hex_53.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ImportsMoreExtra
-- name    : GroundTheory_HeightsAndTheta_Heights_Intersections_ImportsMoreExtra
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T01:01:12.5538+00:00
-- url     : https://prove2.me/theorems/2c53fa81-a0d8-4a44-b886-d0809bd8515c
-- title:
--   Imports More Extra
-- statement:
--   Definitions and structural lemmas for Imports More Extra, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/ImportsMoreExtra.lean

import Mathlib
import Definitions.hex_d8.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ImportsTerLast
import Definitions.hex_55.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_LeOfHeightMapEqZero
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
def RegularityRelativeClosedPoint.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (P W : Ideal (MRing ι)),
    IsArithVar P 1 → IsMultiProjPrime W → P ≤ W → W ≠ P → IsClosedPt W
end
end GroundTheory.Heights₂.Heights.Inter


