-- Prove2me | Definitions.hex_c6.hex_2e.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_PSectionBoundedCountable
-- name    : GroundTheory_PowerSubgroups_CountableNeighbourhoods_PSectionBoundedCountable
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T01:38:30.593962+00:00
-- url     : https://prove2.me/theorems/c62e73f3-ce7c-43eb-b6ae-34d1905f343b
-- title:
--   PSection Bounded Countable
-- statement:
--   Definitions and structural lemmas for PSection Bounded Countable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PowerSubgroups/CountableNeighbourhoods/PSectionBoundedCountable.lean

import Mathlib
import Definitions.hex_da.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_IsIntersectionFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.Variant₂.N1
noncomputable def coeffNorm {K : Type} {ι : K → Type} (G : ReciprocityTheory.ChartRestriction.G.Geo.MRing ι) : ℝ :=
  ∑ m ∈ MvPolynomial.support G, ‖(Int.castRingHom ℂ) (MvPolynomial.coeff m G)‖
end GroundTheory.Variant₂.N1


