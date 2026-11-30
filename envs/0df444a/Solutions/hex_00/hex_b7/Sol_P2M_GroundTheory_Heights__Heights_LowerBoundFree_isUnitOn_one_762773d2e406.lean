-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_isUnitOn_one_762773d2e406
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-24T00:35:38.408227+00:00
-- url     : https://prove2.me/submissions/05ca3f88-7d69-45e3-b8f8-74e1187a251a

import Mathlib
import Definitions.hex_b2.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals_MemMCoordIdealOfAevalEqZero
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
theorem _root_.solution (y : (Σ k, ι k) → Ω) (c : (k : K) → ι k) (f : Ω) : IsUnitOn y c f 1 :=
  ⟨one_ne_zero, ⟨0, by simpa using one_mem _⟩, ⟨0, by simpa using one_mem _⟩⟩
end GroundTheory.Heights₂.Heights.LowerBoundFree
