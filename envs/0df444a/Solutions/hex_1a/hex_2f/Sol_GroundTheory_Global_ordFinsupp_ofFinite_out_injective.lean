-- Prove2me | solution 1 for GroundTheory.Global.ordFinsupp_ofFinite_out_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:20:08.335452+00:00
-- url     : https://prove2.me/submissions/9c340ebb-28f9-4120-9d61-3d664e48b0a7

import Mathlib
import Definitions.hex_5c.hex_f4.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasureCosets
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter MeasureTheory
open scoped NumberField.AdeleRing ENNReal NNReal nonZeroDivisors
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup WithZero
namespace GroundTheory.Global
theorem _root_.solution :
    Function.Injective fun c : (FiniteAdeleRing (𝓞 K) K)ˣ ⧸ finiteIntegralUnits K ↦
      ordFinsupp K (ofFinite c.out) := by
  intro c d h
  rw [← QuotientGroup.out_eq' c, ← QuotientGroup.out_eq' d, QuotientGroup.eq]
  change ofFinite (c.out⁻¹ * d.out) ∈ standardOpenSubgroup K
  rw [mem_standardOpenSubgroup_iff_ord]
  intro v
  have := congrArg (fun f ↦ f v) h
  change ord v (ofFinite c.out) = ord v (ofFinite d.out) at this
  rw [map_mul, map_inv, ord_mul, ord_inv, this]
  omega
end GroundTheory.Global
