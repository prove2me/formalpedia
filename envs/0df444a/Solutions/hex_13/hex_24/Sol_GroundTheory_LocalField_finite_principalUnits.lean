-- Prove2me | solution 1 for GroundTheory.LocalField.finite_principalUnits
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T17:13:47.521767+00:00
-- url     : https://prove2.me/submissions/13acdab9-5072-468a-9940-e029001e1335

import Mathlib
import Definitions.hex_34.hex_09.Def_GroundTheory_LocalFields_PadicLogLinear
import Definitions.hex_41.hex_30.Def_GroundTheory_LocalFields_Integers
import Definitions.hex_b9.hex_4f.Def_GroundTheory_LocalFields_PrincipalUnitsRank
import Theorems.hex_7d.hex_88.Thm_GroundTheory_LocalField_PadicRank_fg_ker_padicLogLinear
import Theorems.hex_8d.hex_3d.Thm_GroundTheory_LocalField_PadicRank_fg_range_padicLogLinear

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.LocalField
open ValuativeRel IsLocalRing Topology Filter
open scoped WithZero
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
open PadicRank
attribute [local instance] algebraK algebraInteger
namespace GroundTheory.LocalField
theorem _root_.solution (p : ℕ) [Fact p.Prime] [CharP 𝓀[K] p] [CharZero K] :
    Module.Finite ℤ_[p] (Additive (unitFiltrationUnits K 1)) := by
  refine ⟨?_⟩
  have h := Submodule.fg_of_fg_map_of_fg_inf_ker (padicLogLinear K p)
    (s := ⊤) (by rw [Submodule.map_top]; exact fg_range_padicLogLinear p)
    (by rw [top_inf_eq]; exact fg_ker_padicLogLinear p)
  exact h
end GroundTheory.LocalField
