-- Prove2me | solution 2 for GroundTheory.Global.Artin.extendByZero_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:28:00.040687+00:00
-- url     : https://prove2.me/submissions/565f3fe4-a689-4e5b-9cb9-35e9d78f12f2

import Mathlib
import Definitions.hex_1e.hex_06.Def_GroundTheory_LocalFields_BrauerInductionInduced
import Definitions.hex_53.hex_31.Def_GroundTheory_TateCohomology_DoubleCosetSum
import Definitions.hex_4d.hex_99.Def_GroundTheory_GlobalFields_Artin_Mackey
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open scoped Pointwise
open GroundTheory GroundTheory.Global GroundTheory.Global.Artin
open GroundTheory.LocalField
variable {G : Type*} [Group G]
theorem solution (H : Subgroup G) (f : H → ℂ) {g : G} (hg : g ∈ H) :
    extendByZero H f g = f ⟨g, hg⟩ := by 
  simp [extendByZero, hg]
