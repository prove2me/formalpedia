-- Prove2me | solution 2 for GroundTheory.LocalField.quotient_mk_sum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:46:17.953961+00:00
-- url     : https://prove2.me/submissions/d55da8eb-3ebc-4c1e-a2b8-895e7d57ad32

import Mathlib
import Definitions.hex_54.hex_47.Def_GroundTheory_LocalFields_CompleteTrivial
import Definitions.hex_58.hex_60.Def_GroundTheory_LocalFields_NormalLattice
import Definitions.hex_00.hex_56.Def_GroundTheory_LocalFields_CompleteTrivialLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel Finset
variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [ValuativeRel L] [ValuativeExtension K L]
  [FiniteDimensional K L]
theorem solution {N : AddSubgroup L} {ι : Type*} [Fintype ι] (g : ι → L) :
    ∑ i, (g i : L ⧸ N) = ((∑ i, g i : L) : L ⧸ N) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
