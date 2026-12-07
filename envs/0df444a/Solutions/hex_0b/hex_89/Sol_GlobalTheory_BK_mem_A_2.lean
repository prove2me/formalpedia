-- Prove2me | solution 2 for GlobalTheory.BK.mem_A
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:37:53.025414+00:00
-- url     : https://prove2.me/submissions/2c015116-db8d-44b0-9bea-63191432ad8a

import Mathlib
import Definitions.hex_32.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormPowLeNormFactorial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BK
open PowerSeries Filter Topology
variable (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K]
variable {O K}
theorem solution {f : K⟦X⟧} : f ∈ A O K ↔ ∀ n, ‖coeff n f‖ ≤ 1 := by 
  exact Iff.rfl
