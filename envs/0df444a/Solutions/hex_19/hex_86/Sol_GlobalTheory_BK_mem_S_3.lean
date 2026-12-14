-- Prove2me | solution 3 for GlobalTheory.BK.mem_S
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T07:10:29.242364+00:00
-- url     : https://prove2.me/submissions/5426d206-0886-481a-91fb-88197b0a0fb4

import Mathlib
import Definitions.hex_32.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormPowLeNormFactorial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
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
theorem solution {e : ℕ} {f : K⟦X⟧} : f ∈ S O K e ↔ (∀ n, ‖coeff n f‖ * wS K e n ≤ 1) ∧
    Tendsto (fun n => ‖coeff n f‖ * wS K e n) atTop (𝓝 0) := by
  try intros
  first | exact Iff.rfl | tauto | simp | simp_all | (constructor <;> intro h <;> simp_all)
