-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.map_contractLeft
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:51:00.290245+00:00
-- url     : https://prove2.me/submissions/c6ceb8d1-b2cb-4597-a128-adb32d70be7b

import Definitions.hex_d2.hex_c7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_IsPhysSet
import Definitions.hex_ab.hex_ca.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AdMatConjTranspose

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ} {ε : Fin n → Bool}
namespace ReciprocityTheory.ChartRestriction.DS.TRGap
theorem _root_.solution {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (f : M →ₗ[ℂ] N) (d : Module.Dual ℂ N) (x : ExteriorAlgebra ℂ M) :
    ExteriorAlgebra.map f (CliffordAlgebra.contractLeft (d ∘ₗ f) x) =
      CliffordAlgebra.contractLeft d (ExteriorAlgebra.map f x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | ι_mul x m hx =>
    rw [CliffordAlgebra.contractLeft_ι_mul, map_sub, map_smul, map_mul, hx, map_mul,
      ExteriorAlgebra.map_apply_ι, CliffordAlgebra.contractLeft_ι_mul, LinearMap.comp_apply]
end ReciprocityTheory.ChartRestriction.DS.TRGap
