-- Prove2me | solution 1 for GlobalTheory.ZH.MinorTest.pos_of_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:37:52.606214+00:00
-- url     : https://prove2.me/submissions/084a290c-ba8c-46a6-a19b-76db40bb72bd

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_72.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAdaptedBasisTestLattice
import Definitions.hex_5e.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MaximalMinorsDualThetaTestLatticeBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open GlobalTheory GlobalTheory.ZH
open GlobalTheory.ZH.MinorTest
namespace GlobalTheory.ZH.MinorTest
theorem _root_.solution {X : Type} [AddCommGroup X] [Module.Free ℤ X] (q : QuadraticMap ℤ X ℝ)
    (h : Filter.Tendsto q Filter.cofinite Filter.atTop) {x : X} (hx0 : x ≠ 0) : 0 < q x := by
  by_contra hx
  push_neg at hx
  have hfin : {v | ¬ (0 : ℝ) < q v}.Finite := Filter.eventually_cofinite.1 (h.eventually_gt_atTop 0)
  have hinj : Function.Injective fun n : ℕ => ((n : ℤ) + 1) • x := by
    intro a b hab
    have := smul_left_injective ℤ hx0 hab
    omega
  refine Set.infinite_of_injective_forall_mem hinj (fun n => ?_) hfin
  simp only [Set.mem_setOf_eq, not_lt, QuadraticMap.map_smul, zsmul_eq_mul]
  refine mul_nonpos_of_nonneg_of_nonpos ?_ hx
  positivity
end GlobalTheory.ZH.MinorTest
