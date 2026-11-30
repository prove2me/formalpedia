-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.Asm.continuous_blkAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:14:18.039473+00:00
-- url     : https://prove2.me/submissions/f6719620-e3d3-4d50-a937-152c46884c9c

import Definitions.hex_e6.hex_ed.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_StepForm
import Definitions.hex_6b.hex_2e.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnipotentBounds_UnipBLeDerUnipOne
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir GlobalTheory.LocGL
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.Asm
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
omit [ValuativeRel k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.Form.Asm
theorem _root_.solution [IsTopologicalRing k] (n N : ℕ) (h : n ≤ N) : Continuous (blkAt k n N h) := by
  have h1 : Continuous (blkGL k n (N - n)) := by
    refine Continuous.units_map _ ?_
    show Continuous fun A : Matrix (Fin n) (Fin n) k => reindex finSumFinEquiv finSumFinEquiv (fromBlocks A 0 0 1)
    fun_prop
  have h2 : Continuous (glCongr k (Nat.add_sub_cancel' h)) := by
    refine Continuous.units_map _ ?_
    show Continuous fun A : Matrix (Fin (n + (N - n))) (Fin (n + (N - n))) k =>
      reindex (finCongr (Nat.add_sub_cancel' h)) (finCongr (Nat.add_sub_cancel' h)) A
    fun_prop
  exact h2.comp h1
end PositivityTheory.RgUd.Form.Asm
