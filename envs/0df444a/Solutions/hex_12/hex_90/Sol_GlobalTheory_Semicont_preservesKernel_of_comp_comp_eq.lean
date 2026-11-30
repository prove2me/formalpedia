-- Prove2me | solution 1 for GlobalTheory.Semicont.preservesKernel_of_comp_comp_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:54:03.424281+00:00
-- url     : https://prove2.me/submissions/79d3a421-1e03-4653-bbcb-e3c56b16fec9

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_4c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsBasisMapOfLiftBaseChangeSurjective
import Definitions.hex_db.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsFiniteProjectiveComplexQuasiIso
import Definitions.hex_dc.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ProjectiveOfIsLocallyConstantFinrankFiber

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct Module Function Filter Topology
open GlobalTheory
open GlobalTheory.Semicont
open CategoryTheory Limits
variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  (F : C ⥤ D) [F.Additive]
namespace GlobalTheory.Semicont
theorem _root_.solution {X Y : C} (g : X ⟶ Y) [HasKernel g] (s : Y ⟶ X)
    (hs : g ≫ s ≫ g = g) : PreservesLimit (parallelPair g 0) F := by
  let r : X ⟶ kernel g := kernel.lift g (𝟙 X - g ≫ s) (by simp [Preadditive.sub_comp, hs])
  have h1 : r ≫ kernel.ι g = 𝟙 X - g ≫ s := kernel.lift_ι _ _ _
  have h2 : kernel.ι g ≫ r = 𝟙 _ := by
    rw [← cancel_mono (kernel.ι g)]
    simp [h1, Preadditive.comp_sub]
  have : Mono (F.map (kernel.ι g)) :=
    (SplitMono.mk (f := F.map (kernel.ι g)) (F.map r) (by rw [← F.map_comp, h2, F.map_id])).mono
  refine preservesLimit_of_preserves_limit_cone (kernelIsKernel g)
    ((isLimitMapConeForkEquiv' F (kernel.condition g)).symm (KernelFork.IsLimit.ofι' _
      (by rw [← F.map_comp, kernel.condition, F.map_zero]) fun k hk => ⟨k ≫ F.map r, ?_⟩))
  rw [Category.assoc, ← F.map_comp, h1, F.map_sub, F.map_id, F.map_comp, Preadditive.comp_sub,
    reassoc_of% hk, zero_comp, sub_zero, Category.comp_id]
end GlobalTheory.Semicont
