-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.FormNormSumIdentities.rootSet_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:24:15.49688+00:00
-- url     : https://prove2.me/submissions/0d270b73-9377-43d8-bd75-40b774edd92f

import Definitions.hex_1f.hex_52.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PtSizePtG
import Definitions.hex_4d.hex_7b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PtSizeToStd
import Definitions.hex_6f.hex_1c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormSumLeOfForm
import Definitions.hex_49.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermRateSplit
import Definitions.hex_e6.hex_c3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbGermRateLowBOfParts
import Theorems.hex_35.hex_1a.Thm_Formalism_FourierDecayAlt_P_FormNormSumIdentities_fs_eq
import Theorems.hex_91.hex_9b.Thm_Formalism_FourierDecayAlt_P_FormNormSumIdentities_fs_one_ne
import Theorems.hex_74.hex_d6.Thm_Formalism_FourierDecayAlt_P_FormNormSumIdentities_mem_rootSet4
import Theorems.hex_25.hex_e0.Thm_Formalism_FourierDecayAlt_P_GermFibreKernels_roots_std
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.FormNormSumIdentities
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory NumberField
open scoped ComplexConjugate InnerProductSpace
noncomputable section
open Classical
namespace Formalism.FourierDecayAlt.P.FormNormSumIdentities
theorem _root_.solution (r : ℕ) {g : ℝ} (hg : 0 < g) (b s : ℕ) (hs : 2 ≤ s) (t c : ℂ) :
    G.rootSet s ((-1) ^ (s + 1) * (GermFibreKernels.fs r g (b + (s - 1)) 1 c * GermFibreKernels.fs r g b (s - 1) t ^ (s - 1))) =
      (G.rootSet s (c * t ^ (s - 1))).image (fun z => GermFibreKernels.fs r g b s z) := by
  have hs0 : s ≠ 0 := by omega
  ext w
  rw [mem_rootSet4 hs0, Finset.mem_image]
  constructor
  · intro hw
    refine ⟨w / GermFibreKernels.fs r g b s 1, ?_, ?_⟩
    · rw [mem_rootSet4 hs0]
      have e : GermFibreKernels.fs r g b s (w / GermFibreKernels.fs r g b s 1) = w := by
        rw [fs_eq]; field_simp [fs_one_ne r hg b s]
      have := (GermFibreKernels.roots_std r g hg b s hs t c (w / GermFibreKernels.fs r g b s 1)).1
      rw [e] at this
      exact this hw
    · rw [fs_eq]; field_simp [fs_one_ne r hg b s]
  · rintro ⟨z, hz, rfl⟩
    rw [mem_rootSet4 hs0] at hz
    exact (GermFibreKernels.roots_std r g hg b s hs t c z).2 hz
end Formalism.FourierDecayAlt.P.FormNormSumIdentities
