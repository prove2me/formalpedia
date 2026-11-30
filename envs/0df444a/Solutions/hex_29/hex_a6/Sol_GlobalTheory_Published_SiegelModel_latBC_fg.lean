-- Prove2me | solution 1 for GlobalTheory.Published.SiegelModel.latBC_fg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:33:05.732047+00:00
-- url     : https://prove2.me/submissions/d968b5b3-6293-4a4f-bad6-f012e28d503d

import Mathlib
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_80.hex_94.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_InhabSt
import Definitions.hex_9a.hex_40.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountSt
import Definitions.hex_87.hex_08.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ConjInvIff_a2aa89bece1d147f
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul



set_option autoImplicit false
open NumberField ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.LieHt
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.SiegelModel
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
namespace GlobalTheory.Published.SiegelModel
theorem _root_.solution (K' : Type) [Field K'] [NumberField K'] [Algebra K K'] {L : Submodule (𝓞 K) (Fin m → K)} (hL : L.FG) :
    (latBC K' L).FG := by
  obtain ⟨s, rfl⟩ := hL
  let f : (Fin m → K) → (Fin m → K') := fun v i => algebraMap K K' (v i)
  refine ⟨(s.finite_toSet.image f).toFinset, ?_⟩
  rw [Set.Finite.coe_toFinset]
  refine le_antisymm (Submodule.span_mono (Set.image_mono Submodule.subset_span)) ?_
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨v, hv, rfl⟩
  change f v ∈ Submodule.span (𝓞 K') (f '' s)
  induction hv using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => have : f 0 = 0 := by ext i; simp [f]
            rw [this]; exact zero_mem _
  | add x y _ _ hx hy =>
      have : f (x + y) = f x + f y := by ext i; simp [f]
      rw [this]; exact add_mem hx hy
  | smul a x _ hx =>
      have : f (a • x) = (algebraMap (𝓞 K) (𝓞 K') a) • f x := by
        ext i
        simp only [f, Pi.smul_apply, Algebra.smul_def, map_mul]
        rfl
      rw [this]; exact Submodule.smul_mem _ _ hx
end GlobalTheory.Published.SiegelModel
