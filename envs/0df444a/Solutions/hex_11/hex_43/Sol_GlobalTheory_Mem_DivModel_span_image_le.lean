-- Prove2me | solution 1 for GlobalTheory.Mem.DivModel.span_image_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T14:07:44.080929+00:00
-- url     : https://prove2.me/submissions/56053857-2376-4d90-acc6-c79a6bf9ed86

import Mathlib
import Definitions.hex_0b.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NuInRange
import Definitions.hex_8c.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsDivStage

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.DivModel
open Formalism.BasicNotions NumberField IsDedekindDomain TensorProduct
variable {K : Type} [Field K] {V M ι : Type} [AddCommGroup V] [Module K V] [AddCommGroup M] [Module ℂ M]
namespace GlobalTheory.Mem.DivModel
theorem _root_.solution [Fintype ι] (σ : K →+* ℂ) (e : V →ₛₗ[σ] M) (b : Module.Basis ι K V) (x : V) :
    e x ∈ Submodule.span ℂ (Set.range (fun a => e (b a))) := by
  rw [← b.sum_repr x, map_sum]
  refine Submodule.sum_mem _ (fun i _ => ?_)
  rw [LinearMap.map_smulₛₗ]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
end GlobalTheory.Mem.DivModel
