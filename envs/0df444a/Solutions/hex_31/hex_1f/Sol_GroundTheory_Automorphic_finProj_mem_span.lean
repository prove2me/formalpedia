-- Prove2me | solution 1 for GroundTheory.Automorphic.finProj_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-25T01:01:51.253366+00:00
-- url     : https://prove2.me/submissions/7941f9a4-930d-484a-8a94-1dbf6dfa6367

import Mathlib
import Definitions.hex_99.hex_fd.Def_GroundTheory_AutomorphicForms_TraceNormComp
import Definitions.hex_b4.hex_fb.Def_GroundTheory_AutomorphicForms_TraceStrongLimit
import Theorems.hex_ef.hex_6e.Thm_GroundTheory_Automorphic_finProj_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open scoped InnerProductSpace ENNReal Topology
open ContinuousLinearMap InnerProductSpace Filter
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ι : Type*} [Fintype ι]
namespace GroundTheory.Automorphic
theorem _root_.solution (u : ι → H) (x : H) : finProj u x ∈ Submodule.span ℂ (Set.range u) := by
  rw [finProj_apply]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
end GroundTheory.Automorphic
