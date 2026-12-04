-- Prove2me | solution 1 for GlobalTheory.DiscreteSum.EnoughCompact.multIn_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:15:29.712214+00:00
-- url     : https://prove2.me/submissions/8b734bca-fa92-464b-9840-e3ff0cd2c66c

import Mathlib
import Definitions.hex_4a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_InnerEqZeroOfNotUEquiv
import Definitions.hex_31.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsCompactOperatorOfIsHilbertSchmidt
import Theorems.hex_6d.hex_a1.Thm_GlobalTheory_DiscreteSum_adjoint_mem_homIn
import Theorems.hex_9e.hex_8b.Thm_GlobalTheory_DiscreteSum_EnoughCompact_exists_finiteDimensional
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint
import Theorems.hex_0d.hex_2f.Thm_Formalism_L2_Host_IsDelta_unitary
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_f7.hex_d4.Thm_GlobalTheory_AutMult_Contains_of_injective
import Theorems.hex_de.hex_16.Thm_GlobalTheory_AutMult_multIn_lt_aleph0_iff
import Theorems.hex_5d.hex_19.Thm_GlobalTheory_SmGL_IsSubquotient_of_injective
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.AutMult Filter ContinuousLinearMap Module.End
open scoped InnerProductSpace Topology
open GlobalTheory GlobalTheory.DiscreteSum
variable {G K H : Type} [Group G] [TopologicalSpace G] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ρ : G →* (K →L[ℂ] K)} {π : G →* (H →L[ℂ] H)} {W : Submodule ℂ K}
namespace GlobalTheory.DiscreteSum
namespace EnoughCompact
theorem _root_.solution (hρ : IsUnitaryRep ρ) (h : EnoughCompact ρ) (hπ : IsIrrUnitary π) :
    multIn π ρ ⊤ < Cardinal.aleph0 := by
  rw [multIn_lt_aleph0_iff]
  by_cases h0 : homIn π ρ ⊤ = ⊥
  · rw [h0]; infer_instance
  have := hπ.complete
  obtain ⟨T, hT, hT0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  have hc := (isCopy_range hπ hρ hT hT0).isIrredSubrep hπ.irred
  obtain ⟨E, hE, hS, hWE⟩ := h.exists_finiteDimensional hρ hc.1 hc.2.1
  obtain ⟨_, ⟨⟨u, rfl⟩, hu⟩, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWE
  have hv : adjoint T (T u) ≠ 0 := fun e => hu0 (by
    rw [← inner_self_eq_zero (𝕜 := ℂ)]
    exact (adjoint_inner_right T u (T u)).symm.trans ((congrArg _ e).trans (inner_zero_right _)))
  let L : homIn π ρ ⊤ →ₗ[ℂ] E :=
    { toFun := fun S => ⟨S.1 (adjoint T (T u)), hS (S.1 ∘L adjoint T) (mem_homIn_top.2 fun g x => by
        rw [comp_apply, (adjoint_mem_homIn hπ.unitary hρ hT).2, S.2.2, comp_apply]) _ hu⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine Module.Finite.of_injective L ((injective_iff_map_eq_zero L).2 fun S e => Subtype.ext (ContinuousLinearMap.ext fun x => norm_eq_zero.1 ?_))
  have h1 := norm_apply_eq hπ hρ S.2 (adjoint T (T u))
  rw [show S.1 (adjoint T (T u)) = 0 from congrArg Subtype.val e, norm_zero, eq_comm, mul_eq_zero] at h1
  rw [norm_apply_eq hπ hρ S.2 x, h1.resolve_right (norm_ne_zero_iff.2 hv), zero_mul]
end EnoughCompact
end GlobalTheory.DiscreteSum
