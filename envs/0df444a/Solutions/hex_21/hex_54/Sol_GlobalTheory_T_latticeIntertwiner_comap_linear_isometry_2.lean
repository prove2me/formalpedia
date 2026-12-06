-- Prove2me | solution 2 for GlobalTheory.T.latticeIntertwiner_comap_linear_isometry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T23:25:21.410292+00:00
-- url     : https://prove2.me/submissions/c559a0fc-9aa3-4d67-8fbe-67f488f17fdc

import Mathlib
import Definitions.hex_3a.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeIntertwinerComapLinearIsometry
import Mathlib
import Definitions.hex_42.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkLat
import Definitions.hex_0c.hex_05.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementAlg
import Definitions.hex_0e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeIntertwinerComapLinearIsometryStatement
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_8c.hex_53.Thm_GlobalTheory_inter_comap_isom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.BaseVacuum
open Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (V W : Type) [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] (H : Sesq V) (H' : Sesq W) (Φ : V ≃ₗ[ℂ] W), (∀ x y, H x y = H' (Φ x) (Φ y)) → IsHerm H' → ∀ (Λ₁ Λ₂ : AddSubgroup W) (α : W → ℂ) (F : W → ℂ), IsSemiChar H' Λ₂ α → F ∈ fixedBy H' α Λ₁ → relIdx Λ₁ Λ₂ ≠ 0 → ∀ z, inter H (fun v => α (Φ v)) (Λ₁.comap (Φ : V →ₗ[ℂ] W).toAddMonoidHom) (Λ₂.comap (Φ : V →ₗ[ℂ] W).toAddMonoidHom) (fun v => F (Φ v)) z = inter H' α Λ₁ Λ₂ F (Φ z) := by
  first | exact @GlobalTheory.inter_comap_isom | exact GlobalTheory.inter_comap_isom | (intros; apply GlobalTheory.inter_comap_isom <;> assumption)
end _root_.GlobalTheory.T
