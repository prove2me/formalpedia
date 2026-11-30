-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.lowering_word_span_operator_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:30:17.825567+00:00
-- url     : https://prove2.me/submissions/6a3690ab-8fd7-4374-8026-9fb3eda52abe

import Definitions.hex_43.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_NontrivialIsotypicWeightZeroKilled
import Definitions.hex_6b.hex_34.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_LoweringWordWeightOrNMinus
import Theorems.hex_7e.hex_ae.Thm_Formalism_MainNotions_G_GLWeightTheory_mem_weightSpace_iff_diag_eigen
import Theorems.hex_ac.hex_b2.Thm_Formalism_MainNotions_G_GLWeightTheory_lowering_word_span_lowering_stable
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution {E : GLOps n K V} (hE : IsGLRep E) {mu : Fin n → ℤ} {v : V} (hv : IsHWV E mu v)
    {u : Module.End K V} (hu : u ∈ loweringWordMonoid E) : ∀ c d, E c d (u v) ∈ loweringWordSpan E v := by
  have hmem : ∀ w ∈ loweringWordMonoid E, w v ∈ loweringWordSpan E v := fun w hw => Submodule.subset_span ⟨w, hw, rfl⟩
  have main : ∀ w ∈ loweringWordMonoid E, (∀ c d, E c d (w v) ∈ loweringWordSpan E v) →
      ∀ c d, E c d (u (w v)) ∈ loweringWordSpan E v := by
    have hu' : u ∈ Submonoid.closure {F | ∃ a b : Fin n, b < a ∧ F = E a b} := hu
    clear hu
    induction hu' using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨a, b, hab, rfl⟩ := hx
      intro w hw hwY c d
      have h := LinearMap.congr_fun (hE.1 c d a b) (w v)
      rw [LinearMap.sub_apply, LinearMap.sub_apply] at h
      have h2 := sub_eq_iff_eq_add.mp h
      rw [show E c d (E a b (w v)) = (E c d * E a b) (w v) from rfl, h2]
      refine add_mem (sub_mem ?_ ?_) (lowering_word_span_lowering_stable hab _ (hwY c d))
      · split_ifs
        · exact hwY c b
        · rw [LinearMap.zero_apply]; exact zero_mem _
      · split_ifs
        · exact hwY a d
        · rw [LinearMap.zero_apply]; exact zero_mem _
    | one => intro w hw hwY c d; exact hwY c d
    | mul x z _ hz ihx ihz =>
      intro w hw hwY c d
      exact ihx (z * w) (mul_mem hz hw) (ihz w hw hwY) c d
  have base : ∀ c d, E c d ((1 : Module.End K V) v) ∈ loweringWordSpan E v := by
    intro c d
    show E c d v ∈ _
    rcases lt_trichotomy c d with h | rfl | h
    · rw [hv.2.2 c d h]; exact zero_mem _
    · rw [(mem_weightSpace_iff_diag_eigen.mp hv.2.1) c]
      exact Submodule.smul_mem _ _ (hmem 1 (one_mem _))
    · exact hmem (E c d) (Submonoid.subset_closure ⟨c, d, h, rfl⟩)
  intro c d
  exact main 1 (one_mem _) base c d
end Formalism.MainNotions.G.GLWeightTheory
