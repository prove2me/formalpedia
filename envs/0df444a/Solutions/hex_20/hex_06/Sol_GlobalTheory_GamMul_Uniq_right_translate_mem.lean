-- Prove2me | solution 1 for GlobalTheory.GamMul.Uniq.right_translate_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:52:58.456218+00:00
-- url     : https://prove2.me/submissions/fb7ee62d-57df-41b7-81be-82ac4119ce3d

import Definitions.hex_bd.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCuspSpaceBot
import Definitions.hex_05.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantIntegralUnipotentCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix MeasureTheory
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Whittaker GlobalTheory.LocLanglands GlobalTheory.GamMul DiscreteGroups.sglob.LConv
open GlobalTheory GlobalTheory.GamMul GlobalTheory.GamMul.Uniq
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
namespace GlobalTheory.GamMul.Uniq
theorem _root_.solution {N B : Subgroup G} {T : Set (G → ℂ)}
    (hT : ∀ F, F ∈ T ↔ (∀ u ∈ N, ∀ g, F (u * g) = F g) ∧ IsLocallyConstant F ∧
      ∃ C : Set G, IsCompact C ∧ C ⊆ B ∧ ∀ g, F g ≠ 0 → ∃ u ∈ N, ∃ c ∈ C, g = u * c)
    {F : G → ℂ} (hF : F ∈ T) {x : G} (hx : x ∈ B) : (fun g => F (g * x)) ∈ T := by
  rw [hT] at hF ⊢
  obtain ⟨hN, hL, C, hC, hCB, hs⟩ := hF
  refine ⟨fun u hu g => by rw [mul_assoc]; exact hN u hu _, hL.comp_continuous (continuous_mul_right x),
    (fun c => c * x⁻¹) '' C, hC.image (continuous_mul_right _), ?_, fun g hg => ?_⟩
  · rintro _ ⟨c, hc, rfl⟩; exact B.mul_mem (hCB hc) (B.inv_mem hx)
  · obtain ⟨u, hu, c, hc, e⟩ := hs _ hg
    refine ⟨u, hu, c * x⁻¹, ⟨c, hc, rfl⟩, ?_⟩
    calc g = g * x * x⁻¹ := by group
      _ = u * c * x⁻¹ := by rw [e]
      _ = u * (c * x⁻¹) := by group
end GlobalTheory.GamMul.Uniq
