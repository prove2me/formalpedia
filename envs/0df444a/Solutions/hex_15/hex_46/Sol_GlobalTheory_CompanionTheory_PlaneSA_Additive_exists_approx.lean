-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PlaneSA.Additive.exists_approx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:33:20.728534+00:00
-- url     : https://prove2.me/submissions/b63410b3-9167-4c90-9c2a-d80ab8ce06e3

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_0d.hex_81.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDense
import Definitions.hex_76.hex_fb.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsSupported
import Definitions.hex_e2.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeakApproximationIntegral
import Theorems.hex_0b.hex_d9.Thm_GlobalTheory_CompanionTheory_PlaneSA_Additive_exists_approx_core
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology NumberField.mixedEmbedding
open scoped NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.Additive
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.PlaneSA.Additive
theorem _root_.solution : ∀ {F : Type} [Field F] [NumberField F] (s : Pl F) (T : Finset (Pl F)), s ∉ T →
    ∀ O : (u : Pl F) → Set (Kp u), (∀ u ∈ T, IsOpen (O u) ∧ (O u).Nonempty) →
    ∃ t : F, (∀ u ∈ T, algebraMap F (Kp u) t ∈ O u) ∧
      ∀ v : HeightOneSpectrum (𝓞 F), (Sum.inr v : Pl F) ∉ T → (Sum.inr v : Pl F) ≠ s →
        algebraMap F (Kp (Sum.inr v : Pl F)) t ∈ Ov v := by
  intro F _ _ s T hs O hO
  classical
  have hc : ∀ u : Pl F, ∃ c : Kp u, u ∈ T → c ∈ O u := fun u => by
    by_cases h : u ∈ T
    · obtain ⟨c, hc⟩ := (hO u h).2
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose c hc using hc
  obtain ⟨t, ht₁, ht₂, ht₃⟩ := exists_approx_core s T.toLeft T.toRight
    (fun w hw h => hs (h ▸ Finset.mem_toLeft.1 hw)) (fun v hv h => hs (h ▸ Finset.mem_toRight.1 hv))
    (fun w => c (Sum.inl w)) (fun w => O (Sum.inl w))
    (fun w hw => (hO _ (Finset.mem_toLeft.1 hw)).1.mem_nhds (hc _ (Finset.mem_toLeft.1 hw)))
    (fun v => c (Sum.inr v)) (fun v => O (Sum.inr v))
    (fun v hv => ⟨(hO _ (Finset.mem_toRight.1 hv)).1, hc _ (Finset.mem_toRight.1 hv)⟩)
  refine ⟨t, fun u hu => ?_, fun v hvT hvs => ht₃ v (fun h => hvT (Finset.mem_toRight.1 h)) hvs⟩
  cases u with
  | inl w => exact ht₁ w (Finset.mem_toLeft.2 hu)
  | inr v => exact ht₂ v (Finset.mem_toRight.2 hu)
end GlobalTheory.CompanionTheory.PlaneSA.Additive
