-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SaGen.Supp.supp_le_of_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:21:08.17345+00:00
-- url     : https://prove2.me/submissions/e0af2ab6-0e7f-4995-916c-f86a90d49b29

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_2c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlaneStrongApproxProduct
import Definitions.hex_4b.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpecialUnitarySupportProduct
import Theorems.hex_d2.hex_89.Thm_GlobalTheory_CompanionTheory_SaGen_Supp_idem_empty
import Theorems.hex_7f.hex_79.Thm_GlobalTheory_CompanionTheory_SaGen_Supp_supp_le_of_disjoint
import Theorems.hex_c9.hex_06.Thm_GlobalTheory_CompanionTheory_SaGen_Supp_supp_zero_le
import Theorems.hex_c3.hex_5e.Thm_GlobalTheory_Published_StrongApprox_exists_isPlacesIdem
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.Supp
open GlobalTheory.CompanionTheory.Sa2Prod
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
namespace GlobalTheory.CompanionTheory.SaGen.Supp
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E) (N : Subgroup (HA (AF F) σ J))
    {T₁ : Finset (InfinitePlace F)} {T₂ : Finset (HeightOneSpectrum (𝓞 F))} {δ : AF F},
    IsPlacesIdem T₁ T₂ δ → (∀ w ∈ T₁, ∀ e : AF F, IsPlacesIdem {w} ∅ e → SUSupp σ J e ⊆ N) →
    (∀ v ∈ T₂, ∀ e : AF F, IsPlacesIdem ∅ {v} e → SUSupp σ J e ⊆ N) → SUSupp σ J δ ⊆ N := by
  intro F E _ _ _ _ _ σ M J N T₁ T₂ δ hδ h₁ h₂
  classical
  have base : ∀ (S : Finset (HeightOneSpectrum (𝓞 F))), (∀ v ∈ S, ∀ e : AF F, IsPlacesIdem ∅ {v} e → SUSupp σ J e ⊆ N) →
      ∀ d : AF F, IsPlacesIdem ∅ S d → SUSupp σ J d ⊆ N := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _ d hd
      rw [idem_empty hd]
      exact supp_zero_le σ J N
    | insert v s hv ih =>
      intro hS d hd
      obtain ⟨e, he⟩ := StrongApprox.exists_isPlacesIdem (F := F) ∅ {v}
      obtain ⟨d', hd'⟩ := StrongApprox.exists_isPlacesIdem (F := F) ∅ s
      refine supp_le_of_disjoint σ J N he hd' (Finset.disjoint_empty_left _)
        (Finset.disjoint_singleton_left.2 hv) ?_ (hS v (Finset.mem_insert_self v s) e he)
        (ih (fun u hu => hS u (Finset.mem_insert_of_mem hu)) d' hd')
      rwa [Finset.empty_union, ← Finset.insert_eq]
  have main : ∀ (S : Finset (InfinitePlace F)), (∀ w ∈ S, ∀ e : AF F, IsPlacesIdem {w} ∅ e → SUSupp σ J e ⊆ N) →
      ∀ d : AF F, IsPlacesIdem S T₂ d → SUSupp σ J d ⊆ N := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _ d hd
      exact base T₂ h₂ d hd
    | insert w s hw ih =>
      intro hS d hd
      obtain ⟨e, he⟩ := StrongApprox.exists_isPlacesIdem (F := F) {w} ∅
      obtain ⟨d', hd'⟩ := StrongApprox.exists_isPlacesIdem (F := F) s T₂
      refine supp_le_of_disjoint σ J N he hd' (Finset.disjoint_singleton_left.2 hw)
        (Finset.disjoint_empty_left _) ?_ (hS w (Finset.mem_insert_self w s) e he)
        (ih (fun u hu => hS u (Finset.mem_insert_of_mem hu)) d' hd')
      rwa [Finset.empty_union, ← Finset.insert_eq]
  exact main T₁ h₁ δ hδ
end GlobalTheory.CompanionTheory.SaGen.Supp
