-- Prove2me | solution 1 for GlobalTheory.T.plane_strong_approx_generator
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:07:42.134887+00:00
-- url     : https://prove2.me/submissions/a0131a2d-9798-44b5-9f62-96efbd9c4729

import Mathlib
import Definitions.hex_47.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlaneStrongApproxGenerator
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_3c.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlaneStrongApproxGeneratorStatement
import Theorems.hex_60.hex_6c.Thm_GlobalTheory_CompanionTheory_SaGen_dense_pair
import Theorems.hex_5f.hex_ad.Thm_GlobalTheory_CompanionTheory_SaGen_exists_iso_place
import Theorems.hex_d0.hex_2d.Thm_GlobalTheory_CompanionTheory_SaGen_exists_placeMap_fin
import Theorems.hex_c1.hex_50.Thm_GlobalTheory_CompanionTheory_SaGen_exists_placeMap_inf
import Theorems.hex_4c.hex_c9.Thm_GlobalTheory_CompanionTheory_SaGen_idem_mul_eq
import Theorems.hex_53.hex_be.Thm_GlobalTheory_CompanionTheory_SaGen_idem_unique
import Theorems.hex_97.hex_ac.Thm_GlobalTheory_CompanionTheory_SaGen_local_mem
import Theorems.hex_0c.hex_d6.Thm_GlobalTheory_CompanionTheory_SaGen_supp_le_of_single
import Theorems.hex_cc.hex_59.Thm_GlobalTheory_CompanionTheory_SaGen_supp_mono
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
namespace GlobalTheory.CompanionTheory.SaGen
theorem propGen : Sa2.PropGen := by
  intro F E _ _ _ _ _ σ hCM M J hM hJ S₁ S₂ ε hε hnc N hN hSN hP T₁ T₂ δ hδ
  obtain ⟨K₂, i1, i2, i3, P₂, B₁, B₂, hB1, hB2, hB, hiso⟩ := exists_iso_place σ hCM hM J hJ hε hnc
  have hεe : ε * P₂.inj 1 = P₂.inj 1 := idem_mul_eq hB hε hB1 hB2
  have step : ∀ (A₁ : Finset (InfinitePlace F)) (A₂ : Finset (HeightOneSpectrum (𝓞 F))) (e : AF F),
      IsPlacesIdem A₁ A₂ e → (A₁ ⊆ S₁ ∧ A₂ ⊆ S₂ ∨ Disjoint A₁ B₁ ∧ Disjoint A₂ B₂) →
      ∀ (K : Type) (_ : NontriviallyNormedField K) (_ : ProperSpace K) (_ : Algebra F K) (P : PlaceMap F K),
        IsPlacesIdem A₁ A₂ (P.inj 1) → SUSupp σ J e ⊆ N := by
    intro A₁ A₂ e he hc K _ _ _ P hPi
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (supp_mono σ J (idem_mul_eq he hε h1 h2)).trans hSN
    · rw [idem_unique he hPi]
      exact local_mem σ hCM hM J hJ ε N hN P P₂ hPi
        (fun u₀ u₁ hnd hc' => hP u₀ u₁ hnd hc' _ _ _ hPi) (dense_pair P P₂ hPi hB h1 h2) hεe hiso
  refine supp_le_of_single σ J N hδ (fun w _ e he => ?_) (fun v _ e he => ?_)
  · obtain ⟨K, n1, n2, n3, P, hPi⟩ := exists_placeMap_inf w
    refine step {w} ∅ e he ?_ K n1 n2 n3 P hPi
    by_cases hw : w ∈ S₁
    · exact Or.inl ⟨Finset.singleton_subset_iff.2 hw, Finset.empty_subset _⟩
    · exact Or.inr ⟨Finset.disjoint_singleton_left.2 (fun h => hw (hB1 h)), Finset.disjoint_empty_left _⟩
  · obtain ⟨K, n1, n2, n3, P, hPi⟩ := exists_placeMap_fin v
    refine step ∅ {v} e he ?_ K n1 n2 n3 P hPi
    by_cases hv : v ∈ S₂
    · exact Or.inl ⟨Finset.empty_subset _, Finset.singleton_subset_iff.2 hv⟩
    · exact Or.inr ⟨Finset.disjoint_empty_left _, Finset.disjoint_singleton_left.2 (fun h => hv (hB2 h))⟩
end GlobalTheory.CompanionTheory.SaGen
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2
open scoped TensorProduct
set_option maxHeartbeats 1000000
theorem solution : Sa2.PropGen := by
  first | exact @GlobalTheory.CompanionTheory.SaGen.propGen | exact GlobalTheory.CompanionTheory.SaGen.propGen | (intros; apply GlobalTheory.CompanionTheory.SaGen.propGen <;> assumption)
