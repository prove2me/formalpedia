-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.SaGen.propGen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:09:50.085861+00:00
-- url     : https://prove2.me/submissions/56cb316c-498f-4b28-9789-0ae981bbeb17

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_a1.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlacesIdempotentMulAbsorbStatement
import Definitions.hex_e9.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpecialUnitarySupportProductStatement
import Definitions.hex_f7.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactSpecialUnitarySupportStatement
import Definitions.hex_a4.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DenseDiagonalTwoPlacesStatement
import Definitions.hex_12.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DenseVectorPairTwoPlacesStatement
import Definitions.hex_cd.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryProductReflectionsStatement
import Definitions.hex_36.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReflectionsGenerateSubgroupStatement
import Definitions.hex_f2.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrthogonalBasisBaseChangeStatement
import Definitions.hex_5c.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsContinuousLocalLiftStatement
import Definitions.hex_8e.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLiftSpecialSupportStatement
import Definitions.hex_5b.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpecialSupportOfLocalLiftStatement
import Definitions.hex_7b.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsotropicPlaneOpenNearStatement
import Definitions.hex_e1.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryLiftDetOneAdelicApproxStatement
import Definitions.hex_a2.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryQuadraticPairPerturbNearbyStatement
import Definitions.hex_2c.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryLiftDetOneApproxPairStatement
import Definitions.hex_1e.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorInvolutionInvolutiveStatement
import Definitions.hex_69.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorFieldOrSplitIdempotentStatement
import Definitions.hex_cf.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormOneGeneratedOfFieldStatement
import Definitions.hex_a0.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormOneGeneratedOfSplitIdempotentStatement
import Definitions.hex_54.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsotropicOfSplitIdempotentStatement
import Definitions.hex_9c.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AnisotropicUnitaryGroupCompactStatement
import Definitions.hex_ba.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetOneUnitaryClosedStatement
import Definitions.hex_47.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlaneStrongApproxGenerator
import Theorems.hex_4c.hex_c9.Thm_GlobalTheory_CompanionTheory_SaGen_idem_mul_eq
import Theorems.hex_0c.hex_d6.Thm_GlobalTheory_CompanionTheory_SaGen_supp_le_of_single
import Theorems.hex_60.hex_6c.Thm_GlobalTheory_CompanionTheory_SaGen_dense_pair
import Theorems.hex_cc.hex_59.Thm_GlobalTheory_CompanionTheory_SaGen_supp_mono
import Theorems.hex_97.hex_ac.Thm_GlobalTheory_CompanionTheory_SaGen_local_mem
import Theorems.hex_53.hex_be.Thm_GlobalTheory_CompanionTheory_SaGen_idem_unique
import Theorems.hex_5f.hex_ad.Thm_GlobalTheory_CompanionTheory_SaGen_exists_iso_place
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_40.hex_b5.Thm_GlobalTheory_CompanionTheory_SaGen_Supp_supp_le_of_single
import Theorems.hex_d0.hex_2d.Thm_GlobalTheory_CompanionTheory_SaGen_exists_placeMap_fin
import Theorems.hex_c1.hex_50.Thm_GlobalTheory_CompanionTheory_SaGen_exists_placeMap_inf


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen
namespace GlobalTheory.CompanionTheory.SaGen
theorem _root_.solution : Sa2.PropGen := by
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
