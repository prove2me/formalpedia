-- Prove2me | solution 1 for GlobalTheory.RatVecDomain.exists_fundamentalDomain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:56:19.033551+00:00
-- url     : https://prove2.me/submissions/d7955e14-af1e-4a7a-8178-44b1414990bb

import Mathlib
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_bb.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRatPairIff
import Definitions.hex_6b.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRatVecIff
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_fc.hex_79.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsNhdsZeroPrincipalEqZero
import Definitions.hex_e3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MeanSquareAddFundamentalDomainOfCocompact
import Definitions.hex_64.hex_02.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIsFundamentalDomainAndQuotMeasureEq
import Definitions.hex_4b.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFundDomainRationalPointsAdeleTupleFinitePo
import Theorems.hex_ee.hex_cb.Thm_GlobalTheory_RatVecDomain_discrete_ratVec
import Theorems.hex_7e.hex_95.Thm_GlobalTheory_RatVecDomain_exists_compact_cover_ratVec
import Theorems.hex_cf.hex_93.Thm_GlobalTheory_AdelicUnitaryTop_locallyCompact_adele
import Theorems.hex_67.hex_7f.Thm_GlobalTheory_AdelicUnitaryTop_secondCountable_adele
import Theorems.hex_be.hex_6e.Thm_GlobalTheory_AdelicUnitaryTop_t2Space_adeleRing_numberField
import Theorems.hex_c1.hex_55.Thm_GlobalTheory_measure_addFundamentalDomain_lt_top_of_cocompact
import Theorems.hex_fe.hex_54.Thm_GlobalTheory_exists_isFundamentalDomain_subgroup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField MeasureTheory
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix Formalism.IndefR.Datum
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RatVecDomain
namespace GlobalTheory.RatVecDomain
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ] (μ : @Measure (κ → AF F) (borel _)), @Measure.IsAddHaarMeasure _ _ _ (borel _) μ →
    ∃ 𝓕₁ : Set (κ → AF F), @IsAddFundamentalDomain (GlobalTheory.ThetaParseval.ratVec F κ) _ _ _ (borel _) 𝓕₁ μ ∧ μ 𝓕₁ ≠ 0 ∧ μ 𝓕₁ ≠ ⊤ := by
  intro F _ _ κ _ μ hμ
  haveI := GlobalTheory.AdelicUnitaryTop.locallyCompact_adele F
  haveI := GlobalTheory.AdelicUnitaryTop.secondCountable_adele F
  haveI := GlobalTheory.AdelicUnitaryTop.t2Space_adeleRing_numberField F
  letI : MeasurableSpace (κ → AdeleRing (𝓞 F) F) := borel _
  haveI : BorelSpace (κ → AdeleRing (𝓞 F) F) := ⟨rfl⟩
  haveI := discrete_ratVec F κ
  haveI : Countable (GlobalTheory.ThetaParseval.ratVec F κ) :=
    TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  obtain ⟨K, hK, hcov⟩ := exists_compact_cover_ratVec F κ
  have hDom : ∃ D : Set (κ → AF F), MeasurableSet D ∧
      (∀ x : κ → AF F, ∃! g : (GlobalTheory.ThetaParseval.ratVec F κ), g +ᵥ x ∈ D) := by
    let Γ : Subgroup (Multiplicative (κ → AF F)) := (GlobalTheory.ThetaParseval.ratVec F κ).toSubgroup
    letI : MeasurableSpace (Multiplicative (κ → AF F)) := (inferInstance : MeasurableSpace (κ → AF F))
    letI : BorelSpace (Multiplicative (κ → AF F)) := (inferInstance : BorelSpace (κ → AF F))
    letI : SecondCountableTopology (Multiplicative (κ → AF F)) :=
      (inferInstance : SecondCountableTopology (κ → AF F))
    letI : DiscreteTopology Γ := (inferInstance : DiscreteTopology (GlobalTheory.ThetaParseval.ratVec F κ))
    obtain ⟨D, hDm, hu, -⟩ := GlobalTheory.exists_isFundamentalDomain_subgroup Γ
    exact ⟨D, hDm, fun x => hu (Multiplicative.ofAdd x)⟩
  obtain ⟨D, hDm, hu⟩ := hDom
  have hD (ν : @Measure (κ → AF F) (borel _)) :
      @IsAddFundamentalDomain (GlobalTheory.ThetaParseval.ratVec F κ) (κ → AF F) _ _ (borel _) D ν :=
    IsAddFundamentalDomain.mk' hDm.nullMeasurableSet hu
  exact ⟨D, hD μ, (hD μ).measure_ne_zero (NeZero.ne μ),
    (GlobalTheory.measure_addFundamentalDomain_lt_top_of_cocompact _ hK hcov μ (hD μ)).ne⟩
end GlobalTheory.RatVecDomain
