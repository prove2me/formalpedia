-- Prove2me | solution 1 for GlobalTheory.SWQ.Model.exists_isCov1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T22:22:10.411026+00:00
-- url     : https://prove2.me/submissions/b282c60d-797d-4780-a3b2-0c3df9b285da

import Mathlib
import Definitions.hex_9a.hex_98.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DecayZero
import Definitions.hex_18.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFibreFamilyHermitianLengthInfiniteAdeles
import Definitions.hex_0c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueSelfDualMeasuresFinitePlace
import Definitions.hex_07.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueSelfDualHaarMeasureInfiniteAdeles
import Definitions.hex_1a.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNontrivialAdeleCharTrivialOnTotallyReal
import Definitions.hex_0a.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalComponentsNontrivialAdelicCharacter
import Definitions.hex_e3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MeanSquareAddFundamentalDomainOfCocompact
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_fc.hex_79.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsNhdsZeroPrincipalEqZero
import Definitions.hex_9f.hex_c0.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_NullOfFiniteCurve
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_10.hex_95.Thm_GlobalTheory_AdeleCocompact_exists_compact_adele
import Theorems.hex_3a.hex_c1.Thm_GlobalTheory_AdeleDiscrete_exists_nhds_zero_principal_eq_zero
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_e6.hex_e3.Thm_GlobalTheory_meanSquare_addFundamentalDomain_of_cocompact
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SWQ GlobalTheory.SWQ.Model
open scoped TensorProduct NNReal ENNReal Pointwise
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx GlobalTheory.SWQ
variable {F : Type} [Field F] [NumberField F] {N : ℕ}
namespace GlobalTheory.SWQ.Model
theorem _root_.solution : ∃ ν : Measure (AF F), IsCov1 ν := by
  let Γ := (algebraMap F (AF F)).range.toAddSubgroup
  haveI : DiscreteTopology Γ := by
    obtain ⟨U, hU, h0⟩ := GlobalTheory.AdeleDiscrete.exists_nhds_zero_principal_eq_zero F
    obtain ⟨V, hVU, hVo, hV0⟩ := mem_nhds_iff.1 hU
    refine discreteTopology_of_isOpen_singleton_zero ?_
    convert hVo.preimage (continuous_subtype_val (p := fun x => x ∈ Γ)) using 1
    ext ⟨_, x, rfl⟩
    constructor
    · intro h
      have h1 := congrArg Subtype.val (Set.mem_singleton_iff.1 h)
      have h2 : algebraMap F (AF F) x = 0 := h1
      show algebraMap F (AF F) x ∈ V
      rw [h2]; exact hV0
    · intro h
      have hx : x = 0 := h0 x (hVU h)
      subst hx
      exact Subtype.ext (map_zero _)
  obtain ⟨K, hK, h⟩ := GlobalTheory.AdeleCocompact.exists_compact_adele F
  obtain ⟨μ, D, hμ, hD, h1⟩ := (GlobalTheory.meanSquare_addFundamentalDomain_of_cocompact (AF F) Γ K hK fun x => by
    obtain ⟨y, hy⟩ := h x
    exact ⟨_, ⟨-y, rfl⟩, by rw [map_neg, neg_add_eq_sub]; exact hy⟩).1
  obtain ⟨t, hts, htm, hae⟩ := hD.nullMeasurableSet.exists_measurable_superset_ae_eq
  refine ⟨μ, hμ, t, htm, ⟨htm.nullMeasurableSet, ?_, fun g g' hg => ?_⟩, by rw [measure_congr hae, h1]⟩
  · exact hD.ae_covers.mono fun x ⟨g, hg⟩ => ⟨g, hts hg⟩
  · have e : ∀ g : Γ, (g +ᵥ t : Set (AF F)) =ᵐ[μ] (g +ᵥ D : Set (AF F)) := fun g =>
      Measure.QuasiMeasurePreserving.vadd_ae_eq_of_ae_eq g
        (measurePreserving_add_left μ _).quasiMeasurePreserving hae
    exact (hD.aedisjoint hg).congr (e g) (e g')
end GlobalTheory.SWQ.Model
