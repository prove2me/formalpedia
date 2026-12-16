-- Prove2me | solution 2 for GlobalTheory.ConeSmallUnfEis.unfold_translates
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T07:38:00.377305+00:00
-- url     : https://prove2.me/submissions/6b2d6225-639f-4a85-bf88-cf9ac087d87e

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_44.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatStab
import Definitions.hex_8e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaBasicPropertiesStatement
import Definitions.hex_21.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzOrbitDecayStatement
import Definitions.hex_50.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinAtMinusRhoStatement
import Definitions.hex_1b.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftLeftInvariant
import Definitions.hex_ca.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureFundDomLtTop
import Definitions.hex_f3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureFundDomLtTopSmul
import Definitions.hex_4a.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConeRepresentatives
import Definitions.hex_9c.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinSeriesRationalInvariant
import Definitions.hex_76.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinSeriesMeasurable
import Definitions.hex_11.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizedDataIntegralIdentity
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.ConeSmallUnf
noncomputable section
open GlobalTheory GlobalTheory.ConeSmallUnfEis
open scoped Pointwise ENNReal
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G] {μ : Measure G} [μ.IsMulLeftInvariant]
theorem _root_.solution {T : Set G} [Countable T] {D : Set G} (hD : NullMeasurableSet D μ)
    (hd : Pairwise (Function.onFun (AEDisjoint μ) fun t : T => (fun g => t.1⁻¹ * g) ⁻¹' D)) {f : G → ℂ}
    (hf : AEStronglyMeasurable f μ) (hfin : ∑' t : T, ∫⁻ g in D, ‖f (t.1 * g)‖ₑ ∂μ ≠ ⊤) :
    IntegrableOn f (⋃ t : T, (fun g => t.1⁻¹ * g) ⁻¹' D) μ ∧
      ∫ g in ⋃ t : T, (fun g => t.1⁻¹ * g) ⁻¹' D, f g ∂μ = ∫ g in D, ∑' t : T, f (t.1 * g) ∂μ := by
  have hpres : ∀ t : T, MeasurePreserving (fun g => t.1 * g) μ μ := fun t => measurePreserving_mul_left μ t.1
  have hemb : ∀ t : T, MeasurableEmbedding (fun g => t.1 * g) := fun t => measurableEmbedding_mulLeft t.1
  have hpre : ∀ t : T, (fun g => t.1 * g) ⁻¹' ((fun g => t.1⁻¹ * g) ⁻¹' D) = D := fun t => by
    ext g; simp
  have hl : ∀ t : T, ∫⁻ g in (fun g => t.1⁻¹ * g) ⁻¹' D, ‖f g‖ₑ ∂μ = ∫⁻ g in D, ‖f (t.1 * g)‖ₑ ∂μ := fun t => by
    conv_rhs => rw [← hpre t]
    exact ((hpres t).setLIntegral_comp_preimage_emb (hemb t) (fun g => ‖f g‖ₑ) _).symm
  have hi : ∀ t : T, ∫ g in (fun g => t.1⁻¹ * g) ⁻¹' D, f g ∂μ = ∫ g in D, f (t.1 * g) ∂μ := fun t => by
    conv_rhs => rw [← hpre t]
    rw [(hpres t).setIntegral_preimage_emb (hemb t)]
  have hint : IntegrableOn f (⋃ t : T, (fun g => t.1⁻¹ * g) ⁻¹' D) μ := by
    refine ⟨hf.restrict, ?_⟩
    calc ∫⁻ g in ⋃ t : T, (fun g => t.1⁻¹ * g) ⁻¹' D, ‖f g‖ₑ ∂μ
        ≤ ∑' t : T, ∫⁻ g in (fun g => t.1⁻¹ * g) ⁻¹' D, ‖f g‖ₑ ∂μ := lintegral_iUnion_le _ _
      _ = ∑' t : T, ∫⁻ g in D, ‖f (t.1 * g)‖ₑ ∂μ := by simp_rw [hl]
      _ < ⊤ := lt_top_iff_ne_top.mpr hfin
  refine ⟨hint, ?_⟩
  have hnull : ∀ t : T, NullMeasurableSet ((fun g => t.1⁻¹ * g) ⁻¹' D) μ := fun t =>
    hD.preimage (measurePreserving_mul_left μ t.1⁻¹).quasiMeasurePreserving
  rw [integral_iUnion_ae hnull hd hint]
  simp_rw [hi]
  exact (integral_tsum (fun t => ((hf.comp_measurePreserving (hpres t)).restrict)) hfin).symm
