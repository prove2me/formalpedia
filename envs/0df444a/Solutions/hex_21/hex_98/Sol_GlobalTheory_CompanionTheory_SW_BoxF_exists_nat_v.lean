-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.BoxF.exists_nat_v
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:51:51.188952+00:00
-- url     : https://prove2.me/submissions/01372507-ae92-47c2-b02a-77f38003ed50

import Mathlib
import Definitions.hex_3a.hex_c5.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_HypJ
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_af.hex_09.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicTupleLocalGlobalProperties
import Definitions.hex_ef.hex_df.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ContDiffOnChartGlobalWhittakerCoefficient
import Definitions.hex_fe.hex_56.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TotallyRealContinuousEmbeddingInfiniteAdeles
import Definitions.hex_36.hex_c6.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicBoxesCompactExhaust
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_ed.hex_41.Thm_Formalism_UG_P_levelaf_int_mem_v


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.BoxF
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.SW.BoxF
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) (a : Fv F v) :
    ∃ N : ℕ, 0 < N ∧ (N : Fv F v) * a ∈ v.adicCompletionIntegers F := by
  obtain ⟨β, hβ, h⟩ := HeightOneSpectrum.adicCompletion.mul_nonZeroDivisor_mem_adicCompletionIntegers v a
  have hb0 : β ≠ 0 := nonZeroDivisors.ne_zero hβ
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {β}))
  refine ⟨Ideal.absNorm (Ideal.span {β}), Nat.pos_of_ne_zero ?_, ?_⟩
  · intro h0
    rw [Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot] at h0
    exact hb0 h0
  · have e : ((Ideal.absNorm (Ideal.span {β}) : ℕ) : Fv F v) =
        algebraMap (𝓞 F) (Fv F v) c * algebraMap (𝓞 F) (Fv F v) β := by
      rw [← map_mul, hc, map_natCast]
    rw [e, mul_assoc, mul_comm (algebraMap (𝓞 F) (Fv F v) β) a]
    exact mul_mem (Formalism.UG.P.levelaf_int_mem_v v c) h
end GlobalTheory.CompanionTheory.SW.BoxF
