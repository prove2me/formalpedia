-- Prove2me | solution 1 for GlobalTheory.ExtChar.exists_isCharFn_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T04:41:32.426544+00:00
-- url     : https://prove2.me/submissions/3fb4237f-a8ff-4a5f-8efa-08f803df75fb

import Mathlib
import Definitions.hex_5e.hex_58.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacterSUTrivialTwo
import Definitions.hex_77.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SquareIntegrableIffExtension
import Definitions.hex_9d.hex_11.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UjMatScalarMul
import Definitions.hex_35.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatCoordScalarMul
import Definitions.hex_aa.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetUnitScalarMul
import Definitions.hex_95.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AvgCharEqOfExt
import Definitions.hex_b6.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousAtDetRootOne
import Definitions.hex_10.hex_52.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AestronglyMeasurableExtChar
import Definitions.hex_28.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocallyIntegrableExtChar
import Definitions.hex_16.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocallyIntegrableSnd
import Definitions.hex_16.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsCharFnExt
import Theorems.hex_b7.hex_b1.Thm_Formalism_FrobeniusOrbits_Decomp_restrict_smul
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_ff.hex_1a.Thm_GlobalTheory_AdelicU_IsModerate_smul
import Theorems.hex_5a.hex_08.Thm_GlobalTheory_AdelicU_IsRestrictedProd_smul
import Theorems.hex_41.hex_50.Thm_GlobalTheory_CentreAvg_avg_mem_ccMat
import Theorems.hex_f2.hex_3c.Thm_GlobalTheory_ExtCharCont_continuousAt_extChar
import Theorems.hex_bf.hex_ce.Thm_GlobalTheory_ExtCharInt_integral_extChar
import Theorems.hex_db.hex_32.Thm_GlobalTheory_ExtChar_aestronglyMeasurable_extChar
import Theorems.hex_0b.hex_fe.Thm_GlobalTheory_ExtChar_avgChar_eq_of_ext
import Theorems.hex_5c.hex_df.Thm_GlobalTheory_ExtChar_extChar_scalarMul
import Theorems.hex_72.hex_39.Thm_GlobalTheory_ExtChar_locallyIntegrable_extChar
import Theorems.hex_77.hex_96.Thm_GlobalTheory_HCChar_isInducing_matCoord
import Theorems.hex_60.hex_67.Thm_GlobalTheory_OpTrace_IsHilbertSchmidt_smul
import Theorems.hex_8b.hex_4f.Thm_GlobalTheory_OpTrace_IsTraceClass_smul
import Theorems.hex_68.hex_12.Thm_GlobalTheory_Orb_HasOrbInt_smul
import Theorems.hex_da.hex_dc.Thm_GlobalTheory_Orb_HasOrbInt_smul_measure
import Theorems.hex_84.hex_04.Thm_GlobalTheory_Orb_IsCharFn_smul_measure
import Theorems.hex_b3.hex_d1.Thm_GlobalTheory_Orb_IsPseudoCoeff_smul_measure
import Theorems.hex_ee.hex_78.Thm_GlobalTheory_Orb_continuous_of_mem_ccSmooth
import Theorems.hex_7a.hex_50.Thm_GlobalTheory_RestrMeas_IsCylProd_smul
import Theorems.hex_6b.hex_8a.Thm_GlobalTheory_RestrMeas_IsHaarProd_smul
import Theorems.hex_01.hex_6f.Thm_GlobalTheory_ScalarTwist_scalar_twist


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S GlobalTheory.OpTrace GlobalTheory.HCChar GlobalTheory.SUChar
open GlobalTheory.Orb (ujMat ujRep CcMat IsCharFn IsRegSS)
open GlobalTheory.DSSU (SUJ SUset Ext)
open GlobalTheory.SqIntSU (scalarMul circleHaar)
noncomputable section
open GlobalTheory GlobalTheory.ExtChar
namespace GlobalTheory.ExtChar
theorem _root_.solution : ∀ (n : ℕ), 1 ≤ n → ∀ (ε : Fin n → Bool) (μ : Measure (UJ ε)) [μ.IsHaarMeasure] (μ' : Measure (SUJ ε)) [μ'.IsHaarMeasure] (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] (m : ℤ) (π' π : Matrix (Fin n) (Fin n) ℂ → (V →L[ℂ] V)) (h' : IsURepOn (SUset ε) π') (h : IsURepOn (UJset ε) π), Ext ε m π' π → ∀ Θ' : SUJ ε → ℂ, IsCharFn (suMat ε) μ' (suRep h') Θ' → ∃ Θ : UJ ε → ℂ, IsCharFn (ujMat ε) μ (ujRep h) Θ ∧ ∀ (z : Circle) (g : SUJ ε), IsRegSS (suMat ε g) → Θ (scalarMul ε (z, g)) = (z : ℂ) ^ m * Θ' g := by
  intro n hn ε μ _ μ' _ V _ _ _ m π' π h' h hE Θ' hΘ'
  haveI : NeZero n := ⟨by omega⟩
  letI := GlobalTheory.SqIntSU.circleBorelMS
  obtain ⟨c, hc0, hμ, hop⟩ := GlobalTheory.ScalarTwist.scalar_twist n hn ε μ μ'
  have hmeas := GlobalTheory.ExtChar.aestronglyMeasurable_extChar n ε μ' m Θ' hΘ'.1.aestronglyMeasurable
  have hli := GlobalTheory.ExtChar.locallyIntegrable_extChar n ε μ' m Θ' hΘ'.1 hmeas
  refine ⟨GlobalTheory.ExtChar.extChar ε m Θ', ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [hμ]
    intro x
    obtain ⟨s, hs, hi⟩ := hli x
    exact ⟨s, hs, by rw [IntegrableOn, Measure.restrict_smul]; exact hi.smul_measure ENNReal.coe_ne_top⟩
  · exact GlobalTheory.ExtCharCont.continuousAt_extChar n ε m Θ' hΘ'.2.1
  · intro f hf
    have hfc : Continuous f := GlobalTheory.Orb.continuous_of_mem_ccSmooth (isInducing_matCoord (ε := ε)).continuous hf
    rw [hop V m π' π h' h hE f hfc hf.1]
    have ht := hΘ'.2.2 _ (GlobalTheory.CentreAvg.avg_mem_ccMat n ε m f hf)
    refine ⟨ht.1.smul _, ?_⟩
    rw [OpTrace.trace_smul, ht.2, hμ, integral_smul_nnreal_measure, GlobalTheory.ExtCharInt.integral_extChar n ε μ' m Θ' hΘ'.1 hli f hfc hf.1,
      NNReal.smul_def, Complex.real_smul]
  · intro z g hg
    rw [GlobalTheory.ExtChar.extChar_scalarMul, GlobalTheory.ExtChar.avgChar_eq_of_ext n ε μ' V m π' π h' hE Θ' hΘ' g hg]
end GlobalTheory.ExtChar
