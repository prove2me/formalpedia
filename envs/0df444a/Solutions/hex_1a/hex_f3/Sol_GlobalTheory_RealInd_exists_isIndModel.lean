-- Prove2me | solution 1 for GlobalTheory.RealInd.exists_isIndModel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T18:07:23.376679+00:00
-- url     : https://prove2.me/submissions/6933baa4-4da4-49da-a74e-5f54bda91dbd

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_27.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsIsotropicFlagUnitaryOneOne
import Definitions.hex_5b.hex_55.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_HermitianFormUnitaryOneOne
import Definitions.hex_ae.hex_58.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsAdmissibleSubOfFiniteDimensional
import Definitions.hex_56.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaDecompositionUnitaryIsotropicFlag
import Definitions.hex_e2.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsMapMulRightEqSmul
import Definitions.hex_52.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicSplitTorusIwasawaUnitaryGroup
import Definitions.hex_e5.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagUnipotentRadicalClosedSubgroupKeeps
import Definitions.hex_73.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagLeviMaxCompactClosedSubgroups
import Definitions.hex_99.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocSizeBlocks
import Definitions.hex_2e.hex_f4.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsStandardIndModule
import Theorems.hex_56.hex_b1.Thm_GlobalTheory_RealInd_mem_indFun_top
import Theorems.hex_0d.hex_86.Thm_GlobalTheory_RealInd_exists_langlands_decomp
import Theorems.hex_0e.hex_53.Thm_GlobalTheory_RealInd_lintegral_transl_le
import Theorems.hex_cd.hex_72.Thm_GlobalTheory_RealInd_exists_isIndModel_of_bound
import Theorems.hex_1d.hex_36.Thm_Formalism_FrobeniusOrbits_Principal_pairing
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagLeviGroup GlobalTheory.GKModule
open GlobalTheory.SmoothGlob (lieSet)
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.RealInd
variable {n a : ℕ}
variable (ε : Fin n → Bool)
variable {ε}
variable {j : Fin a → ℕ} {W : Flag n a}
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {σ : Matrix (Fin n) (Fin n) ℂ → (V →L[ℂ] V)}
namespace GlobalTheory.RealInd
theorem _root_.solution [CompleteSpace V] (hW : IsIsoFlag ε j W) (hj : ∀ i, 1 ≤ j i)
    (hσ : ∀ m ∈ leviOne ε W, ∀ v, ‖σ (uMat m) v‖ = ‖v‖) (s : Fin a → ℂ) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (ι : indFun (ε := ε) ⊤ j W σ s →ₗ[ℂ] H),
      IsIndModel ⊤ (KG ε) (muK ε) _ ρ ι := by
  haveI : IsProbabilityMeasure (muK ε) := ⟨Measure.haarMeasure_self⟩
  have hcont : ∀ f ∈ indFun (ε := ε) ⊤ j W σ s, Continuous f := fun f hf => (mem_indFun_top.1 hf).1
  refine exists_isIndModel_of_bound _ hcont (fun f hf y => indFun_mul_right hf trivial) fun y => ?_
  obtain ⟨h, hc, h1, -, hh⟩ := exists_height hW hj
  obtain ⟨C, hC, hle⟩ := lintegral_transl_le hW (c := fun g => ‖Complex.exp (pairing j (s + rho n j) (h g))‖ ^ 2)
    (by unfold pairing; fun_prop) (fun g => pow_pos (norm_pos_iff.2 (Complex.exp_ne_zero _)) 2) y
  refine ⟨C.toReal, ENNReal.toReal_nonneg, fun f hf => ?_⟩
  have e : ∀ f : UJ ε → V, Continuous f → ENNReal.ofReal (∫ k : KG ε, ‖f k‖ ^ 2 ∂muK ε) =
      ∫⁻ k : KG ε, ENNReal.ofReal (‖f k‖ ^ 2) ∂muK ε := fun f hf =>
    ofReal_integral_eq_lintegral_ofReal (((hf.comp continuous_subtype_val).norm.pow 2).integrable_of_hasCompactSupport
      (isClosed_tsupport _).isCompact) (.of_forall fun k => by positivity)
  have := hle (fun g => ENNReal.ofReal (‖f g‖ ^ 2)) ((hcont f hf).norm.pow 2).measurable.ennreal_ofReal
    fun p hp g => by
      obtain ⟨u, hu, m, hm, x, t, ht, rfl⟩ := exists_langlands_decomp hW hj hp
      have := hh u hu m hm x t ht 1
      rw [mul_one, h1, add_zero] at this
      rw [(mem_indFun_top.1 hf).2 u hu m hm x t ht, this, norm_smul, hσ m hm, mul_pow,
        ENNReal.ofReal_mul (by positivity)]
  rwa [← e f (hcont f hf), ← e (fun g => f (g * y)) ((hcont f hf).comp (continuous_mul_const y)),
    ← ENNReal.ofReal_toReal hC, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg (integral_nonneg fun _ => by positivity))] at this
end GlobalTheory.RealInd
