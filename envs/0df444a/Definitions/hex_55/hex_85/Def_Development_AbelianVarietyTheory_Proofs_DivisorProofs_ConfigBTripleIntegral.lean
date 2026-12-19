-- Prove2me | Definitions.hex_55.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBTripleIntegral
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBTripleIntegral
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T23:08:37.974746+00:00
-- url     : https://prove2.me/theorems/55858916-71be-58a5-9d34-d4dbc12461b4
-- title:
--   Config BTriple Integral
-- statement:
--   Definitions and structural lemmas for Config BTriple Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBTripleIntegral.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c4.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondConfigurationTripleCompatibleStatement
import Definitions.hex_54.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondConfigurationUnramifiedIdentityStatement
import Definitions.hex_81.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondConfigurationArchimedeanIdentityStatement
import Theorems.hex_1c.hex_d0.Thm_Formalism_FourierDecayAlt_P_A6x6_inv_mem
import Theorems.hex_d2.hex_bc.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_inv_mem
import Theorems.hex_b1.hex_28.Thm_Formalism_FourierDecayAlt_P_NormBallVolumes_one_mem
import Theorems.hex_3b.hex_81.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul_mem
import Theorems.hex_40.hex_31.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul_mem
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_bd.hex_09.Thm_GlobalTheory_LFun_ConjParam_inv_mem
import Theorems.hex_9f.hex_4b.Thm_GlobalTheory_Orb_IsGroupCoord_inv_mem
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_19.hex_32.Thm_PI_PolynomialProperness_GN_inv_mem
import Theorems.hex_98.hex_66.Thm_PI_PolynomialProperness_GN_mul_mem
import Theorems.hex_24.hex_c2.Thm_PI_PolynomialProperness_GN_one_mem
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem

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
noncomputable section
namespace GlobalTheory.ConeIntV
def stabRat {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (x₀ : Fin n → E) : Subgroup (UA σ J) where
  carrier := {q | q ∈ ratU σ J ∧ mat q *ᵥ incV F x₀ = incV F x₀}
  mul_mem' := by
    rintro p q ⟨hp, hp'⟩ ⟨hq, hq'⟩
    refine ⟨(ratU σ J).mul_mem hp hq, ?_⟩
    show (mat p * mat q) *ᵥ incV F x₀ = incV F x₀
    rw [← Matrix.mulVec_mulVec, hq', hp']
  one_mem' := by
    refine ⟨(ratU σ J).one_mem, ?_⟩
    show (1 : Matrix (Fin n) (Fin n) (AE F E)) *ᵥ incV F x₀ = incV F x₀
    exact Matrix.one_mulVec _
  inv_mem' := by
    rintro q ⟨hq, hq'⟩
    refine ⟨(ratU σ J).inv_mem hq, ?_⟩
    have h1 : mat q⁻¹ * mat q = 1 := by
      show ((q⁻¹ * q : UA σ J)).1.1 = 1
      rw [inv_mul_cancel]; rfl
    calc mat q⁻¹ *ᵥ incV F x₀ = mat q⁻¹ *ᵥ (mat q *ᵥ incV F x₀) := by rw [hq']
      _ = incV F x₀ := by rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
end GlobalTheory.ConeIntV
end


