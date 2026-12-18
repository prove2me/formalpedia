-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FUMulPf.dc_uniq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:00:11.711013+00:00
-- url     : https://prove2.me/submissions/c13540e7-eb85-460a-ba33-7c162230833c

import Mathlib
import Definitions.hex_de.hex_f0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_MatchT
import Definitions.hex_85.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryIwahoriFactorization
import Definitions.hex_ff.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryIwahoriFacts
import Definitions.hex_a8.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VLtOneOfOrdLEqOne
import Definitions.hex_0a.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteUnitaryMultiplication
import Theorems.hex_86.hex_d9.Thm_GlobalTheory_CompanionTheory_FUMulPf_absorb
import Theorems.hex_1c.hex_d0.Thm_Formalism_FourierDecayAlt_P_A6x6_inv_mem
import Theorems.hex_d2.hex_bc.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_inv_mem
import Theorems.hex_86.hex_e7.Thm_Formalism_FourierDecayAlt_P_LEx1_absorb
import Theorems.hex_19.hex_26.Thm_Formalism_FourierDecayAlt_P_LEx2_A_absorb
import Theorems.hex_3b.hex_81.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul_mem
import Theorems.hex_40.hex_31.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul_mem
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_19.hex_32.Thm_PI_PolynomialProperness_GN_inv_mem
import Theorems.hex_98.hex_66.Thm_PI_PolynomialProperness_GN_mul_mem
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial
open GlobalTheory.BCT GlobalTheory.UnitaryBC PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.BcB.F.MT Formalism.UG
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FUMulPf
variable {H : Type} [Group H] {I B M : Subgroup H}
namespace GlobalTheory.CompanionTheory.FUMulPf
theorem _root_.solution (hF : Fac I B M) {t t' : H} (ht : Dom I B M t) (ht' : Dom I B M t') {z : H}
    (hz : ∃ x ∈ I, ∃ c ∈ I, z = x * t * c) (hz' : ∃ x ∈ I, ∃ c ∈ I, z⁻¹ * (t * t') = x * t' * c) :
    t⁻¹ * z ∈ I := by
  obtain ⟨a, ha, c, hc, rfl⟩ := hz
  obtain ⟨a₂, ha₂, c₂, hc₂, e⟩ := hz'
  obtain ⟨p, hp, c₁, hc₁, e₁⟩ := absorb hF ht ha
  obtain ⟨d, hd, hzd⟩ : ∃ d ∈ I, a * t * c = p * t * d := ⟨c₁ * c, I.mul_mem hc₁ hc, by rw [e₁]; group⟩
  rw [hzd] at e ⊢
  obtain ⟨p₂, hp₂, c₃, hc₃, e₃⟩ := absorb hF ht' (I.mul_mem hd ha₂)
  have e₄ : t⁻¹ * p⁻¹ * t * t' = p₂ * t' * (c₃ * c₂) := by
    have h1 : t⁻¹ * p⁻¹ * t * t' = d * ((p * t * d)⁻¹ * (t * t')) := by group
    rw [h1, e]
    calc d * (a₂ * t' * c₂) = (d * a₂) * t' * c₂ := by group
      _ = _ := by rw [e₃]; group
  have hc₄ : c₃ * c₂ ∈ I := I.mul_mem hc₃ hc₂
  have hpB : t⁻¹ * p⁻¹ * t ∈ B :=
    B.mul_mem (B.mul_mem (B.inv_mem ht.1) (B.inv_mem hp.2)) ht.1
  have hB : c₃ * c₂ ∈ B := by
    have h2 : c₃ * c₂ = (p₂ * t')⁻¹ * (t⁻¹ * p⁻¹ * t * t') := by rw [e₄]; group
    rw [h2]
    exact B.mul_mem (B.inv_mem (B.mul_mem hp₂.2 ht'.1)) (B.mul_mem hpB ht'.1)
  have h5 := (ht'.2.1 _ ⟨hc₄, hB⟩).1
  have h6 : t⁻¹ * p⁻¹ * t ∈ I := by
    have h3 : t⁻¹ * p⁻¹ * t = p₂ * (t' * (c₃ * c₂) * t'⁻¹) := by
      have h4 : t⁻¹ * p⁻¹ * t = (t⁻¹ * p⁻¹ * t * t') * t'⁻¹ := by group
      rw [h4, e₄]; group
    rw [h3]
    exact I.mul_mem hp₂.1 h5
  have h7 : t⁻¹ * (p * t * d) = (t⁻¹ * p⁻¹ * t)⁻¹ * d := by group
  rw [h7]
  exact I.mul_mem (I.inv_mem h6) hd
end GlobalTheory.CompanionTheory.FUMulPf
