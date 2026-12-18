-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Tail.dcos_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-17T21:49:10.087569+00:00
-- url     : https://prove2.me/submissions/ac9eab72-3a37-4b51-88d1-be003054b2df

import Definitions.hex_0d.hex_36.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_JoinType
import Definitions.hex_1e.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeIntegralFiniteSumStatement
import Definitions.hex_2c.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriHeckeSumAdditiveStatement
import Definitions.hex_8c.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteSupportConvolutionTripleStatement
import Definitions.hex_25.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteSupportProductQuotientStatement
import Definitions.hex_66.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsumCosetSmulLinear
import Definitions.hex_61.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeSumInvariantStatement
import Definitions.hex_86.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriDoubleCosetFiniteStatement
import Definitions.hex_ae.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdmissibleParabolicInductionStatement
import Definitions.hex_7c.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimensionalFixedTensorStatement
import Definitions.hex_f0.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsJointEigenvectorNonzeroStatement
import Definitions.hex_6d.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultiplicativeCharacterOnConeStatement
import Definitions.hex_ee.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProdRelIndexNeZeroStatement
import Definitions.hex_0b.hex_59.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_PairDoubleCosetFiniteSupport
import Theorems.hex_1c.hex_d0.Thm_Formalism_FourierDecayAlt_P_A6x6_inv_mem
import Theorems.hex_d2.hex_bc.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_inv_mem
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_3b.hex_81.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul_mem
import Theorems.hex_40.hex_31.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul_mem
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_9f.hex_4b.Thm_GlobalTheory_Orb_IsGroupCoord_inv_mem
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_19.hex_32.Thm_PI_PolynomialProperness_GN_inv_mem
import Theorems.hex_98.hex_66.Thm_PI_PolynomialProperness_GN_mul_mem
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT PositivityTheory.Rg.BcB.One PositivityTheory.Rg.BcB.F.F5
open PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.F.RS PositivityTheory.Rg.BcN.F2
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option synthInstance.maxHeartbeats 200000
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Tail
namespace PositivityTheory.Rg.BcB.F.Tail
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] (N : ℕ) (w : Pl E) (t : GLw N w) :
    ∀ k ∈ iwGL N w, ∀ g, dcos N w t (k * g) = dcos N w t g ∧ dcos N w t (g * k) = dcos N w t g := by
  intro k hk g
  have e1 : (∃ x ∈ iwGL N w, ∃ z ∈ iwGL N w, k * g = x * t * z) ↔
      ∃ x ∈ iwGL N w, ∃ z ∈ iwGL N w, g = x * t * z := by
    constructor
    · rintro ⟨x, hx, z, hz, e⟩
      refine ⟨k⁻¹ * x, mul_mem (inv_mem hk) hx, z, hz, ?_⟩
      rw [show g = k⁻¹ * (k * g) by group, e]
      group
    · rintro ⟨x, hx, z, hz, e⟩
      exact ⟨k * x, mul_mem hk hx, z, hz, by rw [e]; group⟩
  have e2 : (∃ x ∈ iwGL N w, ∃ z ∈ iwGL N w, g * k = x * t * z) ↔
      ∃ x ∈ iwGL N w, ∃ z ∈ iwGL N w, g = x * t * z := by
    constructor
    · rintro ⟨x, hx, z, hz, e⟩
      refine ⟨x, hx, z * k⁻¹, mul_mem hz (inv_mem hk), ?_⟩
      rw [show g = g * k * k⁻¹ by group, e]
      group
    · rintro ⟨x, hx, z, hz, e⟩
      exact ⟨x, hx, z * k, mul_mem hz hk, by rw [e]; group⟩
  unfold dcos
  constructor
  · by_cases h : ∃ x ∈ iwGL N w, ∃ z ∈ iwGL N w, g = x * t * z
    · rw [if_pos (e1.2 h), if_pos h]
    · rw [if_neg (fun h' => h (e1.1 h')), if_neg h]
  · by_cases h : ∃ x ∈ iwGL N w, ∃ z ∈ iwGL N w, g = x * t * z
    · rw [if_pos (e2.2 h), if_pos h]
    · rw [if_neg (fun h' => h (e2.1 h')), if_neg h]
end PositivityTheory.Rg.BcB.F.Tail
