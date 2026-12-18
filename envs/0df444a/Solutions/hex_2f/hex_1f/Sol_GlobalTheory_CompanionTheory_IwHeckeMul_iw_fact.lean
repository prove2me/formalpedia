-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IwHeckeMul.iw_fact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:49:31.249653+00:00
-- url     : https://prove2.me/submissions/98b7d147-b058-4455-9ee2-307363005f57

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_93.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DoubleCosetMultiplication
import Definitions.hex_bb.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactSupportDcos
import Definitions.hex_6d.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeAlgebraStructure
import Definitions.hex_35.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriHeckeSumAdditive
import Theorems.hex_f9.hex_7b.Thm_GlobalTheory_CompanionTheory_IwHeckeMul_val_unif
import Theorems.hex_b3.hex_d1.Thm_Formalism_DoubleCosetMeasures_P_GeneralLinearIntegersOpenCompact_conj_entry
import Theorems.hex_2b.hex_65.Thm_Formalism_FourierDecayAlt_P_CapelliWordSumExpansion_conj_entry
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_3b.hex_81.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul_mem
import Theorems.hex_40.hex_31.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul_mem
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_99.hex_cc.Thm_GlobalTheory_BorelUMod_conj_entry
import Theorems.hex_e3.hex_5a.Thm_GlobalTheory_CharVal_val_unif
import Theorems.hex_16.hex_9a.Thm_GlobalTheory_CompanionTheory_DcosProduct_conj_entry
import Theorems.hex_24.hex_c4.Thm_GlobalTheory_CompanionTheory_DcosProduct_inv_mul_mem_of_dc
import Theorems.hex_50.hex_bf.Thm_GlobalTheory_CompanionTheory_DcosProduct_mem_dc_mul
import Theorems.hex_6f.hex_27.Thm_GlobalTheory_CompanionTheory_DcosProduct_tdiag_add
import Theorems.hex_9a.hex_96.Thm_GlobalTheory_CompanionTheory_DcosProduct_val_unif
import Theorems.hex_5c.hex_8f.Thm_GlobalTheory_IwahoriTraceProof_dominantContracts
import Theorems.hex_67.hex_f6.Thm_GlobalTheory_IwahoriTraceProof_iwahori_factorisation
import Theorems.hex_09.hex_11.Thm_GlobalTheory_IwahoriTraceProof_mem_unipO_iff
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_88.hex_e1.Thm_GlobalTheory_SmGL_KOne_le_iwahori
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_98.hex_66.Thm_PI_PolynomialProperness_GN_mul_mem
import Theorems.hex_e6.hex_97.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_c1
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
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open GlobalTheory.CompanionTheory.DcosProduct (dc mem_dc_mul inv_mul_mem_of_dc tdiag_add conj_entry)
open PositivityTheory.Rg.BcN.F2 (hconv hk IsHk)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwHeckeMul
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.CompanionTheory.IwHeckeMul
theorem _root_.solution {w : Pl E} {ϖ : (w.adicCompletion E)ˣ} (hϖ : ordL (ϖ : w.adicCompletion E) = 1) {n : ℕ}
    {x x' : Fin n → ℤ} (hx : Antitone x) (hx' : Antitone x') :
    ∀ g ∈ iwGL n w, ∃ a ∈ iwGL n w, ∃ b ∈ iwGL n w, g = a * b ∧
      tdiag ϖ x * a * (tdiag ϖ x)⁻¹ ∈ iwGL n w ∧ (tdiag ϖ x')⁻¹ * b * tdiag ϖ x' ∈ iwGL n w := by
  intro g hg
  have c1 := GlobalTheory.IwahoriTraceProof.dominantContracts (k := w.adicCompletion E) (n := Fin n) ϖ (val_unif hϖ) x hx
  have c2 := GlobalTheory.IwahoriTraceProof.dominantContracts (k := w.adicCompletion E) (n := Fin n) ϖ (val_unif hϖ) x' hx'
  obtain ⟨u, hu, d, hd, c, hc, rfl⟩ := GlobalTheory.IwahoriTraceProof.iwahori_factorisation hg
  have hdI := GlobalTheory.SmGL.diagT_mem_iwahori hd
  have huI := (GlobalTheory.IwahoriTraceProof.mem_unipO_iff hu.1).2 hu
  have hcI := GlobalTheory.SmGL.KOne_le_iwahori _ _ hc.2
  refine ⟨_, mul_mem huI hdI, c, hcI, rfl, ?_, GlobalTheory.SmGL.KOne_le_iwahori _ _ (c2.2 c hc).2⟩
  have hcomm : tdiag ϖ x * GlobalTheory.SmGL.diagT (w.adicCompletion E) (Fin n) d * (tdiag ϖ x)⁻¹ =
      GlobalTheory.SmGL.diagT (w.adicCompletion E) (Fin n) d := by
    unfold tdiag
    rw [← map_mul, mul_comm, map_mul]
    group
  have h1 := c1.1 u hu
  have h1I := (GlobalTheory.IwahoriTraceProof.mem_unipO_iff h1.1).2 h1
  have e : tdiag ϖ x * (u * GlobalTheory.SmGL.diagT (w.adicCompletion E) (Fin n) d) * (tdiag ϖ x)⁻¹ =
      (tdiag ϖ x * u * (tdiag ϖ x)⁻¹) *
        (tdiag ϖ x * GlobalTheory.SmGL.diagT (w.adicCompletion E) (Fin n) d * (tdiag ϖ x)⁻¹) := by group
  rw [e, hcomm]
  exact mul_mem h1I hdI
end GlobalTheory.CompanionTheory.IwHeckeMul
