-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FUMulPf.gl_fact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:06:45.510381+00:00
-- url     : https://prove2.me/submissions/5a1332fe-fdf8-47de-8898-33b4aaac8f9c

import Mathlib
import Definitions.hex_de.hex_f0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_MatchT
import Definitions.hex_85.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryIwahoriFactorization
import Definitions.hex_ff.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryIwahoriFacts
import Definitions.hex_a8.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VLtOneOfOrdLEqOne
import Definitions.hex_0a.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteUnitaryMultiplication
import Theorems.hex_49.hex_45.Thm_GlobalTheory_CompanionTheory_FUMulPf_diag_unit
import Theorems.hex_1c.hex_d0.Thm_Formalism_FourierDecayAlt_P_A6x6_inv_mem
import Theorems.hex_d2.hex_bc.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_inv_mem
import Theorems.hex_3b.hex_81.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul_mem
import Theorems.hex_40.hex_31.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul_mem
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_63.hex_81.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_HStrip_rev
import Theorems.hex_f5.hex_cd.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_Interl_rev
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_5d.hex_85.Thm_GlobalTheory_CompanionTheory_IwEntries_iwGL_KGL_entries
import Theorems.hex_93.hex_98.Thm_GlobalTheory_CompanionTheory_SatPow_IwFact_exists_fact
import Theorems.hex_9c.hex_1c.Thm_GlobalTheory_CompanionTheory_SatPow_IwFact_tau_mul_self
import Theorems.hex_20.hex_0a.Thm_GlobalTheory_GlEmbed_hY
import Theorems.hex_20.hex_41.Thm_GlobalTheory_InertThetaCompare_Good_rev
import Theorems.hex_4e.hex_19.Thm_GlobalTheory_JR_WeilProd_TensorTest_map_zero
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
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
open NumberField IsDedekindDomain Matrix Polynomial
open GlobalTheory.BCT GlobalTheory.UnitaryBC PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.BcB.F.MT Formalism.UG
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FUMulPf
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {w : Pl E}
open GlobalTheory.CompanionTheory.SatPow.IwFact
namespace GlobalTheory.CompanionTheory.FUMulPf
theorem _root_.solution (hcv : ∀ x, Valued.v (cj w x) = Valued.v x) {g : GLw n w} (hg : g ∈ iwGL n w)
    (hU : g ∈ GU (cj w) n) :
    ∃ p ∈ iwGL n w, p ∈ GU (cj w) n ∧ p ∈ upS (w.adicCompletion E) n ∧
      ∃ m ∈ iwGL n w, m ∈ GU (cj w) n ∧ m ∈ loS (w.adicCompletion E) n ∧ g = p * m := by
  obtain ⟨h1, h2, h3⟩ := (GlobalTheory.CompanionTheory.IwEntries.iwGL_KGL_entries E w n g).1.1 hg
  obtain ⟨W, Y, hW, hY, hMW, hz⟩ := exists_fact (M := g.val) ⟨h1, h3, diag_unit hg⟩ n le_rfl
  have hz' : ∀ a b : Fin n, a < b → Y a b = 0 := fun a b h => hz a b h (by omega)
  have hPW : tau (cj w) W * W = 1 := tau_mul_self g hU hW hz' hMW
  let Wg : GLw n w := ⟨W, tau (cj w) W, mul_eq_one_comm.1 hPW, hPW⟩
  have hWU : Wg ∈ GU (cj w) n := (GlobalTheory.LGrp.mem_GU_iff (cj w) n Wg).2 fun a b => rfl
  have hWup : Wg ∈ upS (w.adicCompletion E) n := by
    refine ⟨hW.1, fun a b h => ?_⟩
    show cj w (W b.rev a.rev) = 0
    rw [hW.1 _ _ (Fin.rev_lt_rev.2 h), map_zero]
  have hWI : Wg ∈ iwGL n w := by
    refine (GlobalTheory.CompanionTheory.IwEntries.iwGL_KGL_entries E w n _).1.2 ⟨hW.2.2, fun a b => ?_, fun a b h => ?_⟩
    · show Valued.v (cj w (W b.rev a.rev)) ≤ 1
      rw [hcv]
      exact hW.2.2 _ _
    · show Valued.v (W a b) < 1
      rw [hW.1 a b h, map_zero]
      exact zero_lt_one
  have hmI : Wg⁻¹ * g ∈ iwGL n w := (iwGL n w).mul_mem ((iwGL n w).inv_mem hWI) hg
  have hmU : Wg⁻¹ * g ∈ GU (cj w) n := (GU (cj w) n).mul_mem ((GU (cj w) n).inv_mem hWU) hU
  have hval : (Wg⁻¹ * g).val = Y := by
    show tau (cj w) W * g.val = Y
    rw [hMW, ← Matrix.mul_assoc, hPW, Matrix.one_mul]
  refine ⟨Wg, hWI, hWU, hWup, Wg⁻¹ * g, hmI, hmU, ⟨fun a b h => ?_, fun a b h => ?_⟩, by group⟩
  · rw [hval]; exact hz' a b h
  · rw [(GlobalTheory.LGrp.mem_GU_iff (cj w) n _).1 hmU a b, hval, hz' _ _ (Fin.rev_lt_rev.2 h), map_zero]
end GlobalTheory.CompanionTheory.FUMulPf
