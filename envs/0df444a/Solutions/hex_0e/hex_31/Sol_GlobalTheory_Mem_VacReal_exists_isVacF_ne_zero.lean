-- Prove2me | solution 1 for GlobalTheory.Mem.VacReal.exists_isVacF_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:00:07.918562+00:00
-- url     : https://prove2.me/submissions/394ccb8d-7f03-418a-990d-645a67de623f

import Mathlib
import Definitions.hex_f1.hex_04.Def_Formalism_LocalToGlobal_IndefiniteReal_WeilFull
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_cc.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsOverVacuaDenseThetaFunctionsStatement
import Definitions.hex_13.hex_10.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfAeFundamentalDomain
import Definitions.hex_2e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CocompactTensor
import Definitions.hex_e3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MeanSquareAddFundamentalDomainOfCocompact
import Definitions.hex_19.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNonzeroFockVacuumOfNonzeroThetaFunction
import Theorems.hex_95.hex_01.Thm_GlobalTheory_Mem_VacReal_ptF_zero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_55.hex_cc.Thm_GlobalTheory_AdelicMatrixLattice_lattice
import Theorems.hex_c8.hex_dc.Thm_GlobalTheory_FockCompare_ThetaPeriod_norm_periodic
import Theorems.hex_b3.hex_5c.Thm_GlobalTheory_T_fockVectors_overVacua_dense_thetaFunctions
import Theorems.hex_35.hex_21.Thm_GlobalTheory_WeilVacMove_eq_zero_of_ae_fundamentalDomain
import Theorems.hex_85.hex_bd.Thm_GlobalTheory_WeilVacMove_norm_periodic
import Theorems.hex_e6.hex_e3.Thm_GlobalTheory_meanSquare_addFundamentalDomain_of_cocompact
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.VacReal
open GlobalTheory.ChainFr GlobalTheory.Size
namespace GlobalTheory.Mem.VacReal
theorem _root_.solution : ∀ (D : D7) (V W : HSp D) (A : GlobalTheory.ChainFr.Fr V) (B : GlobalTheory.ChainFr.Fr W) (θ : InfFam D)
    (ψ : AddChar (AF D.host.F) ℂ), IsStdChar D ψ (-1) → IsInfFam θ → ∀ f, IsThetaFunO ψ V W f → f ≠ 0 →
      ∃ f₀, GlobalTheory.ChainFr.IsVacF ψ θ A B f₀ ∧ f₀ ≠ 0 := by
  intro D V W A B θ ψ hψ hθ f hf hf0
  by_contra hno
  push_neg at hno
  obtain ⟨i1, i2, i3, i4, i5, K, hK, hKc⟩ := GlobalTheory.AdelicMatrixLattice.lattice D W V
  have i6 : BorelSpace (WO V W) := ⟨rfl⟩
  obtain ⟨μ, 𝓕, hμ, h𝓕, h1⟩ :=
    (GlobalTheory.meanSquare_addFundamentalDomain_of_cocompact (WO V W) (ratL W V) K hK hKc).1
  obtain ⟨U, -, -, hd⟩ := GlobalTheory.T.fockVectors_overVacua_dense_thetaFunctions D V W A B θ ψ hψ hθ μ 𝓕 ⟨hμ, h𝓕, h1⟩ f hf
  have hspan : fockSpan ψ θ A B U = ⊥ := by
    unfold fockSpan
    rw [Submodule.span_eq_bot]
    rintro g ⟨f₀, P, hv, -, rfl⟩
    rw [hno f₀ hv]
    exact ptF_zero ψ θ A B P
  have hl : l2O μ 𝓕 f = 0 := by
    by_contra hne
    obtain ⟨g, hg, -, hlt⟩ := hd 0 (l2O μ 𝓕 f) (pos_iff_ne_zero.2 hne)
    rw [hspan, Submodule.mem_bot] at hg
    rw [hg, sub_zero] at hlt
    have e : sobO ψ θ μ 𝓕 0 f = l2O μ 𝓕 f := wordSum_zero _ _ _
    rw [e] at hlt
    exact lt_irrefl _ hlt
  have h0 : ∀ᵐ x ∂μ.restrict 𝓕, f x = 0 :=
    (eLpNorm_eq_zero_iff hf.cont.aestronglyMeasurable two_ne_zero).1 hl
  exact hf0 (GlobalTheory.WeilVacMove.eq_zero_of_ae_fundamentalDomain (ratL W V) μ 𝓕 h𝓕 f hf.cont
    (GlobalTheory.WeilVacMove.norm_periodic hψ hf) h0)
end GlobalTheory.Mem.VacReal
