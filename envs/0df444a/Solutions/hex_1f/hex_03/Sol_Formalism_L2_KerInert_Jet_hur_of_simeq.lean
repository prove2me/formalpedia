-- Prove2me | solution 1 for Formalism.L2.KerInert.Jet.hur_of_simeq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:26:24.042416+00:00
-- url     : https://prove2.me/submissions/690371b2-0cf7-4155-8c03-bfd323513cc1

import Mathlib
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_3b.hex_21.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementZ
import Definitions.hex_d1.hex_71.Def_Formalism_LocalToGlobal_InertKernelTheory_Adm11OfBeProp
import Definitions.hex_89.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EnInParamKProd
import Definitions.hex_44.hex_75.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_WittTeichmullerRoot
import Definitions.hex_12.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_CoeffPowEqZeroOfCc
import Definitions.hex_88.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_DegreeLeOfMemAntidiagonal
import Definitions.hex_4c.hex_7f.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_HurwitzSubstituteTwoSeries
import Theorems.hex_c7.hex_56.Thm_Formalism_L2_KerInert_Jet_hur_pderiv
import Theorems.hex_aa.hex_4d.Thm_Formalism_L2_KerInert_Jet_hur_mul
import Theorems.hex_20.hex_65.Thm_Formalism_L2_KerInert_Jet_cc_subst
import Theorems.hex_c3.hex_0e.Thm_Formalism_L2_KerInert_Jet_mem_Wr
import Theorems.hex_53.hex_8f.Thm_Formalism_L2_KerInert_Jet_hur_of_inParam
import Theorems.hex_bc.hex_ed.Thm_Formalism_L2_KerInert_Jet_hur_of_pderiv
import Theorems.hex_86.hex_02.Thm_Formalism_L2_KerInert_Jet_hur_inv
import Theorems.hex_ae.hex_53.Thm_Formalism_L2_KerInert_Jet_expS_eq_mvExp
import Theorems.hex_9c.hex_39.Thm_Formalism_L2_KerInert_Jet_inParam_eq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c7.hex_d9.Thm_Formalism_L2_Th1_C_IntegralMvPolynomialLemmas_constantCoeff_mvExp
import Theorems.hex_4e.hex_a2.Thm_Formalism_L2_Th1_C_IntegralMvPolynomialLemmas_pderiv_mvExp
import Theorems.hex_26.hex_dc.Thm_Formalism_L2_Th1_C_IntegralMvPolynomialLemmas_substMv_mvExp
import Theorems.hex_d6.hex_dc.Thm_Formalism_L2_Th1_C_constantCoeff_mvExp
import Theorems.hex_eb.hex_1f.Thm_Formalism_L2_Th1_C_pderiv_mvExp
import Theorems.hex_1e.hex_cd.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_en_aL_zero
import Theorems.hex_dc.hex_0d.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_en_inParamK_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.Jet
open MvPowerSeries Finset Formalism.MainNotions.G Formalism.BasicNotions Formalism.MainNotions.FormalGroupSystem
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [Fact p.Prime]
namespace Formalism.L2.KerInert.Jet
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] {f g : MvPowerSeries ι (K0 p)}
    (h : Simeq p f g) : Hur (Wr p) (f - g) := by
  obtain ⟨hF0, hh, _, he⟩ := h
  have hW : ∀ x : WW p, algebraMap (K0 p) (K0 p) (algebraMap (WW p) (K0 p) x) ∈ Wr p := fun x => by
    rw [Algebra.algebraMap_self, RingHom.id_apply]
    exact mem_Wr p x
  have hG0 : constantCoeff (inParamK p (K0 p) (f - g)) = 0 := by
    rw [Formalism.MainNotions.FormalGroupSystem.Pf.en_inParamK_eq, cc_subst (Formalism.MainNotions.FormalGroupSystem.Pf.en_aL_zero p (K0 p))]
    exact hF0
  have hE : inParamK p (K0 p) (Formalism.L2.Th1.C.mvExp (f - g)) =
      1 + MvPowerSeries.map (algebraMap (WW p) (K0 p)) hh := by
    rw [Formalism.MainNotions.FormalGroupSystem.Pf.en_inParamK_eq,
      Formalism.L2.Th1.C.IntegralMvPolynomialLemmas.substMv_mvExp hF0 (Formalism.MainNotions.FormalGroupSystem.Pf.en_aL_zero p (K0 p)),
      ← Formalism.MainNotions.FormalGroupSystem.Pf.en_inParamK_eq, ← expS_eq_mvExp hG0, ← inParam_eq, he]
  have hint : IntR (Wr p) (inParamK p (K0 p) (Formalism.L2.Th1.C.mvExp (f - g))) := by
    intro n
    rw [hE, map_add, coeff_map, coeff_one]
    refine (Wr p).add_mem ?_ (mem_Wr p _)
    split_ifs
    · exact (Wr p).one_mem
    · exact (Wr p).zero_mem
  have hEh : Hur (Wr p) (Formalism.L2.Th1.C.mvExp (f - g)) := hur_of_inParam p (K0 p) (Wr p) hW hint
  have h1 : constantCoeff (Formalism.L2.Th1.C.mvExp (f - g)) = 1 := Formalism.L2.Th1.C.constantCoeff_mvExp hF0
  have hEi : Hur (Wr p) (Formalism.L2.Th1.C.mvExp (f - g))⁻¹ := hur_inv _ hEh h1
  refine hur_of_pderiv _ (by rw [hF0]; exact (Wr p).zero_mem) fun i => ?_
  have e : pderiv (K0 p) i (f - g) =
      pderiv (K0 p) i (Formalism.L2.Th1.C.mvExp (f - g)) * (Formalism.L2.Th1.C.mvExp (f - g))⁻¹ := by
    rw [Formalism.L2.Th1.C.pderiv_mvExp hF0, mul_assoc,
      MvPowerSeries.mul_inv_cancel _ (by rw [h1]; exact one_ne_zero), mul_one]
  rw [e]
  exact hur_mul _ (hur_pderiv _ hEh i) hEi
end Formalism.L2.KerInert.Jet
