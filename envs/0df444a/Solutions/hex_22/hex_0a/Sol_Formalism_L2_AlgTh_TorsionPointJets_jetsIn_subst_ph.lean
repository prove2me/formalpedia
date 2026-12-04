-- Prove2me | solution 1 for Formalism.L2.AlgTh.TorsionPointJets.jetsIn_subst_ph
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T16:12:48.266027+00:00
-- url     : https://prove2.me/submissions/85b3a024-581e-4608-94c3-d17dff1db69b

import Definitions.hex_a8.hex_0c.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementB
import Definitions.hex_23.hex_75.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_AnalyticTransOfAdd
import Definitions.hex_ac.hex_c1.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_AnaSys
import Definitions.hex_fe.hex_4d.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_FinalA
import Definitions.hex_10.hex_69.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_PhNormFromDatum
import Definitions.hex_dd.hex_44.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OneLetterGaussSharpTranslateHolds
import Definitions.hex_b8.hex_aa.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_ThmBGaussOrthOf
import Definitions.hex_a6.hex_52.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_EtJets
import Theorems.hex_9d.hex_52.Thm_Formalism_L2_AlgTh_TorsionPointJets_jets_in_iff_factorial_coeff
import Theorems.hex_76.hex_a8.Thm_Formalism_L2_AlgTh_TorsionPointJets_jet_derivative
import Theorems.hex_2d.hex_6f.Thm_Formalism_FG_FormalGroupCoefficients_cc_subst
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_c4.hex_c2.Thm_Formalism_L2_Th1_A_Q1_cc_subst
import Theorems.hex_d0.hex_4a.Thm_Formalism_L2_Th1_A_ZSer_cc_subst
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_1a.hex_ed.Thm_Formalism_L2_Th1_C_JetSubstitutionLemmas_cc_subst
import Theorems.hex_c3.hex_7e.Thm_Formalism_L2_Th1_C_USideB_cc_subst
import Theorems.hex_ab.hex_b1.Thm_ReciprocityTheory_Coh_Cx_Hom_H_cls
import Theorems.hex_2d.hex_67.Thm_ReciprocityTheory_Coh_Cx_Hom_Z_apply
import Theorems.hex_3d.hex_fa.Thm_ReciprocityTheory_Coh_Cx_Hom_comp_f
import Theorems.hex_48.hex_80.Thm_ReciprocityTheory_Coh_Cx_Hom_id_H
import Theorems.hex_04.hex_b3.Thm_ReciprocityTheory_Coh_Cx_Hom_id_f
import Theorems.hex_01.hex_47.Thm_ReciprocityTheory_Coh_Cx_cls_add
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_Coh_Cx_cls_d
import Theorems.hex_e0.hex_0a.Thm_ReciprocityTheory_Coh_Cx_cls_eq_zero_iff
import Theorems.hex_a3.hex_f8.Thm_ReciprocityTheory_Coh_Cx_cls_neg
import Theorems.hex_e5.hex_0b.Thm_ReciprocityTheory_Coh_Cx_cls_smul
import Theorems.hex_5c.hex_d8.Thm_ReciprocityTheory_Coh_Cx_cls_sub
import Theorems.hex_72.hex_c2.Thm_ReciprocityTheory_Coh_Cx_cls_zero
import Theorems.hex_dc.hex_81.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_Tmap_mk
import Theorems.hex_e9.hex_b3.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_dHom_apply
import Theorems.hex_b1.hex_29.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_kerMap_coe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.H_cls
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.Z_apply
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.comp_f
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_H
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_f
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_add
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_d
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_eq_zero_iff
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_neg
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_smul
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_sub
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_zero
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.Tmap_mk
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.dHom_apply
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.kerMap_coe


section
noncomputable section
open scoped BigOperators
namespace Formalism.L2.AlgTh
namespace TorsionPointJets
open PowerSeries
open Formalism.L2.Th1.G (JetsIn)
open Formalism.L2.Th1.C (IsLogPair IsOneUnit IntPS jet)
section Field
variable {K : Type} [Field K]
private theorem derivative_subst_eq_subst_Dinv {l e : PowerSeries K} (h : IsLogPair l e) (g : PowerSeries K) :
    derivative K (subst e g) = subst e (Formalism.L2.Th1.C.Dinv l g) := by
  obtain ⟨-, hl1, he0, -, hel⟩ := h
  have hse : HasSubst e := HasSubst.of_constantCoeff_zero' he0
  have hc : constantCoeff (derivative K l) ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_derivative]
    simp [hl1]
  have h1 : subst e (derivative K l) * derivative K e = 1 := by
    rw [← derivative_subst hse, hel, derivative_X]
  have h2 : subst e ((derivative K l)⁻¹) * subst e (derivative K l) = 1 := by
    rw [← coe_substAlgHom hse, ← map_mul, PowerSeries.inv_mul_cancel _ hc, map_one]
  have h3 : derivative K e = subst e ((derivative K l)⁻¹) := by
    calc derivative K e
        = (subst e ((derivative K l)⁻¹) * subst e (derivative K l)) * derivative K e := by
          rw [h2, one_mul]
      _ = subst e ((derivative K l)⁻¹) * (subst e (derivative K l) * derivative K e) := by ring
      _ = subst e ((derivative K l)⁻¹) := by rw [h1, mul_one]
  rw [derivative_subst hse, h3]
  unfold Formalism.L2.Th1.C.Dinv
  rw [← coe_substAlgHom hse, map_mul]
  ring
private theorem iterate_derivative_subst_eq_subst_iterate {l e : PowerSeries K} (h : IsLogPair l e) (n : ℕ) (g : PowerSeries K) :
    (derivative K)^[n] (subst e g) = subst e ((Formalism.L2.Th1.C.Dinv l)^[n] g) := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, derivative_subst_eq_subst_Dinv h, ih]
private theorem factorial_mul_coeff_eq_constantCoeff_iterate (n : ℕ) (g : PowerSeries K) :
    ((n.factorial : ℕ) : K) * coeff n g = constantCoeff ((derivative K)^[n] g) := by
  induction n generalizing g with
  | zero => simp [coeff_zero_eq_constantCoeff_apply]
  | succ n ih => rw [Function.iterate_succ_apply, ← ih, jet_derivative]
private theorem factorial_mul_coeff_subst_eq_jet {l e : PowerSeries K} (h : IsLogPair l e) (g : PowerSeries K) (n : ℕ) :
    ((n.factorial : ℕ) : K) * coeff n (subst e g) = jet l g n := by
  have he0 : constantCoeff e = 0 := h.2.2.1
  rw [factorial_mul_coeff_eq_constantCoeff_iterate, iterate_derivative_subst_eq_subst_iterate h, Formalism.L2.Th1.A.ZSer.cc_subst he0]
  rfl
variable [CharZero K]
end Field
section Norm
variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K]
end Norm
end TorsionPointJets
open TorsionPointJets
end Formalism.L2.AlgTh
end
end

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.AlgTh.TorsionPointJets
open PowerSeries
open Formalism.L2.Th1.G (JetsIn)
open Formalism.L2.Th1.C (IsLogPair IsOneUnit IntPS jet)
variable {K : Type} [Field K]
namespace Formalism.L2.AlgTh.TorsionPointJets
theorem _root_.solution {R : Subring K} {l e ph : PowerSeries K} (h : IsLogPair l e)
    (h0 : constantCoeff ph = 0) (hj : ∀ i, 1 ≤ i → jet l ph i ∈ R) :
    JetsIn R ((subst e ph : PowerSeries K) : MvPowerSeries Unit K) := by
  rw [jets_in_iff_factorial_coeff]
  intro n
  rw [factorial_mul_coeff_subst_eq_jet h]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · show constantCoeff ph ∈ R
    rw [h0]
    exact R.zero_mem
  · exact hj n hn
end Formalism.L2.AlgTh.TorsionPointJets
