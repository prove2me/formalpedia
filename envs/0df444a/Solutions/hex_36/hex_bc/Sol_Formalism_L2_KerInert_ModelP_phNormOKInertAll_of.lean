-- Prove2me | solution 1 for Formalism.L2.KerInert.ModelP.phNormOKInertAll_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:10:53.511621+00:00
-- url     : https://prove2.me/submissions/321e77bd-d574-4760-bf6c-6938fb1bedc6

import Mathlib
import Definitions.hex_d6.hex_2d.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementModel
import Definitions.hex_6c.hex_14.Def_Formalism_LocalToGlobal_InertKernelTheory_GenusOneModelExistsLattice
import Definitions.hex_6d.hex_8b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FormalExponentialAgree
import Definitions.hex_b1.hex_41.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_FlowTwoTorsionWp
import Definitions.hex_b1.hex_05.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_Points
import Definitions.hex_2a.hex_6e.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_CurveEndoAll
import Definitions.hex_4a.hex_4b.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_AdditionIdentityOfSigmaFormulaUnit
import Definitions.hex_12.hex_bf.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_FormalGroupLawFirstHalfHolds
import Definitions.hex_b3.hex_26.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalGroupCommon_ExpLog
import Definitions.hex_18.hex_b7.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FinalS
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GenusOneWittExistsOf
import Theorems.hex_61.hex_38.Thm_Formalism_L2_KerInert_ModelP_endIntInertAll_of
import Theorems.hex_8f.hex_86.Thm_Formalism_L2_KerInert_ModelP_hs1
import Theorems.hex_ab.hex_06.Thm_Formalism_L2_KerInert_ModelP_change
import Theorems.hex_8a.hex_e3.Thm_Formalism_L2_KerInert_ModelP_S_refl
import Theorems.hex_e1.hex_97.Thm_Formalism_L2_KerInert_ModelP_S_trans
import Theorems.hex_25.hex_bf.Thm_Formalism_L2_KerInert_ModelP_S_add
import Theorems.hex_d1.hex_f2.Thm_Formalism_L2_KerInert_ModelP_S_subst
import Theorems.hex_8d.hex_a4.Thm_Formalism_L2_KerInert_ModelP_S_of_eq
import Theorems.hex_80.hex_16.Thm_Formalism_L2_KerInert_ModelP_simeq_zero_neg
import Theorems.hex_9a.hex_90.Thm_Formalism_L2_KerInert_ModelP_simeq_zero_add
import Theorems.hex_c7.hex_68.Thm_Formalism_L2_KerInert_ModelP_S_int
import Theorems.hex_7d.hex_0f.Thm_Formalism_L2_KerInert_ModelP_S_small
import Theorems.hex_1a.hex_62.Thm_Formalism_L2_KerInert_ModelP_lg_cc
import Theorems.hex_66.hex_58.Thm_Formalism_L2_KerInert_ModelP_mulBy_cc
import Theorems.hex_e7.hex_ed.Thm_Formalism_L2_KerInert_ModelP_msubst_lg
import Theorems.hex_4f.hex_d0.Thm_Formalism_L2_KerInert_ModelP_msubst_pt
import Theorems.hex_0c.hex_b7.Thm_Formalism_L2_KerInert_ModelP_msubst_phAt
import Theorems.hex_68.hex_51.Thm_Formalism_G_LogP_hX0
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_2d.hex_6a.Thm_Formalism_MainNotions_Ext_CutA_ePhiOne_holds
import Theorems.hex_b3.hex_6a.Thm_Formalism_MainNotions_Ext_CutA_tau_norm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.ModelP
open NumberField Formalism.BasicNotions Formalism.MainNotions.GL3Theta Formalism.MainNotions.TaylorLogMetric Formalism.L2.Th1.A
variable {p : ℕ} [Fact p.Prime]
namespace Formalism.L2.KerInert.ModelP
theorem _root_.solution (hN : PhNormOKInert) (hE : EndIntInert) (hG : GenusOneWittExists) : PhNormOKInertAll := by
  intro D p _ cc δ g hA h5 hIn a ha
  have hA0 := hA
  obtain ⟨hcurve, hcop, hδ, hLam, hOk⟩ := hA
  obtain ⟨g', hl, hA', hW'⟩ := hG D cc δ hcurve hδ p hcop h5 hIn g.lam
  have hOk' : g'.Ok := hA'.2.2.2.2
  have hL : g'.abelian₂ = g.abelian₂ := hA'.2.2.2.1.trans hLam.symm
  obtain ⟨φ, hφ0, hφI, hmul, -, h, hh0, hhI, hph⟩ := change h5 g g' hOk hOk' hl hL
    (Formalism.MainNotions.Ext.CutA.ePhiOne_holds D p cc δ g hA0) (Formalism.MainNotions.Ext.CutA.ePhiOne_holds D p cc δ g' hA')
  have hN' := hN D p cc δ g' hA' h5 hIn hW' a ha
  rw [hl] at hN'
  have hNint : tauK D g.lam (a : D.host.K) * tauKc D g.lam (a : D.host.K) = ((Algebra.norm ℤ a : ℤ) : ℂ_[p]) :=
    Formalism.MainNotions.Ext.CutA.tau_norm D g.lam a
  rw [hNint] at hN' ⊢
  set τ := tauK D g.lam (a : D.host.K) with hτ
  set N : ℤ := Algebra.norm ℤ a with hNdef
  have hX0 : MvPowerSeries.constantCoeff (Xv () : MvPowerSeries Unit ℂ_[p]) = 0 := MvPowerSeries.constantCoeff_X _
  have hXs : ∀ f : PowerSeries ℂ_[p], PowerSeries.subst (Xv () : MvPowerSeries Unit ℂ_[p]) f = f :=
    fun f => PowerSeries.X_subst f
  set M := (g.mulBy τ (Xv ()) : MvPowerSeries Unit ℂ_[p]) with hM
  have hM0 : MvPowerSeries.constantCoeff M = 0 := mulBy_cc g hOk τ hX0
  have hMI : IntegralMv M :=
    endIntInertAll_of hE hG D p cc δ g hA0 h5 hIn (τ, tauKc D g.lam (a : D.host.K)) (subset_closure ⟨a, rfl⟩)
  set M' := (g'.mulBy τ (Xv ()) : MvPowerSeries Unit ℂ_[p]) with hM'
  have hM'0 : MvPowerSeries.constantCoeff M' = 0 := mulBy_cc g' hOk' τ hX0

  have hS := S_subst (fun _ : Unit => (φ : MvPowerSeries Unit ℂ_[p])) (fun _ => hφ0) (fun _ => hφI) hN'
  have hsM' : MvPowerSeries.subst (fun _ : Unit => (φ : MvPowerSeries Unit ℂ_[p])) (g'.phAt M') =
      g.phAt M + PowerSeries.subst M h := by
    rw [msubst_phAt (fun _ : Unit => (φ : MvPowerSeries Unit ℂ_[p])) (fun _ => hφ0) g' hOk' hM'0]
    have e1 : MvPowerSeries.subst (fun _ : Unit => (φ : MvPowerSeries Unit ℂ_[p])) M' = PowerSeries.subst M φ := by
      have hS' : MvPowerSeries.HasSubst (fun _ : Unit => (φ : MvPowerSeries Unit ℂ_[p])) :=
        MvPowerSeries.hasSubst_of_constantCoeff_zero (fun _ => hφ0)
      rw [hM', hM, hmul Unit (Xv ()) hX0 τ, hXs]
      unfold G1.mulBy
      rw [msubst_pt (fun _ : Unit => (φ : MvPowerSeries Unit ℂ_[p])) (fun _ => hφ0) g' hOk'
        (by rw [map_mul, lg_cc g' hOk' hX0, mul_zero])]
      refine congrArg g'.pt ?_
      rw [← MvPowerSeries.coe_substAlgHom hS', map_mul, MvPowerSeries.coe_substAlgHom hS', MvPowerSeries.subst_C,
        msubst_lg (fun _ : Unit => (φ : MvPowerSeries Unit ℂ_[p])) (fun _ => hφ0) g' hOk' hX0,
        MvPowerSeries.subst_X hS']
    rw [e1]
    show PowerSeries.subst (PowerSeries.subst M φ) g'.ph = PowerSeries.subst M g.ph + PowerSeries.subst M h
    rw [← PowerSeries.subst_comp_subst_apply (hs1 hφ0) (hs0 hM0), hph, PowerSeries.subst_add (hs0 hM0)]
  have hsR : MvPowerSeries.subst (fun _ : Unit => (φ : MvPowerSeries Unit ℂ_[p]))
      (MvPowerSeries.C ((N : ℤ) : ℂ_[p]) * g'.phAt (Xv ())) =
      MvPowerSeries.C ((N : ℤ) : ℂ_[p]) * g.phAt (Xv ()) + MvPowerSeries.C ((N : ℤ) : ℂ_[p]) * h := by
    have hS' : MvPowerSeries.HasSubst (fun _ : Unit => (φ : MvPowerSeries Unit ℂ_[p])) :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero (fun _ => hφ0)
    rw [← MvPowerSeries.coe_substAlgHom hS', map_mul, MvPowerSeries.coe_substAlgHom hS', MvPowerSeries.subst_C,
      msubst_phAt (fun _ : Unit => (φ : MvPowerSeries Unit ℂ_[p])) (fun _ => hφ0) g' hOk' hX0,
      MvPowerSeries.subst_X hS']
    show MvPowerSeries.C ((N : ℤ) : ℂ_[p]) * PowerSeries.subst φ g'.ph = _
    rw [hph]
    unfold G1.phAt
    rw [hXs]
    ring
  rw [hsM', hsR] at hS
  have hHM : Simeq (PowerSeries.subst M h) 0 := S_small hM0 hMI hh0 hhI
  have hH : Simeq (h : MvPowerSeries Unit ℂ_[p]) 0 := ⟨by rw [sub_zero]; exact hh0, by rw [sub_zero]; exact hhI⟩
  have hsmall : Simeq (MvPowerSeries.C ((N : ℤ) : ℂ_[p]) * h + -PowerSeries.subst M h) 0 :=
    simeq_zero_add (S_int hH N) (simeq_zero_neg hHM)
  have B := S_add hS (S_refl (-PowerSeries.subst M h))
  have D2 := S_add (S_refl (MvPowerSeries.C ((N : ℤ) : ℂ_[p]) * g.phAt (Xv ()))) hsmall
  refine S_trans (S_of_eq ?_) (S_trans B (S_trans (S_of_eq ?_) (S_trans D2 (S_of_eq ?_))))
  · ring
  · ring
  · ring
end Formalism.L2.KerInert.ModelP
