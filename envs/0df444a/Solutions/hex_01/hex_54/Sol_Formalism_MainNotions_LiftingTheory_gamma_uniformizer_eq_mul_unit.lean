-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.gamma_uniformizer_eq_mul_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:38:33.076279+00:00
-- url     : https://prove2.me/submissions/3ea4b33d-cd68-4b76-b2a1-b28c1f0615f7

import Mathlib
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_12.hex_3e.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCLower
import Definitions.hex_b1.hex_d1.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharp
import Definitions.hex_bf.hex_ea.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddUnitInvHolds
import Definitions.hex_ae.hex_c9.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpG
import Definitions.hex_3b.hex_37.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddG
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_f0.hex_b8.Def_Formalism_GaussValuationBounds_GaussValueContraction_ScaledPowMemSpanCeil
import Definitions.hex_49.hex_2d.Def_Formalism_WeaklyAdmissibleFiltrations_PhtGalois
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Theorems.hex_8f.hex_64.Thm_Formalism_MainNotions_LiftingTheory_frame_reg
import Theorems.hex_78.hex_58.Thm_Formalism_MainNotions_LiftingTheory_frame_const
import Theorems.hex_e1.hex_91.Thm_P2M_Formalism_MainNotions_LiftingTheory_frame__A_comm_670f2e86494e
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution (W : LocWach PD LL O v n) (E : ZMod n → Polynomial O)
    (h9 : Formalism.MainNotions.DeltaInvariantLattices.wachRingRelations W 1 (PD.p - 1) W.π₀ E) :
    ∃ t ∈ W.AΔ, W.γA W.gam W.π₀ = W.π₀ * (algebraMap O (LetA O n) (u₁ W) + W.π₀ * t) := by
  obtain ⟨hπ, hsub, ⟨w', hw'⟩, _, _, _, ⟨w, hw⟩, _⟩ := h9
  have hp1 : 1 ≤ PD.p - 1 := by have := PD.hp.two_le; omega
  have hπΔ : ∀ δ ∈ W.DelF, W.γA δ W.π₀ = W.π₀ := hπ
  set g : LetA O n := 1 + (w : LetA O n) * Formalism.MainNotions.DeltaInvariantLattices.Eat E W.π₀ with hgd
  have hg : W.γA W.gam W.π₀ = W.π₀ * g := by
    rw [hgd]
    linear_combination hw

  have hreg : ∀ a : LetA O n, W.π₀ * a = 0 → a = 0 := by
    intro a ha
    rw [hw'] at ha
    exact frame_reg w' _ a ha

  have hgΔ : g ∈ W.AΔ := by
    intro δ hδ
    have : W.π₀ * (W.γA δ g - g) = 0 := by
      have e : W.γA δ (W.π₀ * g) = W.π₀ * g := by
        rw [← hg, frame_γA_comm, hπΔ δ hδ]
      rw [map_mul, hπΔ δ hδ] at e
      rw [mul_sub, e, sub_self]
    exact sub_eq_zero.1 (hreg _ this)

  set s₀ : PowerSeries O := PowerSeries.mk fun k => PowerSeries.coeff (k + 1) (W.γ₀ W.gam PowerSeries.X)
    with hs₀
  have hX : W.γ₀ W.gam PowerSeries.X = PowerSeries.X * s₀ := by
    conv_lhs => rw [PowerSeries.eq_X_mul_shift_add_const (W.γ₀ W.gam PowerSeries.X)]
    rw [(W.γ₀_X W.gam).1, map_zero, add_zero]
  have hs₀c : PowerSeries.constantCoeff s₀ = ((uγ W : Oˣ) : O) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hs₀, PowerSeries.coeff_mk]
    exact (W.γ₀_X W.gam).2
  have hπS : W.γA W.gam letπ = letπ * (fun _ => s₀) := by
    funext i
    simpa [LocWach.γA, letγ, letπ] using hX
  have hkey : (w' : LetA O n) * g = W.γA W.gam (w' : LetA O n) * (fun _ => s₀) ^ (PD.p - 1) := by
    have e : ((1 : (LetA O n)ˣ) : LetA O n) * letπ ^ (PD.p - 1) *
        ((w' : LetA O n) * g - W.γA W.gam (w' : LetA O n) * (fun _ => s₀) ^ (PD.p - 1)) = 0 := by
      have e1 := hg
      conv_lhs at e1 => rw [hw', map_mul, map_pow, hπS, mul_pow]
      conv_rhs at e1 => rw [hw']
      rw [Units.val_one]
      linear_combination -e1
    exact sub_eq_zero.1 (frame_reg 1 _ _ e)
  have hgc : ∀ i, PowerSeries.constantCoeff (g i) = u₁ W := by
    intro i
    have e := congrArg (fun b : LetA O n => PowerSeries.constantCoeff (b i)) hkey
    simp only [Pi.mul_apply, Pi.pow_apply, map_mul, map_pow, hs₀c] at e
    have e2 : PowerSeries.constantCoeff (W.γA W.gam (w' : LetA O n) i) =
        PowerSeries.constantCoeff ((w' : LetA O n) i) := by
      have := frame_const (W.γ₀ W.gam) (W.γ₀_X W.gam).1 ((w' : LetA O n) i)
      simpa [LocWach.γA, letγ] using this
    rw [e2] at e
    have hu : IsUnit (PowerSeries.constantCoeff ((w' : LetA O n) i)) :=
      (w'.isUnit.map (Pi.evalRingHom (fun _ : ZMod n => PowerSeries O) i)).map
        (PowerSeries.constantCoeff (R := O))
    exact hu.mul_left_cancel e

  have hhΔ : g - algebraMap O (LetA O n) (u₁ W) ∈ W.AΔ := W.AΔ.sub_mem hgΔ (W.AΔ.algebraMap_mem _)
  obtain ⟨f, hf, _⟩ := hsub _ hhΔ
  have hπc : ∀ i, PowerSeries.constantCoeff (W.π₀ i) = 0 := by
    intro i
    rw [hw']
    simp only [Pi.mul_apply, Pi.pow_apply, letπ, map_mul, map_pow, PowerSeries.constantCoeff_X]
    rw [zero_pow (by omega), mul_zero]
  have hdiv : ∀ i, (g - algebraMap O (LetA O n) (u₁ W)) i = W.π₀ i *
      PowerSeries.subst (W.π₀ i) (PowerSeries.mk fun k => PowerSeries.coeff (k + 1) (f i)) := by
    intro i
    have hs : PowerSeries.HasSubst (W.π₀ i) := PowerSeries.HasSubst.of_constantCoeff_zero' (hπc i)
    have e := hf i
    rw [PowerSeries.eq_X_mul_shift_add_const (f i), ← PowerSeries.coe_substAlgHom hs, map_add,
      map_mul, PowerSeries.substAlgHom_X] at e
    have hC : PowerSeries.substAlgHom hs (PowerSeries.C (PowerSeries.constantCoeff (f i))) =
        PowerSeries.C (PowerSeries.constantCoeff (f i)) :=
      (PowerSeries.substAlgHom hs).commutes _
    rw [hC] at e
    have e0 := congrArg (PowerSeries.constantCoeff (R := O)) e
    rw [map_add, map_mul, hπc i, zero_mul, zero_add, PowerSeries.constantCoeff_C] at e0
    have e1 : PowerSeries.constantCoeff ((g - algebraMap O (LetA O n) (u₁ W)) i) = 0 := by
      rw [Pi.sub_apply, map_sub, hgc i]
      simp
    rw [e1] at e0
    rw [e, ← e0, map_zero, add_zero, PowerSeries.coe_substAlgHom hs]
  set t : LetA O n := fun i =>
    PowerSeries.subst (W.π₀ i) (PowerSeries.mk fun k => PowerSeries.coeff (k + 1) (f i)) with htd
  have hht : g - algebraMap O (LetA O n) (u₁ W) = W.π₀ * t := by
    funext i
    exact hdiv i
  refine ⟨t, ?_, ?_⟩
  · intro δ hδ
    have : W.π₀ * (W.γA δ t - t) = 0 := by
      have e : W.γA δ (W.π₀ * t) = W.π₀ * t := by
        rw [← hht]
        exact hhΔ δ hδ
      rw [map_mul, hπΔ δ hδ] at e
      rw [mul_sub, e, sub_self]
    exact sub_eq_zero.1 (hreg _ this)
  · rw [hg, ← hht]
    ring
end Formalism.MainNotions.LiftingTheory
