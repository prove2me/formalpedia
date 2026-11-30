-- Prove2me | solution 1 for Formalism.MainNotions.LowestKTypeMultiplicity.ExFam_of_tensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:36:15.43113+00:00
-- url     : https://prove2.me/submissions/2adf6c93-cc4e-4ba0-b3d0-2c4c82640816

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_e4.hex_89.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactHaarRightInvariantInst
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Theorems.hex_b3.hex_49.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_exDS_UJ
import Theorems.hex_39.hex_fa.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_coef_zero
import Theorems.hex_c1.hex_42.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_dsHpk_of_UJ
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_ad.hex_ff.Thm_Formalism_MainNotions_BesselShellMomentBounds_coef_smul
import Theorems.hex_d5.hex_b3.Thm_Formalism_MainNotions_BesselShellMomentBounds_int_l1_norm_cast_sum_abs
import Theorems.hex_1a.hex_23.Thm_Formalism_MainNotions_BesselShellMomentBounds_jNorm2_smul
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ContDiff
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LowestKTypeMultiplicity
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.BesselShellMomentBounds
attribute [instance] DSPk.i1 DSPk.i2 DSPk.i3
namespace Formalism.MainNotions.LowestKTypeMultiplicity
theorem _root_.solution (D : D7) (Ch Cg Cq : ℝ) (hCg : 1 ≤ Cg) (h18 : Formalism.MainNotions.OnePlaceEstimates.adm18 D) (h18d : Formalism.MainNotions.OnePlaceEstimates.DualTranslationPrinciple D)
    (hU : UnitDich D Ch Cg Cq) : ExFam D Ch Cg Cq := by
  intro L μsec ka b κ p f0 hκ hL hR hsec hf0 hn0
  obtain ⟨P, hP, hDS⟩ := L.hσ
  have hex : ∀ ν : Fin (2 * D.R.rS + D.R.k + 1) → ℤ, ∑ s, |(ν s : ℝ)| ≤ ((D.R.rS + 1) * p : ℕ) →
      ∃ (H' : Type) (_ : NormedAddCommGroup H') (_ : InnerProductSpace ℂ H') (_ : CompleteSpace H')
        (σ' : Mx D.R.k D.R.rS → (H' →L[ℂ] H')), IsDSHpk D.R.k D.R.rS L.ε (L.lam + fun a => (ν a : ℝ)) σ' := by
    intro ν hν
    rw [int_l1_norm_cast_sum_abs] at hν
    have hν' : nat1 ν ≤ (D.R.rS + 1) * p := by exact_mod_cast hν
    by_cases hp : p = 0
    · have h0 : nat1 ν = 0 := by rw [hp] at hν'; omega
      have hz : ν = 0 := by
        funext s
        have h1 : (ν s).natAbs ≤ nat1 ν := Finset.single_le_sum (f := fun s => (ν s).natAbs) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ s)
        have : (ν s).natAbs = 0 := by omega
        simpa using this
      refine ⟨L.Hs, inferInstance, inferInstance, inferInstance, L.σ, ?_⟩
      have : (L.lam + fun a => ((ν a : ℤ) : ℝ)) = L.lam := by funext a; simp [hz]
      rw [this]; exact L.hσ
    · have hp1 : 1 ≤ p := Nat.one_le_iff_ne_zero.2 hp
      have hG : (((D.R.rS + 1) * p : ℕ) : ℝ) < Cg * p * ((2 * D.R.rS + 2 : ℕ) : ℝ) := by
        have hp' : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
        have hr : (0 : ℝ) ≤ (D.R.rS : ℝ) := Nat.cast_nonneg _
        push_cast
        have h1 : (p : ℝ) * (2 * (D.R.rS : ℝ) + 2) ≤ Cg * p * (2 * (D.R.rS : ℝ) + 2) := by
          have : 0 ≤ (p : ℝ) * (2 * (D.R.rS : ℝ) + 2) := by positivity
          nlinarith
        nlinarith
      obtain ⟨H', i1, i2, i3, σ', hσ'⟩ := exDS_UJ D h18 h18d L.ε L.lam L.hlam L.Hs _ hDS ((D.R.rS + 1) * p) _ hG hR.1
        (nat1 ν) hν' ν rfl
      exact ⟨H', i1, i2, i3, _, dsHpk_of_UJ hP hσ'⟩
  have hpk : ∀ ν : Fin (2 * D.R.rS + D.R.k + 1) → ℤ, ∃ pk : DSPk L, (ν = 0 → pk.f = f0) ∧
      (∑ s, |(ν s : ℝ)| ≤ ((D.R.rS + 1) * p : ℕ) →
        IsDSHpk D.R.k D.R.rS L.ε (L.lam + fun a => (ν a : ℝ)) pk.σ ∧ IsKFinCoefH pk.σ pk.f ∧
        (jNorm2 L pk.f μsec = 1 ∨
          ((∀ q : (Fin D.R.rS → ℂ) × ℂ, Formalism.MainNotions.OnePlaceEstimates.InBig L q → L.J pk.f (bigCell D.R.k D.R.rS q.1 (μsec q.2)) = 0) ∧
            ∀ f' : Mx D.R.k D.R.rS → (L.Wq →L[ℂ] L.Wp), IsKFinCoefH pk.σ f' →
              ∀ q : (Fin D.R.rS → ℂ) × ℂ, Formalism.MainNotions.OnePlaceEstimates.InBig L q → L.J f' (bigCell D.R.k D.R.rS q.1 (μsec q.2)) = 0))) := by
    intro ν
    by_cases hz : ν = 0
    · refine ⟨⟨L.Hs, L.σ, f0⟩, fun _ => rfl, fun _ => ⟨?_, hf0, Or.inl hn0⟩⟩
      have : (L.lam + fun a => ((ν a : ℤ) : ℝ)) = L.lam := by funext a; simp [hz]
      rw [this]; exact L.hσ
    · by_cases hν : ∑ s, |(ν s : ℝ)| ≤ ((D.R.rS + 1) * p : ℕ)
      · obtain ⟨H', i1, i2, i3, σ', hσ'⟩ := hex ν hν
        by_cases hall : ∀ f' : Mx D.R.k D.R.rS → (L.Wq →L[ℂ] L.Wp), IsKFinCoefH σ' f' →
            ∀ q : (Fin D.R.rS → ℂ) × ℂ, Formalism.MainNotions.OnePlaceEstimates.InBig L q → L.J f' (bigCell D.R.k D.R.rS q.1 (μsec q.2)) = 0
        · exact ⟨⟨H', σ', fun _ => 0⟩, fun h => absurd h hz, fun _ => ⟨hσ', coef_zero L σ',
            Or.inr ⟨hall _ (coef_zero L σ'), hall⟩⟩⟩
        · push Not at hall
          obtain ⟨f', hf', q, hq, hne⟩ := hall
          obtain ⟨f'', hf'', h0, hT⟩ := hU L μsec ka b κ p hκ hL hR hsec ν hν H' σ' hσ' f' hf' ⟨q, hq, hne⟩
          set N : ℝ := (jNorm2 L f'' μsec).toReal with hN
          have hNpos : 0 < N := ENNReal.toReal_pos h0 hT
          set c : ℂ := (((Real.sqrt N)⁻¹ : ℝ) : ℂ) with hc
          refine ⟨⟨H', σ', fun x => c • f'' x⟩, fun h => absurd h hz, fun _ => ⟨hσ', coef_smul L σ' c f'' hf'', Or.inl ?_⟩⟩
          show jNorm2 L (fun x => c • f'' x) μsec = 1
          rw [jNorm2_smul]
          have e1 : ‖c‖ ^ 2 = N⁻¹ := by
            rw [hc, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hNpos.le]
          rw [e1, ← ENNReal.ofReal_toReal hT, ← hN, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hNpos.ne']
          simp
      · exact ⟨⟨L.Hs, L.σ, f0⟩, fun h => absurd h hz, fun h => absurd h hν⟩
  choose pk hpk0 hpk1 using hpk
  exact ⟨fun ν => (pk ν).H, fun ν => (pk ν).i1, fun ν => (pk ν).i2, fun ν => (pk ν).i3, fun ν => (pk ν).σ,
    fun ν => (pk ν).f, hpk0 0 rfl, fun ν hν => hpk1 ν hν⟩
end Formalism.MainNotions.LowestKTypeMultiplicity
