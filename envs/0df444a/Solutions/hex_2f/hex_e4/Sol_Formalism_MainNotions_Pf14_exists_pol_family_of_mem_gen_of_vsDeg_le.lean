-- Prove2me | solution 1 for Formalism.MainNotions.Pf14.exists_pol_family_of_mem_gen_of_vsDeg_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:47:49.474069+00:00
-- url     : https://prove2.me/submissions/29f427bd-5c96-4f17-9063-c320521599ad

import Definitions.hex_95.hex_e5.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_LeviInductionForms
import Definitions.hex_ad.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ExistsPolFamilyOfMemGenOfVsDegLe
import Theorems.hex_5d.hex_ee.Thm_Formalism_MainNotions_Pf14_seg_SyS
import Theorems.hex_1e.hex_5d.Thm_Formalism_MainNotions_Pf14_sb_surj
import Theorems.hex_bb.hex_a9.Thm_Formalism_MainNotions_Pf14_sb_SPtrue
import Theorems.hex_99.hex_73.Thm_Formalism_MainNotions_Pf14_sb_multideg
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7e.hex_d3.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bc_IT_mul
import Theorems.hex_81.hex_52.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_hasMultideg_iff_weighted_homog
import Theorems.hex_86.hex_99.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inA_iff_inWj0
import Theorems.hex_09.hex_f0.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inWPow_zero_mul
import Theorems.hex_00.hex_1c.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inWj_map
import Theorems.hex_10.hex_a0.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inWj_zero
import Theorems.hex_38.hex_e0.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_weight_eq_normal_degree
import Theorems.hex_bb.hex_dd.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_weighted_component_substitute_comm
import Theorems.hex_57.hex_af.Thm_Formalism_MainNotions_G_symbolGeneratorData_IT_hom
import Theorems.hex_f3.hex_63.Thm_Formalism_MainNotions_G_symbolGeneratorData_SyS_mul
import Theorems.hex_d3.hex_85.Thm_Formalism_MainNotions_G_symbolGeneratorData_SyS_of_Sy
import Theorems.hex_43.hex_81.Thm_Formalism_MainNotions_G_symbolGeneratorData_SyS_prod
import Theorems.hex_06.hex_0e.Thm_Formalism_MainNotions_G_symbolGeneratorData_core
import Theorems.hex_d4.hex_bf.Thm_Formalism_MainNotions_G_symbolGeneratorData_fixed_symbol_factor_integral
import Theorems.hex_b2.hex_a7.Thm_Formalism_MainNotions_G_symbolGeneratorData_hom_iff
import Theorems.hex_1c.hex_95.Thm_Formalism_MainNotions_G_symbolGeneratorData_inWj_compN
import Theorems.hex_8a.hex_f2.Thm_Formalism_MainNotions_G_symbolGeneratorData_mn_DkQ_IT
import Theorems.hex_7e.hex_05.Thm_Formalism_MainNotions_Pf14_SyS_compZ
import Theorems.hex_2c.hex_28.Thm_Formalism_MainNotions_Pf14_normDeg_eq_vsDeg
import Theorems.hex_31.hex_ed.Thm_Formalism_MainNotions_Pf14_sum_comp_range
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
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData
variable {p n' r K : ℕ} [Fact p.Prime] [NeZero n'] [NeZero r] [NeZero K] {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra (WF p n') O] (X : Ctx p n' r K O)
local notation "PP" => MvPolynomial (TV n' (r + K)) (KK O)
namespace Formalism.MainNotions.Pf14
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hW1 : GeneratorSpanInclusion) (hW2 : GeneratorImageIsSymbol) (hMon : RestMon) (c' : ℕ)
    (mg : ℤ → ℤ → ℤ) (th o : ℤ → ℤ → ℝ) (hmg : ∀ j x, 0 ≤ mg j x) (d0 E' dTop : Fin n' → ℕ)
    (hd : ∀ s, d0 s + E' s = dTop s) (hd0 : ∀ s, s ∉ X.Fr.TT → d0 s = 0)
    (hE : HasMultideg (SPtrue p n' O X.Fr X.hH.2.2.1 X.g c' X.Q) E')
    (P : RRing O n' (r + K)) (hP : P ∈ Gen O p K X.Fr (fun j => XX' O r K X.Fr j (mg j) (th j) (o j)) d0)
    (T : ℕ) (hT : ∀ mm ∈ P.support, vsDeg mm ≤ T) :
    ∃ Fs : ℕ → ↥((Pol (KK O) (ι := Fin n') (r + K) dTop).restrictScalars O),
      (∀ o, HasMultideg (X.sb (Fs o : PP)) dTop ∧ InWj X.S.w (X.sb (Fs o : PP)) 0 ∧
        Realisable p n' X.S.w n' r X.g c' o (X.sb (Fs o : PP))) ∧
      ∑ o ∈ Finset.range (T + 1), X.sb (Fs o : PP) =
        MvPolynomial.map (algebraMap O (KK O)) P * X.sb (SPtrue p n' O X.Fr X.hH.2.2.1 X.g c' X.Q) := by
  obtain ⟨x, hx, l, hl, hPe, hPd⟩ := hP

  set Tt : PP := MvPolynomial.map (algebraMap O (KK O)) P * X.sb (SPtrue p n' O X.Fr X.hH.2.2.1 X.g c' X.Q) with hTt
  have hH0 : bc_IT X.Fr (X.fixedSymbolFactor c' * X.DkQ) := bc_IT_mul (fixed_symbol_factor_integral X c') (mn_DkQ_IT X)
  have hmdP : HasMultideg (MvPolynomial.map (algebraMap O (KK O)) P) d0 := by
    unfold HasMultideg Pol
    rw [mem_restrictSupport_iff]
    intro m hm
    unfold RRdeg at hPd
    rw [mem_restrictSupport_iff] at hPd
    exact hPd (Finset.mem_coe.2 (support_map_subset _ _ (Finset.mem_coe.1 hm)))
  have hmdT : HasMultideg Tt dTop := by
    have h1 := (hasMultideg_iff_weighted_homog _ _).1 hmdP
    have h2 := (hasMultideg_iff_weighted_homog _ _).1 (sb_multideg X hE)
    have h3 := h1.mul h2
    have e : d0 + E' = dTop := funext hd
    rw [e] at h3
    exact (hasMultideg_iff_weighted_homog _ _).2 h3
  have hintT : InWj X.S.w Tt 0 := by
    rw [hTt, sb_SPtrue]
    obtain ⟨h0, _, _, e0⟩ := hH0
    rw [e0]
    exact inWPow_zero_mul (inWj_map _) (inWj_map _)
  have hwtT : ∀ m ∈ Tt.support, Finsupp.weight (normalVariableWeight n' (r + K) r) m ≤ T := by
    intro m hm
    rw [hTt, sb_SPtrue] at hm
    have hm' := MvPolynomial.support_mul _ _ hm
    obtain ⟨m1, h1, m2, h2, rfl⟩ := Finset.mem_add.1 hm'
    rw [map_add, IT_hom hH0 (mem_support_iff.1 h2), add_zero, weight_eq_normal_degree, normDeg_eq_vsDeg]
    exact hT m1 (support_map_subset _ _ h1)

  have hreal : ∀ o, Realisable p n' X.S.w n' r X.g c' o (weightedHomogeneousComponent (normalVariableWeight n' (r + K) r) o Tt) := by
    intro o
    by_cases hP0 : P = 0
    · have : Tt = 0 := by rw [hTt, hP0, map_zero, zero_mul]
      rw [this, map_zero]
      refine ⟨0, (inA_iff_inWj0 (w := X.S.w) _).2 (inWj_zero 0), fun d' _ => Submodule.zero_mem _, ?_, ?_⟩
      · rw [map_zero, mul_zero, sub_zero]; exact inWj_zero _
      · intro g' _ _
        show InWj X.S.w (subst p n' O X.S.w n' r g' 0) (o + c')
        rw [map_zero]; exact inWj_zero _
    ·
      have hlT : ∀ v ∈ l.support, v.1 ∈ X.Fr.TT := by
        intro v hv
        by_contra hvT
        have hA0 : (∏ j ∈ Finset.range X.Fr.J, phSeg O K p X.Fr (j : ℤ) (x j)) ≠ 0 := by
          intro h0
          exact hP0 (by rw [hPe, h0, zero_mul])
        obtain ⟨m1, hm1⟩ := MvPolynomial.support_nonempty.2 hA0
        have hmem : m1 + l ∈ P.support := by
          rw [mem_support_iff, hPe, coeff_mul_monomial, mul_one]
          exact mem_support_iff.1 hm1
        unfold RRdeg at hPd
        rw [mem_restrictSupport_iff] at hPd
        have h3 := hPd (Finset.mem_coe.2 hmem) v.1
        rw [hd0 v.1 hvT] at h3
        have h4 := (Finset.sum_eq_zero_iff.1 h3) v.2 (Finset.mem_univ _)
        have h5 : l v = 0 := by
          have : (m1 + l) (v.1, v.2) = m1 v + l v := rfl
          omega
        exact (Finsupp.mem_support_iff.1 hv) h5
      obtain ⟨om, hom⟩ := hMon p n' r K O X l hl hlT
      set Sg : PP := ∏ j ∈ Finset.range X.Fr.J, MvPolynomial.map (algebraMap O (KK O)) (phSeg O K p X.Fr (j : ℤ) (x j))
        with hSg
      have hSgS : Sg ∈ X.SyS := SyS_prod _ _ fun j _ => seg_SyS X hW1 hW2 (j : ℤ) _ _ _ (hmg _) (hx _)
      have hZ : monomial l 1 * X.DkQ * Sg ∈ X.SyS := SyS_mul (SyS_of_Sy hom) hSgS
      have hTe : Tt = (monomial l 1 * X.DkQ * Sg) * X.fixedSymbolFactor c' := by
        rw [hTt, sb_SPtrue, hPe, map_mul, map_monomial, map_one, map_prod, ← hSg]
        ring
      obtain ⟨FinalForm, hZo, hZe⟩ := SyS_compZ (IT_hom (fixed_symbol_factor_integral X c')) hZ o
      rw [hTe, hZe]
      refine core X D c' o _ FinalForm 0 hZo (inWj_zero 0) (by rw [mul_zero, add_zero]) ?_
      rw [← hZe, hom_iff]
      exact weightedHomogeneousComponent_isWeightedHomogeneous _ _

  have hpre : ∀ o, ∃ Fo : ↥((Pol (KK O) (ι := Fin n') (r + K) dTop).restrictScalars O),
      X.sb (Fo : PP) = weightedHomogeneousComponent (normalVariableWeight n' (r + K) r) o Tt := by
    intro o
    obtain ⟨F0, hF0⟩ := sb_surj X (weightedHomogeneousComponent (normalVariableWeight n' (r + K) r) o Tt)
    have hmo : IsWeightedHomogeneous (coordinatePositionWeight n' (r + K)) (weightedHomogeneousComponent (normalVariableWeight n' (r + K) r) o Tt) dTop := by
      intro m hm
      rw [coeff_weightedHomogeneousComponent] at hm
      split_ifs at hm with h1
      · exact (hasMultideg_iff_weighted_homog _ _).1 hmdT hm
      · exact absurd rfl hm
    refine ⟨⟨weightedHomogeneousComponent (coordinatePositionWeight n' (r + K)) dTop F0,
      (hasMultideg_iff_weighted_homog _ _).2 (weightedHomogeneousComponent_isWeightedHomogeneous _ _)⟩, ?_⟩
    show X.sb (weightedHomogeneousComponent (coordinatePositionWeight n' (r + K)) dTop F0) = _
    unfold Ctx.sb at hF0 ⊢
    rw [← weighted_component_substitute_comm, hF0, hmo.weightedHomogeneousComponent_same]
  choose Fs hFs using hpre
  refine ⟨Fs, fun o => ?_, ?_⟩
  · rw [hFs o]
    refine ⟨?_, inWj_compN o hintT, hreal o⟩
    rw [hasMultideg_iff_weighted_homog]
    intro m hm
    rw [coeff_weightedHomogeneousComponent] at hm
    split_ifs at hm with h1
    · exact (hasMultideg_iff_weighted_homog _ _).1 hmdT hm
    · exact absurd rfl hm
  · simp only [hFs]
    exact sum_comp_range _ Tt T hwtT
end Formalism.MainNotions.Pf14
