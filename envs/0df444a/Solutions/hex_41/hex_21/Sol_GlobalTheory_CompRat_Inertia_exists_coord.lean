-- Prove2me | solution 1 for GlobalTheory.CompRat.Inertia.exists_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:27:50.406379+00:00
-- url     : https://prove2.me/submissions/27b11e90-345b-490a-a5b0-7f5ca33ada8c

import Mathlib
import Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
import Definitions.hex_0b.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MkLeContinuumOfDenseRange
import Definitions.hex_5b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MulPowTwoLeTripleProdOfGe
import Definitions.hex_3e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsGoodReductionAlgebraicWeierstrassModel
import Definitions.hex_ac.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralJAndAlgebraicData
import Definitions.hex_ad.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LatticeDeterminedByInvariants
import Definitions.hex_af.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRingEquiv
import Theorems.hex_1a.hex_55.Thm_GlobalTheory_CompRat_Inertia_exists_ringEquiv
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_57.hex_c0.Thm_GlobalTheory_CurveAlgebraic_weierstrassP_mem
import Theorems.hex_0f.hex_c4.Thm_GlobalTheory_IsHomothetic_weierstrassP_mul
import Theorems.hex_4a.hex_b7.Thm_GlobalTheory_MomOne_TorsionReduction_torsion_integral_and_distinct
import Theorems.hex_a7.hex_c3.Thm_GlobalTheory_MomOne_exists_model
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
import Theorems.hex_a1.hex_87.Thm_P2M_GlobalTheory_IsHomothetic_g__eq_8571fef95872
import Theorems.hex_c3.hex_3a.Thm_P2M_GlobalTheory_IsHomothetic_g__eq_dbfeb170147e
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
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk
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
open NumberField IsDedekindDomain GlobalTheory.MomOne PeriodPair
open GlobalTheory GlobalTheory.CompRat GlobalTheory.CompRat.Inertia
namespace GlobalTheory.CompRat.Inertia
theorem _root_.solution {d : ℕ} (hd : d.Prime) (hd' : d % 16 = 7) {L : PeriodPair} (hL : IsOK d L) {p : ℕ} (hp : p.Prime)
    (A : ValuationSubring ℂ) (hA : (p : ℂ) ∈ A.nonunits) {N : ℕ} (hN : ¬ p ∣ N) :
    ∃ (x : ℂ → ℂ) (α β : ℂ), α ≠ 0 ∧ (∀ z, x z = α * ℘[L] z + β) ∧
      (∀ z, (N : ℂ) * z ∈ L.lattice → z ∉ L.lattice → IsAlgebraic ℚ (x z) ∧ x z ∈ A) ∧
      ∀ z z', (N : ℂ) * z ∈ L.lattice → (N : ℂ) * z' ∈ L.lattice → z ∉ L.lattice → z' ∉ L.lattice →
        x z - x z' ∈ A.nonunits → z - z' ∈ L.lattice ∨ z + z' ∈ L.lattice := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨ι, hι⟩ := exists_ringEquiv p A hA
  obtain ⟨M, rfl, rfl, hM, h₁, h₂, h₃, h₄, h₆⟩ := exists_model d p ι L hd hd' hL
  obtain ⟨t1, t2⟩ := TorsionReduction.torsion_integral_and_distinct p M N hM
    ((Nat.Prime.coprime_iff_not_dvd hp).2 hN).symm
  have hN0 : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; exact hN (dvd_zero _))
  let K := algebraicClosure ℚ ℂ_[p]
  have tr : ∀ y : ℂ, M.ι y ∈ K → y ∈ algebraicClosure ℚ ℂ := fun y hy =>
    mem_algebraicClosure_iff.2 ((isAlgebraic_algHom_iff (M.ι : ℂ →+* ℂ_[p]).toRatAlgHom M.ι.injective).1
      (mem_algebraicClosure_iff.1 hy))
  let W₀ : WeierstrassCurve K := ⟨⟨_, mem_algebraicClosure_iff.2 h₁⟩, ⟨_, mem_algebraicClosure_iff.2 h₂⟩,
    ⟨_, mem_algebraicClosure_iff.2 h₃⟩, ⟨_, mem_algebraicClosure_iff.2 h₄⟩, ⟨_, mem_algebraicClosure_iff.2 h₆⟩⟩
  have hW : W₀.map (algebraMap K ℂ_[p]) = M.W := rfl
  have hb : M.W.b₂ ∈ K := by rw [← hW, WeierstrassCurve.map_b₂]; exact W₀.b₂.2
  have h4 : M.W.c₄ ∈ K := by rw [← hW, WeierstrassCurve.map_c₄]; exact W₀.c₄.2
  have h6 : M.W.c₆ ∈ K := by rw [← hW, WeierstrassCurve.map_c₆]; exact W₀.c₆.2
  have hh := isHomothetic_scalePeriods M.L M.c hM.1
  generalize scalePeriods M.L M.c hM.1 = L' at hh
  have g2 : L'.g₂ ∈ algebraicClosure ℚ ℂ := tr _ (by
    rw [hh.g₂_eq, inv_mul_eq_div, ← hM.2.2.2.2.2.2.2.1]
    exact K.div_mem h4 (ofNat_mem K 12))
  have g3 : L'.g₃ ∈ algebraicClosure ℚ ℂ := tr _ (by
    rw [hh.g₃_eq, inv_mul_eq_div, ← hM.2.2.2.2.2.2.2.2]
    exact K.div_mem h6 (ofNat_mem K 216))
  have alg : ∀ z, (N : ℂ) * z ∈ M.L.lattice → z ∉ M.L.lattice → M.x z ∈ algebraicClosure ℚ ℂ := fun z hz hz' => by
    have h := (GlobalTheory.CurveAlgebraic.weierstrassP_mem L' (t := M.c * z) g2 g3 hN0 (by rwa [hh])
      (by rwa [mul_left_comm, hh])).1
    rw [hh.weierstrassP_mul, inv_mul_eq_div] at h
    exact sub_mem h (tr _ (by rw [RingEquiv.apply_symm_apply]; exact K.div_mem hb (ofNat_mem K 12)))
  refine ⟨M.x, (M.c ^ 2)⁻¹, -M.ι.symm (M.W.b₂ / 12), inv_ne_zero (pow_ne_zero _ hM.1), fun z => ?_,
    fun z hz hz' => ?_, fun z z' hz hz' h h' hx => ?_⟩
  · rw [Mdl.x]; ring
  · have ha := mem_algebraicClosure_iff.1 (alg z hz hz')
    exact ⟨ha, (hι _ ha).2 (t1 z hz hz')⟩
  · by_contra hc
    rw [not_or] at hc
    have e := t2 z z' hz hz' h h' hc.2 hc.1
    rw [← map_sub] at e
    rcases (ValuationSubring.mem_nonunits_iff_or A).1 hx with h0 | h0
    · simp [h0] at e
    · exact h0 ((hι _ (mem_algebraicClosure_iff.1 (inv_mem (sub_mem (alg z hz h) (alg z' hz' h'))))).2
        (by rw [map_inv₀, norm_inv, e, inv_one]))
end GlobalTheory.CompRat.Inertia
