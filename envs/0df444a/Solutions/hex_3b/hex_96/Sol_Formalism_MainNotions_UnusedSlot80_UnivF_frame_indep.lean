-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.UnivF.frame_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:50:38.011534+00:00
-- url     : https://prove2.me/submissions/617aaae3-6e5d-4940-b5a8-d32375925bb9

import Mathlib
import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_ba.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineMapLemmas
import Definitions.hex_32.hex_e0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeMembershipPolynomialGamma
import Definitions.hex_17.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfMembership
import Definitions.hex_4f.hex_b6.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsobaricMultiplicityOne
import Definitions.hex_77.hex_09.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniversalGeneralOfRestriction
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_sub
import Theorems.hex_81.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_toDV
import Theorems.hex_78.hex_7d.Thm_Formalism_MainNotions_WachCoordinates_Br_letE_mul_self
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_7f.hex_b7.Thm_P2M_Formalism_MainNotions_UnusedSlot80_PhiPowers_smul_mem_N__d009a2eea2f9
import Theorems.hex_6b.hex_24.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2_InN_i_letter_36a932d20617
import Theorems.hex_8b.hex_ab.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2_InN_i_of_ed612b93d57c
import Theorems.hex_5c.hex_91.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2__pow_smul_3413c69221d1
import Theorems.hex_66.hex_ea.Thm_P2M_Formalism_MainNotions_UnusedSlot80_SatPW__A_pow_letE_6113d445d68d
import Theorems.hex_91.hex_a9.Thm_P2M_Formalism_MainNotions_UnusedSlot80_SatPW_letE_mem_A__2af2124665f3
import Theorems.hex_6a.hex_75.Thm_P2M_Formalism_MainNotions_UnusedSlot80_SatPW_linInd___pow_ee705bff1fcb
import Theorems.hex_4e.hex_73.Thm_P2M_Formalism_MainNotions_UnusedSlot80_SatW_smul_mem_N__dcd61c9ecbaa
import Theorems.hex_23.hex_98.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___417418e50408
import Theorems.hex_5f.hex_a6.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___f83d68b98850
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
attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.DV.d_sub
attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.DV.d_toDV
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_cuts
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_ell
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
attribute [local simp] P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___417418e50408
attribute [local simp] P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___f83d68b98850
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
open Module Submodule
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.UnivF
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module TensorProduct Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.WachCoordinates.Br
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.UnusedSlot80.UnivF
theorem _root_.solution (T : LocLat G Qp LL O) (hT : IsCrys PD T.ρ) (hs : W.s = 1)
    (hmod : Formalism.MainNotions.DeltaInvariantLattices.wachModuleOverLetters W T W.π₀) (hq : IsUnit (algebraMap (LetA O n) W.EE W.q)) (c' : ZMod n)
    {d : ℕ} (b : Fin d → W.DD T) (hb : Formalism.MainNotions.LiftingTheory.IsFrameΔ W T c' b) (e : ℕ)
    (γ : Fin d → LetA O n) (h : ∑ m, γ m • ((W.φD T) ^ e) (b m) = 0) :
    ∀ m, γ m * letE (c' + (e : ZMod n)) = 0 := by
  obtain ⟨⟨r, Bb, hB, huniq, hΔ⟩, -⟩ := hmod
  have hli := Formalism.MainNotions.UnusedSlot80.SatPW.linInd_φ_pow W T hT hs Bb hB huniq hq e
  choose α hα hbα using fun m => hΔ (b m) (hb.1 m).1
  have hBc : ∀ j, Formalism.MainNotions.LiftingTheory.InNΔi W T c' ((letE c' : LetA O n) • Bb j) := by
    intro j
    refine Relay2.InNΔi_of W T c' (Formalism.MainNotions.UnusedSlot80.SatW.smul_mem_NΔ W T
      (Formalism.MainNotions.UnusedSlot80.SatPW.letE_mem_AΔ W c') (hB j)) ?_
    rw [smul_smul, letE_mul_self]
  choose β hβ hBβ using fun j => (hb.2 _ (hBc j)).exists

  have hcomp : ∀ m m'', letE c' * ∑ j, α m j * β j m'' =
      if m'' = m then (letE c' : LetA O n) else 0 := by
    intro m
    have hbm : b m = ∑ m', (letE c' * ∑ j, α m j * β j m') • b m' := by
      have h1 : b m = (letE c' : LetA O n) • b m := (Relay2.InNΔi_letter W T c' (hb.1 m)).symm
      conv_lhs => rw [h1, hbα m, Finset.smul_sum]
      simp only [smul_comm (letE c' : LetA O n) (α m _), hBβ, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m' _ => ?_
      rw [Finset.mul_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      linear_combination (-(α m j)) * (hβ j m').2
    have hc1 : ∀ m', (letE c' * ∑ j, α m j * β j m') ∈ W.AΔ ∧
        letE c' * (letE c' * ∑ j, α m j * β j m') = letE c' * ∑ j, α m j * β j m' := by
      intro m'
      refine ⟨W.AΔ.mul_mem (Formalism.MainNotions.UnusedSlot80.SatPW.letE_mem_AΔ W c')
        (W.AΔ.sum_mem fun j _ => W.AΔ.mul_mem (hα m j) (hβ j m').1), ?_⟩
      rw [← mul_assoc, letE_mul_self]
    have hc2 : ∀ m', (if m' = m then (letE c' : LetA O n) else 0) ∈ W.AΔ ∧
        letE c' * (if m' = m then (letE c' : LetA O n) else 0) =
          if m' = m then (letE c' : LetA O n) else 0 := by
      intro m'
      split_ifs
      · exact ⟨Formalism.MainNotions.UnusedSlot80.SatPW.letE_mem_AΔ W c', letE_mul_self _⟩
      · exact ⟨W.AΔ.zero_mem, mul_zero _⟩
    have hbm2 : b m = ∑ m', (if m' = m then (letE c' : LetA O n) else 0) • b m' := by
      rw [Finset.sum_eq_single m (fun m' _ hm' => by simp [hm']) (by simp), if_pos rfl]
      exact (Relay2.InNΔi_letter W T c' (hb.1 m)).symm
    have := (hb.2 (b m) (hb.1 m)).unique ⟨hc1, hbm⟩ ⟨hc2, hbm2⟩
    exact fun m'' => congrFun this m''

  have hcoef : ∀ j, ∑ m, γ m * (W.φA ^ e) (α m j) = 0 := by
    have h2 : ∑ j, (∑ m, γ m * (W.φA ^ e) (α m j)) • ((W.φD T) ^ e) (Bb j) = 0 := by
      rw [← h]
      simp only [hbα, map_sum, Relay2.φpow_smul, Finset.smul_sum, Finset.sum_smul, smul_smul]
      rw [Finset.sum_comm]
    have h3 : ∑ j, algebraMap (LetA O n) W.EE (∑ m, γ m * (W.φA ^ e) (α m j)) •
        ((W.φD T) ^ e) (Bb j) = 0 := by
      simpa only [algebraMap_smul] using h2
    intro j
    have := Fintype.linearIndependent_iff.1 hli _ h3 j
    exact W.EE_inj (by rw [this, map_zero])
  intro m''
  have h4 : ∑ j, (∑ m, γ m * (W.φA ^ e) (α m j)) * (W.φA ^ e) (β j m'') = 0 := by
    simp only [hcoef, zero_mul, Finset.sum_const_zero]
  have h5 : ∑ m, γ m * (W.φA ^ e) (∑ j, α m j * β j m'') = 0 := by
    rw [← h4]
    simp only [map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => ?_
    ring
  have h6 := congrArg (fun z => (W.φA ^ e) (letE c' : LetA O n) * z) h5
  simp only [mul_zero, Finset.mul_sum] at h6
  have h7 : ∀ m, (W.φA ^ e) (letE c' : LetA O n) * (γ m * (W.φA ^ e) (∑ j, α m j * β j m'')) =
      γ m * (W.φA ^ e) (if m'' = m then (letE c' : LetA O n) else 0) := by
    intro m
    rw [← hcomp m m'', map_mul]
    ring
  simp only [h7] at h6
  rw [Finset.sum_eq_single m'' (fun m _ hm => by simp [Ne.symm hm]) (by simp), if_pos rfl,
    Formalism.MainNotions.UnusedSlot80.SatPW.φA_pow_letE] at h6
  exact h6
end Formalism.MainNotions.UnusedSlot80.UnivF
