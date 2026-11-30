-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.ArcF.dcrisL_succ_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:11:23.55413+00:00
-- url     : https://prove2.me/submissions/5c5f1325-a88a-4d75-a6ea-1cf9b688c467

import Definitions.hex_c4.hex_24.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfFrame
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_17.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfMembership
import Theorems.hex_bf.hex_1e.Thm_Formalism_MainNotions_UnusedSlot80_ArcF_cmp_smul_letter
import Theorems.hex_96.hex_c8.Thm_Formalism_MainNotions_UnusedSlot80_ArcF_p_ne_zero
import Theorems.hex_b6.hex_ea.Thm_Formalism_MainNotions_UnusedSlot80_ArcF_letter_of_Nl
import Theorems.hex_19.hex_77.Thm_Formalism_MainNotions_UnusedSlot80_ArcF_cmp_mem_letter
import Theorems.hex_0c.hex_fb.Thm_Formalism_MainNotions_UnusedSlot80_ArcF_dcrisL_le_span
import Theorems.hex_e4.hex_e0.Thm_Formalism_MainNotions_UnusedSlot80_ArcF_constantCoeff_q_zero_eq_p
import Theorems.hex_a7.hex_c9.Thm_Formalism_CL_CSharpG_key
import Theorems.hex_8e.hex_24.Thm_Formalism_CL_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_3c.hex_74.Thm_Formalism_MainNotions_UnusedSlot80_ArcC_Nl_le_N
import Theorems.hex_c8.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_sub
import Theorems.hex_81.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_toDV
import Theorems.hex_98.hex_b5.Thm_Formalism_MainNotions_WachCoordinates_Br_Inv1_add
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_7b.hex_23.Thm_P2M_Formalism_MainNotions_UnusedSlot80_PhiPowers__D_pow_letter_b4da422a7ba6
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
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.ArcF
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.UnusedSlot80.PhiPowers TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.UnusedSlot80.ArcF
theorem _root_.solution [NeZero n] (hs : W.s = 1) (T : LocLat G Qp LL O) (h3 : Formalism.MainNotions.DeltaInvariantLattices.p3 W T)
    {M h : ZMod n → ℕ} (h5 : Formalism.MainNotions.DeltaInvariantLattices.p5 W T M h) (i : ZMod n) :
    DcrisL PD T.ρ (W.emb (i + 1)) ≤
      Submodule.span LL ((φVB PD (LL := LL) (V := T.V)) '' (DcrisL PD T.ρ (W.emb i) : Set _)) := by
  refine (dcrisL_le_span W T h3 (i + 1)).trans (Submodule.span_le.2 ?_)
  rintro _ ⟨x, rfl⟩
  set S : Submodule LL (T.V ⊗[Qp] B) :=
    Submodule.span LL ((φVB PD (LL := LL) (V := T.V)) '' (DcrisL PD T.ρ (W.emb i) : Set _)) with hSdef
  have hQ : W.Q = W.q := by simp [LocWach.Q, hs]
  set k : ℕ := M (i + 1) with hk
  have key : ∀ z ∈ Formalism.MainNotions.DeltaInvariantLattices.φspan W T (W.Nl T (i + 1 - 1)),
      (letE (i + 1) : LetA O n) • z = z ∧ W.Q ^ k • z ∈ W.N T ∧
        ∀ hz : W.Q ^ k • z ∈ W.N T, W.cmp T ⟨_, hz⟩ ∈ S := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨w, hw, rfl⟩ := hz
      have hwN : w ∈ W.N T := Formalism.MainNotions.UnusedSlot80.ArcC.Nl_le_N W T _ hw
      have hwl : (letE (i + 1 - 1) : LetA O n) • w = w := letter_of_Nl W T _ hw
      have hφl : (letE (i + 1) : LetA O n) • W.φD T w = W.φD T w := by
        have := φD_pow_letter W T (i + 1 - 1) w hwl 1
        simpa using this
      refine ⟨hφl, h5.1 (i + 1) w hw, fun hz => ?_⟩
      have e := h3.2.2 ⟨w, hwN⟩ k hz
      rw [e]
      refine S.smul_mem _ (Submodule.subset_span ⟨_, cmp_mem_letter W T i hwN ?_, rfl⟩)
      rwa [show i + 1 - 1 = i by ring] at hwl
    | zero =>
      refine ⟨smul_zero _, by rw [smul_zero]; exact (W.N T).zero_mem, fun hz => ?_⟩
      have e : (⟨W.Q ^ k • (0 : W.DD T), hz⟩ : ↥(W.N T)) = 0 := Subtype.ext (by simp)
      rw [e, map_zero]; exact S.zero_mem
    | add z₁ z₂ _ _ h₁ h₂ =>
      refine ⟨by rw [smul_add, h₁.1, h₂.1], by rw [smul_add]; exact (W.N T).add_mem h₁.2.1 h₂.2.1,
        fun hz => ?_⟩
      have e : (⟨W.Q ^ k • (z₁ + z₂), hz⟩ : ↥(W.N T)) = ⟨_, h₁.2.1⟩ + ⟨_, h₂.2.1⟩ :=
        Subtype.ext (by simp [smul_add])
      rw [e, map_add]; exact S.add_mem (h₁.2.2 _) (h₂.2.2 _)
    | smul a z _ h₁ =>
      have hl : (letE (i + 1) : LetA O n) • (W.Q ^ k • z) = W.Q ^ k • z := by rw [smul_comm, h₁.1]
      refine ⟨by rw [smul_comm, h₁.1], by rw [smul_comm]; exact (W.N T).smul_mem a h₁.2.1, fun hz => ?_⟩
      have e : (⟨W.Q ^ k • (a • z), hz⟩ : ↥(W.N T)) =
          ⟨a • (W.Q ^ k • z), (W.N T).smul_mem a h₁.2.1⟩ := Subtype.ext (smul_comm _ _ _)
      rw [e, cmp_smul_letter W T (i + 1) a _ h₁.2.1 hl]
      exact S.smul_mem _ (h₁.2.2 _)
  have hyN : (letE (i + 1) : LetA O n) • (x : W.DD T) ∈ W.N T := (W.N T).smul_mem _ x.2
  have hyl : (letE (i + 1) : LetA O n) • (x : W.DD T) ∈ W.Nl T (i + 1) :=
    ⟨x, x.2, by rw [LinearMap.smul_apply, LinearMap.id_apply]⟩
  have hyl' := letter_of_Nl W T _ hyl
  obtain ⟨-, hmem, hc⟩ := key _ (h5.2.1 (i + 1) _ hyl)
  have e : (⟨W.Q ^ k • (W.Q ^ (h (i + 1)) • ((letE (i + 1) : LetA O n) • (x : W.DD T))), hmem⟩ :
      ↥(W.N T)) = ⟨(W.Q ^ (k + h (i + 1))) • ((letE (i + 1) : LetA O n) • (x : W.DD T)),
        (W.N T).smul_mem _ hyN⟩ := Subtype.ext (by
          change _ • _ • _ = _ • _
          rw [pow_add, mul_smul])
  have hS := hc hmem
  rw [e, cmp_smul_letter W T (i + 1) _ _ hyN hyl'] at hS
  have hcc : PowerSeries.constantCoeff ((W.Q ^ (k + h (i + 1))) (i + 1)) =
      (PD.p : O) ^ (k + h (i + 1)) := by
    rw [hQ, Pi.pow_apply, map_pow]
    show PowerSeries.constantCoeff W.q₀ ^ _ = _
    rw [constantCoeff_q_zero_eq_p]
  rw [hcc, map_pow, map_natCast] at hS
  have h2 := S.smul_mem ((PD.p : LL) ^ (k + h (i + 1)))⁻¹ hS
  rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero _ (p_ne_zero W)), one_smul] at h2
  show W.cmp T ((letE (i + 1) : LetA O n) • x) ∈ S
  exact h2
end Formalism.MainNotions.UnusedSlot80.ArcF
