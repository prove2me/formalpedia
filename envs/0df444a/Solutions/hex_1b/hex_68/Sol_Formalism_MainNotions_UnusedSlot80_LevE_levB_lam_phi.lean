-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.LevE.levB_lam_phi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:14:54.284279+00:00
-- url     : https://prove2.me/submissions/c24dbd77-992c-4547-ba4c-b2e2e90ac95a

import Definitions.hex_aa.hex_cc.Def_Formalism_SharpRestriction_LevelLetterCocycles_MembershipCriterionOfLevelZero
import Definitions.hex_30.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_MemOfExp
import Definitions.hex_91.hex_3c.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelOneUniformizerCoeffVanish
import Theorems.hex_75.hex_3d.Thm_Formalism_MainNotions_UnusedSlot80_LevE_smulS_map
import Theorems.hex_24.hex_92.Thm_Formalism_MainNotions_UnusedSlot80_LevE_levB_smul
import Theorems.hex_51.hex_97.Thm_Formalism_MainNotions_UnusedSlot80_LevE_resc_resc
import Theorems.hex_24.hex_04.Thm_Formalism_MainNotions_UnusedSlot80_LevE_resc_one
import Theorems.hex_5e.hex_64.Thm_Formalism_MainNotions_UnusedSlot80_LevE_resc_map
import Theorems.hex_6d.hex_9a.Thm_P2M_Formalism_MainNotions_UnusedSlot80_LevE_levB_Q__36b493248ebc
import Theorems.hex_21.hex_9e.Thm_Formalism_MainNotions_UnusedSlot80_LevE_LB_map
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_e4.hex_50.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_LB_resc
import Theorems.hex_dc.hex_dc.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_smulS_mul
import Theorems.hex_8f.hex_89.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_smulS_one
import Theorems.hex_9c.hex_28.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_smulS_rescale
import Theorems.hex_d2.hex_ac.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PStep_congr
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_3e.hex_b5.Thm_Formalism_MainNotions_UnusedSlot80_ArcC_arc_up
import Theorems.hex_89.hex_8f.Thm_Formalism_MainNotions_UnusedSlot80_ArcC_hs_ge
import Theorems.hex_96.hex_c8.Thm_Formalism_MainNotions_UnusedSlot80_ArcF_p_ne_zero
import Theorems.hex_ca.hex_e5.Thm_Formalism_MainNotions_UnusedSlot80_LevC_lam_succ
import Theorems.hex_51.hex_46.Thm_Formalism_MainNotions_UnusedSlot80_LevC_lam_zero
import Theorems.hex_25.hex_66.Thm_Formalism_MainNotions_UnusedSlot80_LevC_q_unit
import Theorems.hex_ef.hex_12.Thm_Formalism_MainNotions_UnusedSlot80_PhiPowers_jumpsLet_of_win
import Theorems.hex_e0.hex_cd.Thm_Formalism_MainNotions_UnusedSlot80_PhiPowers_pow_apply_succ
import Theorems.hex_1f.hex_63.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_Pp_phi
import Theorems.hex_c8.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_sub
import Theorems.hex_81.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_toDV
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LevE
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.N.Pv.LocalLengthBound.Ser TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
    (levB : ∀ T : LocLat G Qp LL O, ZMod n → LL → ↥(W.N T) →+ (ℤ → T.V ⊗[Qp] B))
variable {W levB}
variable [IsDomain O]
namespace Formalism.MainNotions.UnusedSlot80.LevE
theorem _root_.solution (Ti : Comparison₂ W levB) (hs : W.s = 1) (hR : Formalism.MainNotions.UnusedSlot80.ToolsR.RingP W)
    (hp0 : ((PD.p : ℕ) : O) ≠ 0)
    (h5 : ∀ (T : LocLat G Qp LL O) (M h : ZMod n → ℕ), IsCrys PD T.ρ →
      Formalism.MainNotions.DeltaInvariantLattices.JumpsLet W T M h → Formalism.MainNotions.DeltaInvariantLattices.p5 W T M h)
    (A : ArcP n) (hA : A.OK) (c' : ZMod n) (hc' : c' ∈ A.cuts) (T : LocLat G Qp LL O) (hT : Win W A T)
    (y : W.DD T) (hy : Formalism.MainNotions.LiftingTheory.InNΔi W T c' y) :
    ∀ (e : ℕ) (hz : abelian₂ W A (c' + (e : ZMod n)) e • ((W.φD T) ^ e) y ∈ W.N T),
      levB T (c' + (e : ZMod n)) 1 ⟨_, hz⟩ = smulS (W.lev (c' + (e : ZMod n)) 1 (abelian₂ W A (c' + (e : ZMod n)) e))
        (resc ((PD.p : LL) ^ e) (fun k => ((Formalism.WeaklyAdmissibleFiltrations.φVB PD (LL := LL) (V := T.V)) ^ e)
          (levB T c' 1 ⟨y, hy.1.1⟩ k))) := by
  obtain ⟨m₀, hm₀⟩ := Ti.hsupp T c' 1 ⟨y, hy.1.1⟩
  have hp : (PD.p : LL) ≠ 0 := Formalism.MainNotions.UnusedSlot80.ArcF.p_ne_zero W
  intro e
  induction e with
  | zero =>
    intro hz
    have e0 : (⟨abelian₂ W A (c' + ((0 : ℕ) : ZMod n)) 0 • ((W.φD T) ^ 0) y, hz⟩ : ↥(W.N T)) = ⟨y, hy.1.1⟩ :=
      Subtype.ext (by simp [Formalism.MainNotions.UnusedSlot80.LevC.lam_zero])
    have hc0 : c' + ((0 : ℕ) : ZMod n) = c' := by simp
    rw [e0, Formalism.MainNotions.UnusedSlot80.LevC.lam_zero, map_one, pow_zero, resc_one, hc0,
      smulS_one (LB_map _ (fun k hk => hm₀ k hk))]
    funext k; simp
  | succ e ih =>
    intro hz
    have hyP : ((W.φD T) ^ e) y ∈ Pp W T c' e := Formalism.MainNotions.UnusedSlot80.Relay2.Pp_phi W T c' e hy
    obtain ⟨z', hz'N, hz'l, hz'e⟩ := Formalism.MainNotions.UnusedSlot80.ArcC.arc_up W hs hR h5 A hA c' hc' e T hT _ hyP
    rw [one_smul] at hz'e
    set z : W.DD T := abelian₂ W A (c' + (e : ZMod n)) e • ((W.φD T) ^ e) y with hzdef
    have hzN : z ∈ W.N T := by rw [hz'e]; exact hz'N.1
    have hzl : (letE (c' + (e : ZMod n)) : LetA O n) • z = z := by rw [hz'e]; exact hz'l
    have ihz := ih hzN
    set H : ℕ := A.Hs (c' + ((e + 1 : ℕ) : ZMod n)) (e + 1) 0 with hHdef
    obtain ⟨w, hw, w', hww, hw'⟩ := Formalism.MainNotions.UnusedSlot80.LevC.q_unit W hR hp0
    have hp0w : ps W 0 = w' * W.q := by rw [hw, ← mul_assoc, mul_comm w', hww, one_mul]

    have h5T := h5 T _ _ hT.1 (Formalism.MainNotions.UnusedSlot80.PhiPowers.jumpsLet_of_win W A hA T hT)
    have hQ : W.Q = W.q := by simp [LocWach.Q, hs]
    set i : ZMod n := c' + ((e + 1 : ℕ) : ZMod n) with hidef
    have hi1 : i - 1 = c' + (e : ZMod n) := by rw [hidef]; push_cast; ring
    have hzNl : z ∈ W.Nl T (i - 1) := by
      rw [hi1]; exact ⟨z, hzN, by rw [LinearMap.smul_apply, LinearMap.id_apply]; exact hzl⟩
    have hM := h5T.1 i z hzNl
    rw [hQ] at hM
    have hMH : Formalism.MainNotions.UnusedSlot80.PhiPowers.Mw A.G₀ A.S A.η (A.ty i) ≤ H := by
      have := Formalism.MainNotions.UnusedSlot80.ArcC.hs_ge A hA c' hc' (e + 1) (e + 1) (by omega) le_rfl
      rwa [Nat.sub_self] at this
    have hqN : W.q ^ H • W.φD T z ∈ W.N T := by
      obtain ⟨dd, hdd⟩ := Nat.exists_eq_add_of_le hMH
      rw [hdd, pow_add, mul_comm, mul_smul]
      exact (W.N T).smul_mem _ hM
    have e1 : (⟨abelian₂ W A i (e + 1) • ((W.φD T) ^ (e + 1)) y, hz⟩ : ↥(W.N T)) =
        w' ^ H • (⟨W.q ^ H • W.φD T z, hqN⟩ : ↥(W.N T)) := by
      apply Subtype.ext
      show abelian₂ W A i (e + 1) • ((W.φD T) ^ (e + 1)) y = w' ^ H • (W.q ^ H • W.φD T z)
      rw [hidef, Formalism.MainNotions.UnusedSlot80.LevC.lam_succ, Formalism.MainNotions.UnusedSlot80.PhiPowers.pow_apply_succ, smul_smul, hzdef, φD_smulA,
        smul_smul, hp0w]
      unfold Formalism.MainNotions.UnusedSlot80.LevC.LamUp
      congr 1; ring
    have hB := levB_Qφ Ti hs T hT.1 i 1 ⟨0, by simp⟩ ⟨z, hzN⟩ H hqN
    rw [one_pow, hi1, ihz] at hB
    rw [e1, levB_smul W levB Ti.hEq Ti.hsupp, hB]

    obtain ⟨m₀, hm₀⟩ := Ti.hsupp T c' 1 ⟨y, hy.1.1⟩
    set F : ℤ → T.V ⊗[Qp] B := fun k => ((Formalism.WeaklyAdmissibleFiltrations.φVB PD (LL := LL) (V := T.V)) ^ e)
      (levB T c' 1 ⟨y, hy.1.1⟩ k) with hFdef
    have hLB0 : LB m₀ F := LB_map _ (fun k hk => hm₀ k hk)
    set φ1 : T.V ⊗[Qp] B →ₗ[LL] T.V ⊗[Qp] B := Formalism.WeaklyAdmissibleFiltrations.φVB PD (LL := LL) (V := T.V) with hφ1
    set g₀ : PowerSeries LL := W.lev (c' + (e : ZMod n)) 1 (abelian₂ W A (c' + (e : ZMod n)) e) with hg₀
    have s1 : (fun k => φ1 (smulS g₀ (resc ((PD.p : LL) ^ e) F) k)) =
        smulS g₀ (resc ((PD.p : LL) ^ e) (fun k => φ1 (F k))) := by
      rw [← smulS_map φ1 (LB_resc hLB0 _) g₀, ← resc_map φ1 ((PD.p : LL) ^ e) F]
    have hLB2 : LB m₀ (resc ((PD.p : LL) ^ e) (fun k => φ1 (F k))) := LB_resc (LB_map φ1 hLB0) _
    have hLB3 : LB m₀ (resc ((PD.p : LL) ^ (e + 1)) (fun k => φ1 (F k))) := LB_resc (LB_map φ1 hLB0) _
    rw [s1, ← smulS_rescale hLB2 (PD.p : LL) hp g₀, resc_resc, ← pow_succ', ← smulS_mul hLB3,
      ← smulS_mul hLB3]
    have hLam : W.lev (c' + ((e + 1 : ℕ) : ZMod n)) 1 (w' ^ H) * (W.lev i 1 (W.q ^ H) *
        PowerSeries.rescale (PD.p : LL) g₀) = W.lev (c' + ((e + 1 : ℕ) : ZMod n)) 1
          (abelian₂ W A (c' + ((e + 1 : ℕ) : ZMod n)) (e + 1)) := by
      rw [Formalism.MainNotions.UnusedSlot80.LevC.lam_succ, map_mul, map_pow, hg₀]
      unfold Formalism.MainNotions.UnusedSlot80.LevC.LamUp
      rw [Ti.hlevφ _ 1 ⟨0, by simp⟩, one_pow, ← hidef, hi1, hp0w, mul_pow, map_mul, map_pow, map_pow]
      ring
    rw [hLam]
    congr 1
    funext k
    simp only [resc, hFdef, hφ1]
    rw [pow_succ' (Formalism.WeaklyAdmissibleFiltrations.φVB PD (LL := LL) (V := T.V)) e, Module.End.mul_apply]
end Formalism.MainNotions.UnusedSlot80.LevE
