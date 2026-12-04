-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.LevC.step_mpr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T02:01:23.245674+00:00
-- url     : https://prove2.me/submissions/b8544217-5f3a-42b7-bd05-4d12983d99ff

import Definitions.hex_b5.hex_93.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecCritZero
import Definitions.hex_7d.hex_9e.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecCritAll
import Theorems.hex_a7.hex_c9.Thm_Formalism_CL_CSharpG_key
import Theorems.hex_8e.hex_24.Thm_Formalism_CL_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c4.hex_74.Thm_Formalism_MainNotions_UnusedSlot80_ArcC_arc_sat
import Theorems.hex_3e.hex_b5.Thm_Formalism_MainNotions_UnusedSlot80_ArcC_arc_up
import Theorems.hex_89.hex_8f.Thm_Formalism_MainNotions_UnusedSlot80_ArcC_hs_ge
import Theorems.hex_c7.hex_2d.Thm_Formalism_MainNotions_UnusedSlot80_ArcF_inFr_lE
import Theorems.hex_30.hex_83.Thm_Formalism_MainNotions_UnusedSlot80_LevC_Ctx_hCA
import Theorems.hex_81.hex_1d.Thm_Formalism_MainNotions_UnusedSlot80_LevC_cop_lamUp
import Theorems.hex_4f.hex_ce.Thm_Formalism_MainNotions_UnusedSlot80_LevC_crt
import Theorems.hex_ce.hex_f3.Thm_Formalism_MainNotions_UnusedSlot80_LevC_dvO_succ
import Theorems.hex_08.hex_25.Thm_Formalism_MainNotions_UnusedSlot80_LevC_dvO_zero_high
import Theorems.hex_be.hex_49.Thm_Formalism_MainNotions_UnusedSlot80_LevC_filS_succ
import Theorems.hex_df.hex_96.Thm_Formalism_MainNotions_UnusedSlot80_LevC_hs_succ
import Theorems.hex_f7.hex_3a.Thm_Formalism_MainNotions_UnusedSlot80_LevC_inFNc_add
import Theorems.hex_e0.hex_b3.Thm_Formalism_MainNotions_UnusedSlot80_LevC_inFNc_smul
import Theorems.hex_a8.hex_46.Thm_Formalism_MainNotions_UnusedSlot80_LevC_inFNc_sum
import Theorems.hex_7d.hex_79.Thm_Formalism_MainNotions_UnusedSlot80_LevC_inFNc_zero
import Theorems.hex_fc.hex_3e.Thm_Formalism_MainNotions_UnusedSlot80_LevC_inFr_mulA
import Theorems.hex_7e.hex_33.Thm_Formalism_MainNotions_UnusedSlot80_LevC_lA_mem
import Theorems.hex_89.hex_6a.Thm_Formalism_MainNotions_UnusedSlot80_LevC_lE_eq
import Theorems.hex_76.hex_ff.Thm_Formalism_MainNotions_UnusedSlot80_LevC_lE_mul
import Theorems.hex_ca.hex_e5.Thm_Formalism_MainNotions_UnusedSlot80_LevC_lam_succ
import Theorems.hex_8e.hex_b8.Thm_Formalism_MainNotions_UnusedSlot80_LevC_mem_of_sec_eq
import Theorems.hex_83.hex_5d.Thm_Formalism_MainNotions_UnusedSlot80_LevC_mono_lift
import Theorems.hex_9c.hex_90.Thm_Formalism_MainNotions_UnusedSlot80_LevC_repVV_smul
import Theorems.hex_66.hex_3b.Thm_Formalism_MainNotions_UnusedSlot80_LevC_repVV_sum
import Theorems.hex_b2.hex_32.Thm_Formalism_MainNotions_UnusedSlot80_LevC_repVV_zero
import Theorems.hex_f2.hex_e6.Thm_Formalism_MainNotions_UnusedSlot80_LevC_secIn_mulA
import Theorems.hex_94.hex_ad.Thm_Formalism_MainNotions_UnusedSlot80_LevC_transport
import Theorems.hex_86.hex_00.Thm_Formalism_MainNotions_UnusedSlot80_LevC_up1
import Theorems.hex_b4.hex_d6.Thm_Formalism_MainNotions_UnusedSlot80_LevR_transport
import Theorems.hex_76.hex_72.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_inMultiple_smul
import Theorems.hex_8a.hex_24.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_inMultiple_sum
import Theorems.hex_0b.hex_56.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_inMultiple_zero
import Theorems.hex_27.hex_c7.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_lA_mem
import Theorems.hex_c8.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_sub
import Theorems.hex_81.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_toDV
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_95.hex_8e.Thm_P2M_Formalism_MainNotions_UnusedSlot80_ArcC_lam_mem_A__201674a60459
import Theorems.hex_a0.hex_71.Thm_P2M_Formalism_MainNotions_UnusedSlot80_ArcF__VB_inj_5aeb14d3b3f7
import Theorems.hex_8d.hex_66.Thm_P2M_Formalism_MainNotions_UnusedSlot80_LevC__E_lE_d82f91a63322
import Theorems.hex_d3.hex_04.Thm_P2M_Formalism_MainNotions_UnusedSlot80_LevC_pOfSec__af511664a65e
import Theorems.hex_f6.hex_7d.Thm_P2M_Formalism_MainNotions_UnusedSlot80_PhiPowers_ps_mem_A__f9d601f1e702
import Theorems.hex_0e.hex_7d.Thm_P2M_Formalism_MainNotions_UnusedSlot80_ToolsR___A__460f1b0d830e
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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LevC
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
open Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.UnusedSlot80.PhiPowers
variable [IsDomain O] [NeZero n]
variable {W}
namespace Formalism.MainNotions.UnusedSlot80.LevC
theorem _root_.solution (C : Ctx W) (A : ArcP n) (hA : A.OK) (c' : ZMod n) (hc' : c' ∈ A.cuts)
    (T : LocLat G Qp LL O) (hT : Win W A T) {d : ℕ} (b : Fin d → W.DD T) (sol : Fin d → ℕ → Fin d → LL)
    (hb : IsHor W T c' b sol) (e : ℕ) (IH : Formalism.MainNotions.UnusedSlot80.ArcC.SecCrit W A c' e T d b sol)
    (h0 : SecCrit0 A c' e T b sol) (x : W.DD T) (k : ℕ) (f : Fin d → W.EE)
    (hxP : InFP W T c' (e + 1) 1 (abelian₂ W A (c' + ((e + 1 : ℕ) : ZMod n)) (e + 1) • x))
    (hrep : RepVV W T c' (e + 1) (A.M PD.p) (abelian₂ W A (c' + ((e + 1 : ℕ) : ZMod n)) (e + 1)) b sol
      (lA W ^ k • x) f)
    (hfr : ∀ m, InFr W (c' + ((e + 1 : ℕ) : ZMod n)) 1 (abelian₂ W A (c' + ((e + 1 : ℕ) : ZMod n)) (e + 1)) (f m))
    (κ : ℕ) (hS : SecIn W (c' + ((e + 1 : ℕ) : ZMod n)) (e + 1) (condNN W T (c' + ((e + 1 : ℕ) : ZMod n)) (e + 1) b)
      fun m => lE W κ * f m) :
    InFNc W T (c' + ((e + 1 : ℕ) : ZMod n)) 1 x := by
  set a : ZMod n := c' + (e : ZMod n) with hadef
  have ha' : c' + ((e + 1 : ℕ) : ZMod n) = a + 1 := by rw [hadef]; push_cast; ring
  set a' : ZMod n := c' + ((e + 1 : ℕ) : ZMod n) with ha'def
  set H : ℕ := A.Hs a' (e + 1) 0 with hHdef
  set U : LetA O n := LamUp W A c' e with hUdef
  set Λ' : LetA O n := abelian₂ W A a' (e + 1) with hΛ'def
  have hUΔ : U ∈ W.AΔ := Formalism.MainNotions.UnusedSlot80.ToolsR.φ_AΔ (Formalism.MainNotions.UnusedSlot80.ArcC.lam_mem_AΔ W C.hR.1 A _ e)
  have hp0Δ : ps W 0 ∈ W.AΔ := ps_mem_AΔ W C.hR.1 0
  have hS' := hS
  obtain ⟨I, g, c₀, α, hg, hF⟩ := hS
  set N : ℕ := H + ∑ i, (-(α i 0)).toNat with hNdef
  obtain ⟨m₀, u₀, hu₀, u₁, hu₁, hl, ⟨r₀, hr₀, hu₀e⟩, ⟨s₁, hs₁, hu₁e⟩⟩ :=
    crt W (W.AΔ.mul_mem C.hR.1 (W.AΔ.pow_mem hUΔ 2)) (W.AΔ.pow_mem hp0Δ N) (cop_lamUp W C.hR C.hp0 A c' e N)

  have hx0 : InFNc W T a' 1 (u₀ • x) := by
    have hz : InFP W T c' (e + 1) 1 (Λ' • (u₀ • x)) := by
      rw [smul_comm]; exact Formalism.MainNotions.UnusedSlot80.Relay2.inMultiple_smul W T c' (e + 1) _ hu₀ hxP
    have hrep0 := repVV_smul W T c' (e + 1) _ _ b sol _ f hu₀ hrep
    rw [smul_comm] at hrep0
    have hfr0 : ∀ m, InFr W a' (W.π₀ * U) (ps W 0 ^ H) (algebraMap (LetA O n) W.EE u₀ * f m) := by
      intro m
      obtain ⟨t, ht, hft⟩ := hfr m
      refine ⟨r₀ * t, W.AΔ.mul_mem hr₀ ht, ?_⟩
      rw [hΛ'def, lam_succ] at hft
      rw [hu₀e]
      simp only [map_mul, map_pow, map_one] at hft ⊢
      linear_combination (algebraMap (LetA O n) W.EE W.π₀ * algebraMap (LetA O n) W.EE U *
        algebraMap (LetA O n) W.EE r₀) * hft
    refine (h0 (u₀ • x) k _ hz hrep0 hfr0).2 ⟨κ, ?_⟩
    have := secIn_mulA W hS' hu₀
    convert this using 1
    funext m; ring

  have hMH : Mw A.G₀ A.S A.η (A.ty (a + 1)) ≤ H := by
    have := Formalism.MainNotions.UnusedSlot80.ArcC.hs_ge A hA c' hc' (e + 1) (e + 1) (by omega) le_rfl
    rw [Nat.sub_self, ← ha'def, ha'] at this
    rw [hHdef, ha']; exact this
  have key : ∀ i, ∃ (t : ℕ) (z : W.DD T), InFNc W T a' 1 z ∧ InFP W T c' (e + 1) 1 (Λ' • z) ∧
      RepVV W T c' (e + 1) (A.M PD.p) Λ' b sol z
        (fun m => lE W t * (algebraMap (LetA O n) W.EE u₁ * (g i * algebraMap O W.EE (c₀ i m)))) := by
    intro i
    by_cases hci : c₀ i = 0
    · refine ⟨0, 0, inFNc_zero T a', by rw [smul_zero]; exact Formalism.MainNotions.UnusedSlot80.Relay2.inMultiple_zero W T c' (e + 1) _,
        ?_⟩
      convert repVV_zero C A c' (e + 1) T hT.1 b sol hb Λ' using 1
      funext m
      simp [hci]
    · have hα : ∀ s, s < e → -(A.Hs a e s : ℤ) ≤ α i (s + 1) := by
        intro s hs
        by_contra hlt
        push_neg at hlt
        apply hci
        have hcond := (hg i).2 (s + 1) (by omega)
        have hH1 : A.Hs a' (e + 1) (s + 1) = A.Hs a e s := by
          rw [hs_succ, ha', add_sub_cancel_right]
        refine dvO_zero_high W C.hbij C.hinj C.hV C.hs C.h5 A hA c' hc' T hT (C.h3 T hT.1) (C.hmod T hT.1) b hb.1
          (e + 1) (s + 1) (by omega) (-(α i (s + 1))) ?_ (c₀ i) hcond
        rw [hH1]; omega
      have hgi : InId W (a + 1) (e + 1) (α i) (g i) := by rw [← ha']; exact (hg i).1
      have hNi : H + (-(α i 0)).toNat ≤ N := by
        have := Finset.single_le_sum (f := fun j => (-(α j 0)).toNat) (fun j _ => Nat.zero_le _)
          (Finset.mem_univ i)
        omega
      obtain ⟨vv, hvv, g', heq, hId, hFr⟩ := mono_lift W C.hR A a e (α i) (g i) hgi hα N H hNi hs₁
      have hcondE : condNN W T a e b (fun s => α i (s + 1)) (c₀ i) := by
        intro s hs
        have h1 := (hg i).2 (s + 1) (by omega)
        rw [ha', filS_succ, dvO_succ] at h1
        obtain ⟨y, hy, hye⟩ := h1
        rwa [Formalism.MainNotions.UnusedSlot80.ArcF.φVB_inj T hye] at hy
      set F : Fin d → W.EE := fun m => g' * algebraMap O W.EE (c₀ i m) with hFdef
      have hFfr : ∀ m, InFr W a 1 (abelian₂ W A a e) (F m) := fun m => by
        have := inFr_mulA W hFr (W.AΔ.algebraMap_mem (c₀ i m))
        convert this using 1
        show g' * algebraMap O W.EE (c₀ i m) = _
        rw [mul_comm, ← IsScalarTower.algebraMap_apply]
      obtain ⟨κi, y, hyP, hyrep⟩ := pOfSec' W C.hO2 C.hR C.hH C.hCA A c' e (A.M PD.p) T hT.1 b sol hb F hFfr
      have hyN : InFNc W T a 1 y := by
        have hrepy : RepVV W T c' e (A.M PD.p) (abelian₂ W A (c' + (e : ZMod n)) e) b sol (lA W ^ 0 • y)
            (fun m => lE W κi * F m) := by simpa using hyrep
        refine (IH y 0 _ hyP hrepy (fun m => Formalism.MainNotions.UnusedSlot80.ArcF.inFr_lE W (hFfr m) κi)).2 ⟨0, ?_⟩
        refine ⟨1, fun _ => lE W κi * g', fun _ => c₀ i, fun _ s => α i (s + 1),
          fun _ => ⟨Formalism.MainNotions.UnusedSlot80.ArcF.inFr_lE W hId κi, hcondE⟩, fun m => ?_⟩
        simp only [Fin.sum_univ_one, hFdef]
        rw [show lE W 0 = 1 by simp [lE]]
        ring
      have hzN := up1 C T A hA hT a H hMH hvv y hyN
      obtain ⟨hzP, hzrep, -⟩ := transport W C.hR C.hp0 T A c' e (A.M PD.p) b sol y (fun m => lE W κi * F m) hyP hyrep
        (fun m => Formalism.MainNotions.UnusedSlot80.ArcF.inFr_lE W (hFfr m) κi) H le_rfl hvv
      refine ⟨κi, (ps W 0 ^ H * vv) • W.φD T y, by rw [ha']; exact hzN, hzP, ?_⟩
      convert hzrep using 1
      funext m
      rw [hFdef]
      simp only [map_mul W.φE, φE_lE, AlgHom.commutes]
      rw [hu₁e]
      linear_combination (lE W κi * algebraMap O W.EE (c₀ i m)) * heq
  choose t z hzN hzP hzrep using key
  set Tt : ℕ := ∑ i, t i with hTt
  have htle : ∀ i, t i ≤ Tt := fun i =>
    Finset.single_le_sum (f := t) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  have hZrep : RepVV W T c' (e + 1) (A.M PD.p) Λ' b sol (∑ i, lA W ^ (Tt - t i) • z i)
      (fun m => lE W (Tt + κ) * (algebraMap (LetA O n) W.EE u₁ * f m)) := by
    have h1 := repVV_sum C A c' (e + 1) T hT.1 b sol hb Λ' Finset.univ (fun i => lA W ^ (Tt - t i) • z i)
      (fun i m => lE W (Tt - t i) * (lE W (t i) * (algebraMap (LetA O n) W.EE u₁ *
        (g i * algebraMap O W.EE (c₀ i m))))) (fun i _ => by
          have := repVV_smul W T c' (e + 1) _ Λ' b sol _ _ (lA_mem W (Tt - t i)) (hzrep i)
          rwa [← lE_eq] at this)
    convert h1 using 1
    funext m
    simp only [lE_mul]
    have : ∀ i, Tt - t i + t i = Tt := fun i => Nat.sub_add_cancel (htle i)
    simp only [this]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← hF m]
    unfold lE; rw [pow_add]; ring
  have hZN : InFNc W T a' 1 (∑ i, lA W ^ (Tt - t i) • z i) :=
    inFNc_sum T a' _ _ fun i _ => inFNc_smul C.hR.1 T a' (lA_mem W _) (hzN i)
  have hZP : InFP W T c' (e + 1) 1 (Λ' • ∑ i, lA W ^ (Tt - t i) • z i) := by
    rw [Finset.smul_sum]
    exact Formalism.MainNotions.UnusedSlot80.Relay2.inMultiple_sum W T c' (e + 1) _ _ _ fun i _ => by
      rw [smul_comm]; exact Formalism.MainNotions.UnusedSlot80.Relay2.inMultiple_smul W T c' (e + 1) _ (lA_mem W _) (hzP i)
  have hx1P : InFP W T c' (e + 1) 1 (Λ' • (u₁ • x)) := by
    rw [smul_comm]; exact Formalism.MainNotions.UnusedSlot80.Relay2.inMultiple_smul W T c' (e + 1) _ hu₁ hxP
  have hrep1 := repVV_smul W T c' (e + 1) _ _ b sol _ f hu₁ hrep
  rw [smul_comm] at hrep1
  have hx1 := mem_of_sec_eq C A hA c' hc' T hT b sol hb (e + 1) (u₁ • x) _ k 0 (Tt + κ) _ hx1P hZP hZN hrep1
    (by rw [pow_zero, one_smul]; exact hZrep)
  have hsum := inFNc_add T a' hx0 hx1
  rw [← add_smul, ← hl] at hsum
  exact Formalism.MainNotions.UnusedSlot80.ArcC.arc_sat W C.hCA C.hsat C.hR T hT.1 A c' (e + 1)
    (Formalism.MainNotions.UnusedSlot80.ArcC.arc_up W C.hs C.hR C.h5 A hA c' hc' (e + 1) T hT) x hxP ⟨m₀, hsum⟩
end Formalism.MainNotions.UnusedSlot80.LevC
