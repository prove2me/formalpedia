-- Prove2me | solution 1 for P2M_Formalism_MainNotions_UnusedSlot80_UGen_univGenCore_of__f0af4877a93c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:40:48.380233+00:00
-- url     : https://prove2.me/submissions/5e71472c-dd0b-4eec-858b-3da57a5afb3b

import Definitions.hex_f6.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_InFr1OfPi0Lam
import Definitions.hex_55.hex_cb.Def_Formalism_SharpRestriction_LevelLetterCocycles_SingleMemSpan
import Theorems.hex_2b.hex_28.Thm_Formalism_MainNotions_UnusedSlot80_UGen_single_mem_span
import Theorems.hex_a7.hex_c9.Thm_Formalism_CL_CSharpG_key
import Theorems.hex_8e.hex_24.Thm_Formalism_CL_key
import Theorems.hex_48.hex_f2.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_e2
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_52.hex_d8.Thm_Formalism_MainNotions_LocalSituation_TBeAt_len
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_d9.hex_44.Thm_Formalism_MainNotions_UnusedSlot80_KF_psUnitE_of
import Theorems.hex_91.hex_6d.Thm_Formalism_MainNotions_UnusedSlot80_KL_inId_aeval
import Theorems.hex_a3.hex_73.Thm_Formalism_MainNotions_UnusedSlot80_KL_inId_lE
import Theorems.hex_7a.hex_c2.Thm_Formalism_MainNotions_UnusedSlot80_KL_inId_smul
import Theorems.hex_18.hex_4b.Thm_Formalism_MainNotions_UnusedSlot80_KL_lA_mem
import Theorems.hex_d4.hex_9d.Thm_Formalism_MainNotions_UnusedSlot80_KL_ps_mem
import Theorems.hex_30.hex_83.Thm_Formalism_MainNotions_UnusedSlot80_LevC_Ctx_hCA
import Theorems.hex_15.hex_14.Thm_Formalism_MainNotions_UnusedSlot80_LevC_crtLev
import Theorems.hex_7e.hex_33.Thm_Formalism_MainNotions_UnusedSlot80_LevC_lA_mem
import Theorems.hex_27.hex_c7.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_lA_mem
import Theorems.hex_1a.hex_55.Thm_Formalism_MainNotions_UnusedSlot80_SatW_UPi_unit
import Theorems.hex_3a.hex_32.Thm_Formalism_MainNotions_UnusedSlot80_ToolsR_tools1
import Theorems.hex_1d.hex_3e.Thm_Formalism_MainNotions_UnusedSlot80_ToolsR_tools2
import Theorems.hex_1d.hex_6a.Thm_Formalism_MainNotions_UnusedSlot80_ToolsR_tools3
import Theorems.hex_20.hex_a9.Thm_Formalism_MainNotions_UnusedSlot80_ToolsR_tools4
import Theorems.hex_58.hex_18.Thm_Formalism_MainNotions_UnusedSlot80_UGen_eval_one_dvd_prime_pow
import Theorems.hex_8b.hex_f9.Thm_Formalism_MainNotions_UnusedSlot80_UGen_exists_gammaA_pi0_eq_pi0_mul_of_RingP
import Theorems.hex_37.hex_16.Thm_Formalism_MainNotions_UnusedSlot80_UGen_gen_of_killer
import Theorems.hex_f8.hex_b5.Thm_Formalism_MainNotions_UnusedSlot80_UGen_inId_sub
import Theorems.hex_f2.hex_63.Thm_Formalism_MainNotions_UnusedSlot80_UGen_killer_elem
import Theorems.hex_88.hex_e4.Thm_Formalism_MainNotions_UnusedSlot80_UGen_lE_smul
import Theorems.hex_5a.hex_3a.Thm_Formalism_MainNotions_UnusedSlot80_UGen_pp_inv
import Theorems.hex_c2.hex_6d.Thm_Formalism_MainNotions_UnusedSlot80_UGen_psub_of_pi0Lam
import Theorems.hex_09.hex_5e.Thm_Formalism_MainNotions_UnusedSlot80_UGen_sat_l
import Theorems.hex_b8.hex_88.Thm_Formalism_MainNotions_UnusedSlot80_UnivC_inFr_lam_iff
import Theorems.hex_96.hex_b2.Thm_Formalism_MainNotions_UnusedSlot80_UnivC_ps_mem
import Theorems.hex_91.hex_62.Thm_Formalism_MainNotions_UnusedSlot80_UnivC_uniformizer_mem_delta_invariants
import Theorems.hex_84.hex_81.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_lA_mem
import Theorems.hex_85.hex_a2.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_prod_mem
import Theorems.hex_c8.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_sub
import Theorems.hex_81.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_toDV
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_ce.hex_8d.Thm_P2M_Formalism_MainNotions_UnusedSlot80_KL___lE_82ac736f163c
import Theorems.hex_6a.hex_83.Thm_P2M_Formalism_MainNotions_UnusedSlot80_UGen_lE_add__f82245205fe2
import Theorems.hex_5d.hex_d7.Thm_P2M_Formalism_MainNotions_UnusedSlot80_UGen_p_ne_zero_O__8835f3f4d59c
import Theorems.hex_78.hex_c9.Thm_P2M_Formalism_MainNotions_UnusedSlot80_UnivC_inNL_mul__29199a05a916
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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.UGen
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.UnusedSlot80.KL
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
local notation "ιE" => algebraMap (LetA O n) W.EE
local notation "aev" => Polynomial.aeval (AlgHom.toLinearMap (W.γE W.gam) : Module.End O W.EE)
namespace Formalism.MainNotions.UnusedSlot80.UGen
theorem _root_.solution [IsDomain O] [IsPrincipalIdealRing O] [NeZero n]
    [IsAdicComplete (Ideal.span {((PD.p : ℕ) : O)}) O] [Fintype (K →ₐ[Qp] LL)]
    (hinj : Function.Injective (algebraMap O LL))
    (hO2 : ∀ x : LL, 0 ≤ v x → ∃ o : O, algebraMap O LL o = x)
    (hpu : ¬ IsUnit ((PD.p : ℕ) : O))
    (hR : Formalism.MainNotions.UnusedSlot80.ToolsR.RingP W) (hKL : KillerLevCore W) (hS : PsStable W)
    (hRAT : CutU.RATCore W)
    (hInv : ∀ (A : ArcP n) (c : ZMod n), c ∈ A.cuts → ∀ s < A.len c, InvLevAt W s)
    (hFin : FinLev W) : Formalism.MainNotions.UnusedSlot80.UnivC.UnivGenCore PD W := by
  intro A m T₂ c hsit d b sol Rst hFO
  obtain ⟨hCA, h5, hAOK, hWin, -, hc⟩ := hsit
  have hb : Formalism.MainNotions.LiftingTheory.IsFrameΔ W T₂ (c - ((A.len c : ℕ) : ZMod n)) b := hFO.1.1
  have hbij := hCA.1
  set e := A.len c with he
  set Λ := abelian₂ W A c e with hΛ
  set H : ℕ → ℕ := A.Hs c e with hH
  set M := ∑ s ∈ Finset.range e, H s with hMdef
  have hM : ∀ s < e, A.Hs c e s ≤ M := fun s hs =>
    Finset.single_le_sum (f := H) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hs)
  set JS : Finset ℤ := Finset.Ico (-(M : ℤ)) M with hJS
  set t : O := (PPO W e JS).eval 1 with ht
  set lR : O := ((PD.p : ℕ) : O) with hlR
  have hps := Formalism.MainNotions.UnusedSlot80.KL.ps_mem W (Formalism.MainNotions.UnusedSlot80.UnivC.uniformizer_mem_delta_invariants W)
  have hΛm : Λ ∈ W.AΔ := W.AΔ.prod_mem fun s _ => W.AΔ.pow_mem (hps s) _

  obtain ⟨κc, u₀, hu₀m, u, hum, hsum, ⟨r₀, hr₀, hu₀⟩, hus⟩ :=
    Formalism.MainNotions.UnusedSlot80.LevC.crtLev W hR e (fun t => 2 * H t)
  choose! rs hrs hus' using hus

  have hp0 := p_ne_zero_O' W
  have hU : PsUnitE W := Formalism.MainNotions.UnusedSlot80.KF.psUnitE_of W hR
    ⟨Formalism.MainNotions.UnusedSlot80.ToolsR.tools1 hR, Formalism.MainNotions.UnusedSlot80.ToolsR.tools2 hR hp0 hpu,
      Formalism.MainNotions.UnusedSlot80.ToolsR.tools3 hR, Formalism.MainNotions.UnusedSlot80.ToolsR.tools4 hR⟩
  have hΛU : IsUnit (ιE Λ) := by
    refine ⟨∏ s ∈ Finset.range e, (hU s).unit ^ H s, ?_⟩
    rw [Units.coe_prod, hΛ, abelian₂, map_prod]
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, map_pow]
  set Λi : W.EE := ((hΛU.unit⁻¹ : W.EEˣ) : W.EE) with hΛi
  have hΛinv : Λi * ιE Λ = 1 := by
    rw [hΛi]; nth_rewrite 2 [← hΛU.unit_spec]; exact Units.inv_mul _
  have hP := exists_gammaA_pi0_eq_pi0_mul_of_RingP W hR

  set Ms := Msub W A c e Rst with hMs
  set Ps := Psub W T₂ A c e b Rst with hPs
  set Is := Isub W T₂ A c e b Rst with hIs
  have hIM : Is ≤ Ms := fun f hf => hf.1

  obtain ⟨D, hD⟩ := hFin c e H
  set F : Fin d × Fin D → Fin d → W.EE := fun p => Pi.single p.1 (Λi * ιE (letE c * W.π₀ ^ (p.2 : ℕ)))
    with hF
  have hfg : Ms ≤ Submodule.span O (Set.range F) ⊔ Ps := by
    intro f hf
    have hdec : ∀ k, ∃ (cc : Fin D → O) (R : W.EE), InFr W c (W.π₀ * Λ) 1 R ∧ (k ∉ Rst → R = 0) ∧
        f k = ∑ j, cc j • (Λi * ιE (letE c * W.π₀ ^ (j : ℕ))) + R := by
      intro k
      by_cases hk : k ∈ Rst
      · obtain ⟨uu, huu, hfu⟩ := hf.1 k
        obtain ⟨cc, w, hw, hcw⟩ := hD uu huu
        rw [show (∏ t ∈ Finset.range e, ps W t ^ H t) = Λ from rfl] at hcw
        refine ⟨cc, ιE (letE c * (W.π₀ * Λ) * w), ⟨w, hw, by rw [map_one, one_mul]⟩,
          fun h => absurd hk h, ?_⟩
        have hsm : ∑ j, cc j • (Λi * ιE (letE c * W.π₀ ^ (j : ℕ))) =
            Λi * ιE (letE c * ∑ j : Fin D, algebraMap O (LetA O n) (cc j) * W.π₀ ^ (j : ℕ)) := by
          rw [Finset.mul_sum, map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Algebra.smul_def, IsScalarTower.algebraMap_apply O (LetA O n) W.EE]
          simp only [map_mul]; ring
        have hfk : ιE Λ * f k = ιE (letE c * ∑ j : Fin D, algebraMap O (LetA O n) (cc j) * W.π₀ ^ (j : ℕ)) +
            ιE Λ * ιE (letE c * (W.π₀ * Λ) * w) := by
          rw [hfu, mul_one, hcw, map_add, ← map_mul]; congr 1; congr 1; ring
        rw [hsm]
        linear_combination Λi * hfk - (f k - ιE (letE c * (W.π₀ * Λ) * w)) * hΛinv
      · exact ⟨0, 0, ⟨0, W.AΔ.zero_mem, by simp⟩, fun _ => rfl, by simp [hf.2 k hk]⟩
    choose cc R hR1 hR2 hR3 using hdec
    have hRv : (fun k => R k) ∈ Ps :=
      psub_of_pi0Lam W T₂ A c b Rst hR hbij hAOK hc hWin hb _ hR1 fun k hk => hR2 k hk
    have hfeq : f = ∑ p : Fin d × Fin D, cc p.1 p.2 • F p + fun k => R k := by
      funext k
      rw [hR3 k, Pi.add_apply, Finset.sum_apply, Fintype.sum_prod_type]
      simp only [Pi.smul_apply, hF, Pi.single_apply]
      rw [Finset.sum_eq_single k]
      · simp
      · intro k' _ hk'; simp [Ne.symm hk']
      · simp
    rw [hfeq]
    exact Submodule.add_mem_sup (Submodule.sum_mem _ fun p _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)) hRv

  set Cg : ℕ → W.EE := fun j => if j < e then ιE (letE c * u j) else ιE (letE c * (Λ * r₀)) with hCg
  set ιv := {k // k ∈ Rst} × Fin (e + 1)
  set vv : ιv → Fin d → W.EE := fun p => Pi.single p.1.1 (Cg p.2) with hvv
  set v' : Fin (Fintype.card ιv) → Fin d → W.EE := fun j => vv ((Fintype.equivFin ιv).symm j) with hv'
  have hvmem : ∀ k ∈ Rst, ∀ j < e + 1, Pi.single k (Cg j) ∈ Submodule.span O (Set.range v') :=
    fun k hk j hj => single_mem_span W vv k _ (⟨k, hk⟩, ⟨j, hj⟩) rfl

  have hK : ∀ f ∈ Is, ∃ K : ℕ, (lR ^ K * t) • f ∈ Submodule.span O (Set.range v') ⊔ Ps := by
    intro f hf
    obtain ⟨g₁, hg₁, hpp⟩ := pp_inv W hS hP T₂ A c e b (PPO W e JS) f hf.2
    have hke := fun k => killer_elem W hR hKL hS hRAT hCA h5 A c e M hM (hInv A c hc) κc u₀ r₀ u rs hr₀
      (fun s hs => hrs s hs) hsum hu₀ (fun s hs => hus' s hs) (f k) (hf.1.1 k)
    choose Kk xk x0k hRk using hke
    set Kt := ∑ k, Kk k with hKt
    have hKle : ∀ k, Kk k ≤ Kt := fun k => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    set Sv : Fin d → W.EE := ∑ k ∈ Rst, (∑ s ∈ Finset.range e,
        (lR ^ (Kt - Kk k) * xk k s) • (Pi.single k (Cg s) : Fin d → W.EE) +
          (lR ^ (Kt - Kk k) * x0k k) • (Pi.single k (Cg e) : Fin d → W.EE))
      with hSv
    set Rr : Fin d → W.EE := fun k => if k ∈ Rst then lE W (Kt - Kk k) *
        (lE W (Kk k) * PPγ W e JS (f k) - ∑ s ∈ Finset.range e, xk k s • ιE (letE c * u s) -
          x0k k • ιE (letE c * (Λ * r₀))) else 0 with hRr
    set D2 : Fin d → W.EE := fun k => lE W Kt * (ιE W.π₀ * g₁ k) with hD2
    have hSvm : Sv ∈ Submodule.span O (Set.range v') := by
      refine Submodule.sum_mem _ fun k hk => Submodule.add_mem _ (Submodule.sum_mem _ fun s hs => ?_) ?_
      · exact Submodule.smul_mem _ _ (hvmem k hk s (by have := Finset.mem_range.1 hs; omega))
      · exact Submodule.smul_mem _ _ (hvmem k hk e (by omega))
    have hRrm : Rr ∈ Ps := by
      refine psub_of_pi0Lam W T₂ A c b Rst hR hbij hAOK hc hWin hb _ (fun k => ?_) (fun k hk => by simp [hRr, hk])
      by_cases hk : k ∈ Rst
      · simp only [hRr, hk, if_true]
        obtain ⟨w, hw, hwe⟩ := hRk k
        refine ⟨lA W ^ (Kt - Kk k) * w, W.AΔ.mul_mem (W.AΔ.pow_mem (Formalism.MainNotions.UnusedSlot80.KL.lA_mem W) _) hw, ?_⟩
        rw [map_one, one_mul] at hwe ⊢
        rw [hwe, ← Formalism.MainNotions.UnusedSlot80.KL.ι_lE, ← map_mul]; congr 1; ring
      · simp only [hRr, hk, if_false]; exact ⟨0, W.AΔ.zero_mem, by simp⟩
    have hf0 : ∀ k ∉ Rst, ιE W.π₀ * g₁ k = 0 := fun k hk => by
      rw [← hpp k, hf.1.2 k hk, map_zero, smul_zero, sub_zero]
    have hD2m : D2 ∈ Ps := by
      refine ⟨⟨fun k => ?_, fun k hk => by simp [hD2, hf0 k hk]⟩, fun k => lE W Kt * g₁ k, ?_, fun k => by
        simp only [hD2]; ring⟩
      · simp only [hD2]
        rw [← hpp k]
        refine (Formalism.MainNotions.UnusedSlot80.UnivC.inFr_lam_iff W A c e _).2 (inId_lE W (inId_sub W ?_ ?_) _)
        · exact inId_aeval W hS _ _ ((Formalism.MainNotions.UnusedSlot80.UnivC.inFr_lam_iff W A c e _).1 (hf.1.1 k))
        · exact inId_smul W ((Formalism.MainNotions.UnusedSlot80.UnivC.inFr_lam_iff W A c e _).1 (hf.1.1 k)) _
      · have := Formalism.MainNotions.UnusedSlot80.UnivC.inNL_mulι W T₂ A c e b (W.AΔ.pow_mem (Formalism.MainNotions.UnusedSlot80.KL.lA_mem W) Kt) hg₁
        simpa only [Formalism.MainNotions.UnusedSlot80.KL.ι_lE] using this
    have hSvk : ∀ k, Sv k = if k ∈ Rst then (∑ s ∈ Finset.range e, (lR ^ (Kt - Kk k) * xk k s) • Cg s +
        (lR ^ (Kt - Kk k) * x0k k) • Cg e) else 0 := by
      intro k
      simp only [hSv, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_ite, smul_zero]
      by_cases hk : k ∈ Rst
      · rw [if_pos hk, Finset.sum_eq_single k (fun k' _ hk' => by simp [Ne.symm hk']) (fun h => absurd hk h)]
        simp
      · rw [if_neg hk, Finset.sum_eq_zero]
        intro k' hk'
        have : k ≠ k' := fun h => hk (h ▸ hk')
        simp [this]
    have key : ∀ k ∈ Rst, (lR ^ Kt * t) • f k = (∑ s ∈ Finset.range e, (lR ^ (Kt - Kk k) * xk k s) • Cg s +
        (lR ^ (Kt - Kk k) * x0k k) • Cg e) + (lE W (Kt - Kk k) *
        (lE W (Kk k) * PPγ W e JS (f k) - ∑ s ∈ Finset.range e, xk k s • ιE (letE c * u s) -
          x0k k • ιE (letE c * (Λ * r₀))) - lE W Kt * (ιE W.π₀ * g₁ k)) := by
      intro k hk
      have hsplit : lE W Kt = lE W (Kt - Kk k) * lE W (Kk k) := by
        rw [← lE_add', Nat.sub_add_cancel (hKle k)]
      have hCe : Cg e = ιE (letE c * (Λ * r₀)) := by simp [hCg]
      have hCs : ∑ s ∈ Finset.range e, (lR ^ (Kt - Kk k) * xk k s) • Cg s =
          lE W (Kt - Kk k) * ∑ s ∈ Finset.range e, xk k s • ιE (letE c * u s) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs => ?_
        have : s < e := Finset.mem_range.1 hs
        simp only [hCg, this, if_true]
        rw [lE_smul, smul_smul]
      have e2 : t • f k = PPγ W e JS (f k) - ιE W.π₀ * g₁ k := by
        rw [← hpp k]; unfold PPγ; ring
      have e3 : (lR ^ Kt * t) • f k = lE W Kt * (t • f k) := by rw [lE_smul, smul_smul]
      have e4 : (lR ^ (Kt - Kk k) * x0k k) • Cg e = lE W (Kt - Kk k) * (x0k k • ιE (letE c * (Λ * r₀))) := by
        rw [hCe, lE_smul, smul_smul]
      rw [hCs, e4, e3, e2, hsplit]
      ring
    have heq : (lR ^ Kt * t) • f = Sv + (Rr - D2) := by
      funext k
      rw [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, hSvk k]
      by_cases hk : k ∈ Rst
      · simp only [hRr, hD2, hk, if_true]; exact key k hk
      · simp only [hRr, hD2, hk, if_false, hf.1.2 k hk, smul_zero, hf0 k hk, mul_zero, sub_zero, add_zero]
    refine ⟨Kt, ?_⟩
    rw [heq]
    exact Submodule.add_mem_sup hSvm (Ps.sub_mem hRrm hD2m)
  have hsat : ∀ K : ℕ, ∀ f ∈ Ms, (lR ^ K * t) • f ∈ Ps → f ∈ Ps := by
    intro K f hf hKf
    obtain ⟨N, o, ho⟩ := eval_one_dvd_prime_pow W hKL hCA hinj hO2 e JS
    have h1 : (lR ^ (K + N)) • f ∈ Ps := by
      have := Ps.smul_mem o hKf
      rwa [smul_smul, show o * (lR ^ K * t) = lR ^ (K + N) by rw [pow_add, ← ho]; ring] at this
    obtain ⟨-, g, hg, hfg⟩ := h1
    obtain ⟨g', hg', hfg'⟩ := sat_l W hR T₂ A c e b (K + N) f hf.1 g hg (fun k => by
      rw [lE_smul]; exact hfg k)
    exact ⟨hf, g', hg', hfg'⟩
  obtain ⟨g₀, J, hg₀, hJ, hgen⟩ := gen_of_killer Ms Ps Is hIM F hfg lR t v' hK hsat
  refine ⟨g₀, J, ?_, fun i => ⟨(hJ i).1.1, (hJ i).1.2, (hJ i).2⟩, fun f hf1 hf2 hf3 => ?_⟩
  · calc g₀ ≤ Fintype.card ιv := hg₀
      _ = Rst.card * (e + 1) := by simp [ιv]
      _ ≤ m * Formalism.MainNotions.LocalTheoryWindows.ro A.ty A.len c * (A.len c + 1) := Nat.mul_le_mul_right _ hFO.2.1
  · obtain ⟨o, ho⟩ := hgen f ⟨⟨hf1, hf2⟩, hf3⟩
    obtain ⟨-, g, hg, hfg⟩ := ho
    refine ⟨o, g, hg, fun k => ?_⟩
    have := hfg k
    simpa [Finset.sum_apply, Pi.smul_apply, Algebra.smul_def] using this
end Formalism.MainNotions.UnusedSlot80.UGen
