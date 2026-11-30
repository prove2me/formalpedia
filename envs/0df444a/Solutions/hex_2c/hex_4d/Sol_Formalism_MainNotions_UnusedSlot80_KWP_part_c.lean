-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.KWP.part_c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:31:04.877118+00:00
-- url     : https://prove2.me/submissions/b595b236-f596-476d-a067-7c3d45cb5654

import Definitions.hex_45.hex_d1.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillWinFromCut
import Definitions.hex_5a.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_PsCoprimeOf
import Definitions.hex_a7.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsGammaPi0EqPi0Mul
import Theorems.hex_e1.hex_69.Thm_Formalism_MainNotions_UnusedSlot80_KWP_aeval_mul_apply
import Theorems.hex_57.hex_f4.Thm_Formalism_MainNotions_UnusedSlot80_KWP_raise
import Theorems.hex_8d.hex_c9.Thm_Formalism_MainNotions_UnusedSlot80_KWP_inFr_num_drop
import Theorems.hex_d5.hex_cf.Thm_Formalism_MainNotions_UnusedSlot80_KWP_inFr_lE
import Theorems.hex_7e.hex_75.Thm_Formalism_MainNotions_UnusedSlot80_KWP_inFr_congr
import Theorems.hex_42.hex_b1.Thm_P2M_Formalism_MainNotions_UnusedSlot80_KWP_prod_ps_mem__c4d26acb38bc
import Theorems.hex_7b.hex_df.Thm_Formalism_MainNotions_UnusedSlot80_KWP_nnNum_eq
import Theorems.hex_1a.hex_2c.Thm_Formalism_MainNotions_UnusedSlot80_KWP_nnDen_eq
import Theorems.hex_10.hex_a7.Thm_Formalism_MainNotions_UnusedSlot80_KWP_size_pos
import Theorems.hex_0a.hex_3a.Thm_Formalism_MainNotions_UnusedSlot80_KWP_lE_eq_alg
import Theorems.hex_23.hex_26.Thm_P2M_Formalism_MainNotions_UnusedSlot80_KWP__E_lE_a43d9b6a4688
import Theorems.hex_2f.hex_d8.Thm_P2M_Formalism_MainNotions_UnusedSlot80_KWP__E_const_368f9fedef01
import Theorems.hex_1f.hex_3a.Thm_Formalism_MainNotions_UnusedSlot80_KWP_inFr_sub
import Theorems.hex_54.hex_88.Thm_Formalism_MainNotions_UnusedSlot80_KWP_inFr_smul
import Theorems.hex_5b.hex_8c.Thm_P2M_Formalism_MainNotions_UnusedSlot80_KWP_inId__k_iff_65a2820fb85a
import Theorems.hex_ba.hex_03.Thm_P2M_Formalism_MainNotions_UnusedSlot80_KWP_update__k_22554e245c54
import Theorems.hex_14.hex_a6.Thm_Formalism_MainNotions_UnusedSlot80_KWP_inFr_pow_mono
import Theorems.hex_14.hex_cc.Thm_Formalism_MainNotions_UnusedSlot80_KWP_div_of_val
import Theorems.hex_e2.hex_bc.Thm_Formalism_MainNotions_UnusedSlot80_KWP_part_b
import Theorems.hex_28.hex_d8.Thm_Formalism_MainNotions_UnusedSlot80_KWP_gsub_eq
import Theorems.hex_51.hex_cf.Thm_Formalism_MainNotions_UnusedSlot80_KWP_part_a
import Theorems.hex_dd.hex_be.Thm_Formalism_MainNotions_UnusedSlot80_KWP_lE_add
import Theorems.hex_9e.hex_02.Thm_Formalism_MainNotions_UnusedSlot80_KWP_ppo_single_eval
import Theorems.hex_a7.hex_c9.Thm_Formalism_CL_CSharpG_key
import Theorems.hex_8e.hex_24.Thm_Formalism_CL_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_52.hex_d8.Thm_Formalism_MainNotions_LocalSituation_TBeAt_len
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c7.hex_2d.Thm_Formalism_MainNotions_UnusedSlot80_ArcF_inFr_lE
import Theorems.hex_95.hex_71.Thm_Formalism_MainNotions_UnusedSlot80_KL_aeval_mul_apply
import Theorems.hex_91.hex_6d.Thm_Formalism_MainNotions_UnusedSlot80_KL_inId_aeval
import Theorems.hex_a3.hex_73.Thm_Formalism_MainNotions_UnusedSlot80_KL_inId_lE
import Theorems.hex_bb.hex_16.Thm_Formalism_MainNotions_UnusedSlot80_KL_lE_add
import Theorems.hex_7c.hex_44.Thm_Formalism_MainNotions_UnusedSlot80_UnivC_nnDen_eq
import Theorems.hex_5d.hex_1e.Thm_Formalism_MainNotions_UnusedSlot80_UnivC_nnNum_eq
import Theorems.hex_c8.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_sub
import Theorems.hex_81.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_toDV
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_22.hex_a2.Thm_Formalism_TruncatedSeriesCounting_TruncatedSeriesCountingIdentities_DetPolyCore_base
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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.KWP
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.UnusedSlot80.KL
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable (W : LocWach PD LL O v n)
local notation "ιE" => algebraMap (LetA O n) W.EE
open Formalism.MainNotions.LocalTheoryWindows
namespace Formalism.MainNotions.UnusedSlot80.KWP
theorem _root_.solution [IsDomain O] (hR : Formalism.MainNotions.UnusedSlot80.ToolsR.RingP W) (hKL : KillerLevCore W)
    (hCA : Formalism.MainNotions.LiftingTheory.CaseA W) (h5 : 5 ≤ PD.p) (hS : PsStable W)
    (hπ : W.π₀ ∈ W.AΔ) (hRAT : Formalism.MainNotions.UnusedSlot80.CutU.RATCore W) (hInv : Formalism.MainNotions.UnusedSlot80.CutU.InvLevCore W)
    (hinj : Function.Injective (algebraMap O LL))
    (hO2 : ∀ x : LL, 0 ≤ v x → ∃ o : O, algebraMap O LL o = x)
    (hvp : v (algebraMap O LL ((PD.p : ℕ) : O)) = 1)
    (A : ArcP n) (hOK : A.OK) {c : ZMod n}
    (hc : c ∈ A.cuts) {f : W.EE} (h1 : InFr W c 1 (abelian₂ W A c (A.len c)) f)
    (h2 : InFr W c 1 (mmDen W A c) f)
    (h3 : InFr W c (W.π₀ * downB W A c) (mmDen W A c) (W.γE W.gam f - f)) :
    ∀ s < A.len c, ∀ bs, A.ty (c - (s : ZMod n)) = Formalism.MainNotions.LocalTheoryWindows.LT.down bs →
      ∃ (κ : ℕ) (x : O), InFr W c (ps W s ^ (bs + A.S)) (nnDen W A c)
        (lE W κ * PPγ W (A.len c) (A.JS c) f -
          algebraMap (LetA O n) W.EE (letE c) * algebraMap O W.EE x) := by
  intro s hs b hτ
  set e := A.len c with he
  have hsm : s ∈ Finset.range e := Finset.mem_range.2 hs
  set d : ℕ → ℕ := fun t => nnDF (A.ty (c - (t : ZMod n))) with hd
  set D := ∏ t ∈ (Finset.range e).erase s, ps W t ^ d t with hD
  have hb1 : 1 ≤ b := by
    have := size_pos A hOK (c - (s : ZMod n)) (by rw [hτ]; rfl)
    rwa [hτ] at this
  have hnnDen : nnDen W A c = D := by
    rw [nnDen_eq, ← Finset.mul_prod_erase _ _ hsm, hτ]
    simp [nnDF, hD, hd]
  set f' := PPγ W e (A.JS c) f with hf'
  set g := W.γE W.gam f' - f' with hg
  have hf'D : InFr W c 1 D f' := hnnDen ▸ part_b W hKL hCA h5 hS hπ hRAT A hOK hc h1 h2
  have hgD : InFr W c (ps W s ^ (b + A.S)) D g := by
    have ha := part_a W hR hKL hCA h5 hS hπ hRAT A hOK hc h1 h2 h3
    rw [hnnDen, nnNum_eq, ← Finset.mul_prod_erase _ _ hsm, hτ] at ha
    refine inFr_num_drop W (x := W.π₀ * ∏ t ∈ (Finset.range e).erase s,
      ps W t ^ nnNF A (A.ty (c - (t : ZMod n)))) (Subalgebra.mul_mem _ hπ (prod_ps_mem' W hπ _ _)) ?_
    refine inFr_congr W ?_ rfl ha
    simp only [nnNF]; ring

  obtain ⟨κ0, x0, h0⟩ := hInv hCA h5 c s ((Finset.range e).erase s) d (Finset.notMem_erase s _) f' hf'D
    ⟨0, by rw [show lE W 0 = 1 by simp [lE], one_mul]; exact (pow_one (ps W s)) ▸
      inFr_pow_mono W (by omega) hπ hgD⟩
  set h := lE W κ0 * f' - algebraMap (LetA O n) W.EE (letE c) * algebraMap O W.EE x0 with hh
  have hγh : W.γE W.gam h - h = lE W κ0 * g := by
    rw [hh, map_sub, map_mul, γE_lE, γE_const, hg]; ring

  have key : ∀ k, 1 ≤ k → k ≤ b + A.S → ∃ m, InFr W c (ps W s ^ k) D (lE W m * h) := by
    intro k hk1
    induction k, hk1 using Nat.le_induction with
    | base => intro _; exact ⟨0, by rw [show lE W 0 = 1 by simp [lE], one_mul, pow_one]; exact h0⟩
    | succ k hk ih =>
      intro hkb
      obtain ⟨m, hm⟩ := ih (by omega)
      set y := lE W m * h with hy
      have hyI : InId W c e (αk e s d k) y := (inId_αk_iff W hsm d k y).2 hm
      have hwin : Finset.Ico (αk e s d k s) (αk e s d k s + ((1 : ℕ) : ℤ)) ⊆ {(k : ℤ)} := by
        intro i hi
        simp only [αk, ↓reduceIte, Finset.mem_Ico] at hi
        simp only [Finset.mem_singleton]; push_cast at hi; omega
      obtain ⟨κ1, hκ1⟩ := raise W hKL hCA hS hyI hs 1 _ hwin
      rw [Finset.prod_singleton, show αk e s d k s + ((1 : ℕ) : ℤ) = (k : ℤ) + 1 by simp [αk],
        update_αk] at hκ1
      have hf1 := (inId_αk_iff W hsm d (k + 1) _).1 hκ1

      set Sp : Polynomial O := ∑ j ∈ Finset.range (PD.p ^ e), (Polynomial.X : Polynomial O) ^ j with hSp
      have hγy : W.γE W.gam y - y = lE W m * (lE W κ0 * g) := by
        rw [hy, map_mul, γE_lE, ← hγh]; ring
      have hγyI : InId W c e (αk e s d (k + 1)) (W.γE W.gam y - y) := by
        refine (inId_αk_iff W hsm d (k + 1) _).2 ?_
        rw [hγy]
        exact inFr_lE W (inFr_lE W (inFr_pow_mono W (by omega) hπ hgD) κ0) m
      have hN : Polynomial.aeval (γL W) (Polynomial.X ^ (PD.p ^ e) - 1 : Polynomial O) y =
          Polynomial.aeval (γL W) Sp (W.γE W.gam y - y) := by
        rw [gsub_eq, ← aeval_mul_apply, hSp, mul_comm, mul_geom_sum]
      have hf2 := (inId_αk_iff W hsm d (k + 1) _).1 (inId_lE W (hN ▸ inId_aeval W hS Sp _ hγyI) κ1)

      have hdiff : lE W κ1 * Polynomial.aeval (γL W) (Polynomial.X ^ (PD.p ^ e) - 1 : Polynomial O) y -
          lE W κ1 * Polynomial.aeval (γL W) (fac W e k) y =
          (((((W.χΓ W.gam) ^ ((k : ℤ) * (PD.p : ℤ) ^ e) : Oˣ) : O) - 1) • (lE W κ1 * y)) := by
        rw [← mul_sub, ← LinearMap.sub_apply, ← map_sub]
        rw [show (Polynomial.X ^ (PD.p ^ e) - 1 : Polynomial O) - fac W e k =
          Polynomial.C ((((W.χΓ W.gam) ^ ((k : ℤ) * (PD.p : ℤ) ^ e) : Oˣ) : O) - 1) by
            simp only [fac, map_sub, map_one]; ring]
        rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply,
          mul_smul_comm]
      have hz := inFr_sub W hf2 hf1
      rw [hdiff] at hz

      have hv := ((hKL hCA e {(k : ℤ)}).1)
      have hk0 : (k : ℤ) ≠ 0 := by omega
      rw [ppo_single_eval W hk0] at hv
      obtain ⟨o, ho⟩ := div_of_val hinj hO2 hvp _ _ hv
      set M := e + ∑ i ∈ ({(k : ℤ)} : Finset ℤ).erase 0, (e + 1 + padicValInt PD.p i) with hM
      have hw : lE W M * (lE W κ1 * y) = o • ((-(((PD.p ^ e : ℕ) : O))) •
          ((((((W.χΓ W.gam) ^ ((k : ℤ) * (PD.p : ℤ) ^ e) : Oˣ) : O) - 1)) • (lE W κ1 * y))) := by
        rw [lE_eq_alg W M, ← Algebra.smul_def, ho, smul_smul, smul_smul]
        congr 1; ring
      refine ⟨M + (κ1 + m), ?_⟩
      rw [show lE W (M + (κ1 + m)) * h = lE W M * (lE W κ1 * y) by
        rw [hy, show M + (κ1 + m) = (M + κ1) + m by ring, lE_add W (M + κ1) m, lE_add W M κ1]; ring, hw]
      exact inFr_smul W (inFr_smul W hz _) _
  obtain ⟨m, hm⟩ := key (b + A.S) (by omega) le_rfl
  refine ⟨m + κ0, ((PD.p : ℕ) : O) ^ m * x0, ?_⟩
  rw [hnnDen]
  convert hm using 1
  simp only [hh, lE_eq_alg, map_mul, map_pow, pow_add]
  ring
end Formalism.MainNotions.UnusedSlot80.KWP
