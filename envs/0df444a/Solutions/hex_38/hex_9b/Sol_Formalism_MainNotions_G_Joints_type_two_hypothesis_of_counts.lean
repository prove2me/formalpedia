-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.type_two_hypothesis_of_counts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:11:47.948533+00:00
-- url     : https://prove2.me/submissions/ab0e5a9e-7e32-4d0f-b00d-4c914ef089e0

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_a4.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_CovariantDegrees
import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_85.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSystems
import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_25.hex_d9.Def_Formalism_SharpRestriction_GrowthBounds_ConclusionA2
import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_b4.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_DefsInst
import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_3d.hex_41.Def_Formalism_LocalRingCardinality_ColumnWeightSpreadOffTop
import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Theorems.hex_fc.hex_3d.Thm_Formalism_MainNotions_G_Joints_LPprime_mono_kappa
import Theorems.hex_7d.hex_06.Thm_Formalism_MainNotions_G_Joints_LPprime_min_one
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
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
noncomputable section
open Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
open Formalism.MainNotions.G MvPolynomial
open Formalism.MainNotions.G Formalism.BasicNotions
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution (D : D7) (L : SizeData₂ D) (K : Consts) (C : ℝ) (hC0 : 0 ≤ C)
    (hCk : C ≤ K.kII) (hCt : C ≤ K.tII) (hCL : C ≤ K.La) (hCD : C ≤ K.DII) (hCs : C ≤ K.szII)
    (hCk' : C ≤ K.kII') (hc : 0 ≤ cG L) (ha : 1 ≤ L.sc.a - cG L)
    (h : Formalism.MainNotions.tableLineDegreeFive.aux₃ D C) : Formalism.MainNotions.AuxBlock8.adm6 D L K := by
  intro p n' W Qq O Kf _ _ _ _ _ _ _ _ _ _ ι σ j w hS TT hGood hL12 hL2u hG3 hNp hp0 a b hwin hwt lam0 hbase hdom
    h13 hr2 hN1 hrY hpL h256 hk hkLa hsize
  have hx : 1 < L.sc.x := L.sc.one_lt_alt
  have hx0 : 0 < L.sc.x := by linarith
  have hxA : 0 < L.sc.x ^ Scale.A := Real.rpow_pos_of_pos hx0 _
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hp0 : (0 : ℝ) < p := by linarith
  have hapos : 0 < L.sc.a - cG L := by linarith
  have hlog' : 0 ≤ Real.log (L.sc.a - cG L) := Real.log_nonneg ha
  have hloga : Real.log (L.sc.a - cG L) ≤ Real.log L.sc.a := Real.log_le_log hapos (by linarith)
  have hlogb' : 0 ≤ Real.logb p (L.sc.a - cG L) := Real.logb_nonneg hp1 ha
  have hlogb : Real.logb p (L.sc.a - cG L) ≤ Real.logb p L.sc.a :=
    Real.logb_le_logb_of_le hp1 hapos (by linarith)
  have hlogbA : 0 ≤ Real.logb p L.sc.a := hlogb'.trans hlogb
  have hcpp : (⌊cG L⌋₊ : ℝ) ≤ cG L := Nat.floor_le hc
  have hb' : 0 < L.sc.b' := by
    unfold Scale.b' Scale.a Scale.b Scale.X'
    positivity
  have hkge : 1 ≤ D.R.k := by omega
  have hk1 : D.R.k - 1 + 1 = D.R.k := by omega
  have hkR : ((D.R.k - 1 + 1 : ℕ) : ℝ) = (D.R.k : ℝ) := by rw [hk1]
  have hk0 : (0 : ℝ) < D.R.k := by exact_mod_cast hkge
  have hrK : rG L.sc - 1 = KG L.sc := by simp [rG]
  have hN1e : N1 L.sc = orbitWindowCount (rG L.sc) L.sc.delta1 (hG L.sc) L.sc.x := rfl
  have hcard : (0 : ℝ) ≤ (TT.card : ℝ) := Nat.cast_nonneg _
  have hNp0 : (0 : ℝ) ≤ NplusF L.sc n' := hcard.trans hNp
  have hr0 : (0 : ℝ) ≤ (rG L.sc : ℝ) := Nat.cast_nonneg _
  have hLaC : 0 ≤ Formalism.MainNotions.tableLineDegreeFive.La C (N1 L.sc) (L.sc.a - cG L) := by
    unfold Formalism.MainNotions.tableLineDegreeFive.La; exact mul_nonneg (mul_nonneg hC0 (by positivity)) hlog'
  have hLaCK : Formalism.MainNotions.tableLineDegreeFive.La C (N1 L.sc) (L.sc.a - cG L) ≤ La K L.sc := by
    unfold Formalism.MainNotions.tableLineDegreeFive.La La
    exact mul_le_mul (mul_le_mul_of_nonneg_right hCL (by positivity)) hloga hlog'
      (mul_nonneg (hC0.trans hCL) (by positivity))

  have hOrb : Formalism.MainNotions.tableLineDegreeFive.OrbitHyp n' TT (rG L.sc) (L1 D L.sc p) (L2 D L.sc) L.sc.delta1 (hG L.sc) L.sc.x := by
    refine ⟨?_, hL12, hL2u, hG3⟩
    rw [hrK]; exact hGood
  have hc0nn : 0 ≤ c0num L := by unfold c0num; linarith [hb'.le, hc]
  have hWt : Formalism.MainNotions.tableLineDegreeFive.WeightHyp TT a b ⌊cG L⌋₊ ⌊c0num L⌋₊ (L.sc.a - cG L) lam0 := by
    refine ⟨hbase, hdom, fun s hs => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hwt s hs
    have h3' : b s + 2 * (⌊cG L⌋₊ : ℤ) ≤ (⌊c0num L⌋₊ : ℤ) := by
      rw [Int.natCast_floor_eq_floor hc0nn]
      exact Int.le_floor.2 (by push_cast; exact h3)
    refine ⟨h1, h2, ?_, h3'⟩
    have hb := (Finset.mem_Icc.mp (hwin s hs).2).1
    have : (0 : ℤ) < ⌈L.sc.b'⌉ := Int.ceil_pos.mpr hb'
    omega
  have hLa : Formalism.MainNotions.tableLineDegreeFive.La C (orbitWindowCount (rG L.sc) L.sc.delta1 (hG L.sc) L.sc.x) (L.sc.a - cG L) ≤
      ((D.R.k - 1 + 1 : ℕ) : ℝ) := by
    rw [hkR, ← hN1e]
    refine le_trans ?_ hkLa
    unfold Formalism.MainNotions.tableLineDegreeFive.La
    exact mul_le_mul (mul_le_mul_of_nonneg_right hCk' (by positivity)) hloga hlog'
      (mul_nonneg (hC0.trans hCk') (by positivity))
  have hN1r : orbitWindowCount (rG L.sc) L.sc.delta1 (hG L.sc) L.sc.x + 2 * rG L.sc ≤ (D.R.k - 1 + 1) - rG L.sc := by
    rw [hk1, ← hN1e]; omega
  have h256' : 256 * ((D.R.k - 1 + 1 : ℕ) : ℝ) ^ 2 * (TT.card : ℝ) * (L.sc.x ^ Scale.A) ^ 2 ≤
      (p : ℝ) ^ ((L1 D L.sc p : ℤ) - 1) := by
    rw [hkR]; exact h256.trans hpL
  have hDII : (0 : ℝ) ≤ K.DII := hC0.trans hCD
  have hDp : C * (TT.card : ℝ) * ((D.R.k - 1 + 1 : ℕ) : ℝ) ^ 2 * Real.logb p (L.sc.a - cG L) ≤
      (DIIf K L p n' : ℝ) := by
    rw [hkR]
    refine le_trans ?_ (Nat.le_ceil _)
    have hsum : ((D.R.k : ℝ)) ^ 2 ≤ (N1 L.sc : ℝ) ^ 3 + (rG L.sc : ℝ) ^ 5 + (D.R.k : ℝ) ^ 2 := by
      have : (0 : ℝ) ≤ (N1 L.sc : ℝ) ^ 3 + (rG L.sc : ℝ) ^ 5 := by positivity
      linarith
    have h1 : C * (TT.card : ℝ) * (D.R.k : ℝ) ^ 2 * Real.logb p (L.sc.a - cG L) ≤
        K.DII * NplusF L.sc n' * ((N1 L.sc : ℝ) ^ 3 + (rG L.sc : ℝ) ^ 5 + (D.R.k : ℝ) ^ 2) * Real.logb p L.sc.a := by
      apply mul_le_mul _ hlogb hlogb' (by positivity)
      apply mul_le_mul (mul_le_mul hCD hNp hcard hDII) hsum (by positivity) (mul_nonneg hDII hNp0)
    have h2 : (0 : ℝ) ≤ 2 * (rG L.sc : ℝ) * (n' : ℝ) * cG L := by positivity
    have h3 : (0 : ℝ) ≤ (rG L.sc : ℝ) * NplusF L.sc n' * c0num L := by
      exact mul_nonneg (mul_nonneg hr0 hNp0) hc0nn
    linarith
  have hSize : C * ((D.R.k - 1 + 1 : ℕ) : ℝ) ^ 3 * (rG L.sc : ℝ) ^ 2 * (TT.card : ℝ) *
      ((p : ℝ) ^ goodG' (rG L.sc) L.sc.delta1 (hG L.sc) L.sc.x) ^ 5 *
      (((8 * (DIIf K L p n' + 1) : ℕ) : ℝ) + ((rG L.sc : ℝ) * TT.card * (⌊c0num L⌋₊ : ℝ) +
        2 * (rG L.sc : ℝ) * n' * (⌊cG L⌋₊ : ℝ))) * L.sc.x ^ Scale.A ≤ L.sc.a - cG L := by
    rw [hkR]
    refine le_trans ?_ hsize
    have hB : (((8 * (DIIf K L p n' + 1) : ℕ) : ℝ) + ((rG L.sc : ℝ) * TT.card * (⌊c0num L⌋₊ : ℝ) +
        2 * (rG L.sc : ℝ) * n' * (⌊cG L⌋₊ : ℝ))) ≤
        (8 * ((DIIf K L p n' : ℝ) + 1)) + ((rG L.sc : ℝ) * (TT.card : ℝ) * c0num L +
          2 * (rG L.sc : ℝ) * (n' : ℝ) * cG L) := by
      push_cast
      have : 2 * (rG L.sc : ℝ) * n' * (⌊cG L⌋₊ : ℝ) ≤ 2 * (rG L.sc : ℝ) * (n' : ℝ) * cG L :=
        mul_le_mul_of_nonneg_left hcpp (by positivity)
      have : (rG L.sc : ℝ) * TT.card * (⌊c0num L⌋₊ : ℝ) ≤ (rG L.sc : ℝ) * (TT.card : ℝ) * c0num L :=
        mul_le_mul_of_nonneg_left (Nat.floor_le hc0nn) (by positivity)
      linarith
    have hA : (0 : ℝ) ≤ (D.R.k : ℝ) ^ 3 * (rG L.sc : ℝ) ^ 2 * (TT.card : ℝ) * Qp L.sc p ^ 5 := by
      unfold Qp; positivity
    have hB0 : (0 : ℝ) ≤ (((8 * (DIIf K L p n' + 1) : ℕ) : ℝ) + ((rG L.sc : ℝ) * TT.card * (⌊c0num L⌋₊ : ℝ) +
        2 * (rG L.sc : ℝ) * n' * (⌊cG L⌋₊ : ℝ))) := by positivity
    have e1 : C * (D.R.k : ℝ) ^ 3 * (rG L.sc : ℝ) ^ 2 * (TT.card : ℝ) *
        ((p : ℝ) ^ goodG' (rG L.sc) L.sc.delta1 (hG L.sc) L.sc.x) ^ 5 = C * ((D.R.k : ℝ) ^ 3 * (rG L.sc : ℝ) ^ 2 * (TT.card : ℝ) * Qp L.sc p ^ 5) := by
      unfold Qp Gp; ring
    have e2 : K.szII * (D.R.k : ℝ) ^ 3 * (rG L.sc : ℝ) ^ 2 * (TT.card : ℝ) * Qp L.sc p ^ 5 =
        K.szII * ((D.R.k : ℝ) ^ 3 * (rG L.sc : ℝ) ^ 2 * (TT.card : ℝ) * Qp L.sc p ^ 5) := by ring
    rw [e1, e2]
    apply mul_le_mul_of_nonneg_right _ hxA.le
    exact mul_le_mul (mul_le_mul_of_nonneg_right hCs hA) hB hB0 (mul_nonneg (hC0.trans hCs) hA)
  have key := h p W Qq O Kf ι σ j w n' (D.R.k - 1) (rG L.sc) TT (L1 D L.sc p) (L2 D L.sc) L.sc.delta1 (hG L.sc)
    L.sc.x lam0 a b (L.sc.a - cG L) (L.sc.x ^ Scale.A) ⌊cG L⌋₊ ⌊c0num L⌋₊ (DIIf K L p n') (8 * (DIIf K L p n' + 1))
    hS h13 hr2 hOrb hN1 hWt hrY hLa hN1r h256' hDp le_rfl hSize

  have hT : Formalism.MainNotions.tableLineDegreeFive.tBound C p (rG L.sc) TT.card (orbitWindowCount (rG L.sc) L.sc.delta1 (hG L.sc) L.sc.x) (L1 D L.sc p)
      (goodG' (rG L.sc) L.sc.delta1 (hG L.sc) L.sc.x) n' (D.R.k - 1 + 1) ⌊cG L⌋₊ ⌊c0num L⌋₊ (L.sc.a - cG L) ≤
      ((⌈tIIf K L p n' TT.card⌉₊ : ℕ) : ℝ) := by
    refine le_trans ?_ (Nat.le_ceil _)
    unfold Formalism.MainNotions.tableLineDegreeFive.tBound tIIf
    rw [hkR, ← hN1e]
    have hpk : (0 : ℝ) < (p : ℝ) * (D.R.k : ℝ) := mul_pos hp0 hk0
    have hz : (p : ℝ) ^ (-(L1 D L.sc p : ℝ)) = (p : ℝ) ^ (-(L1 D L.sc p : ℤ)) := by
      rw [← Real.rpow_intCast]; push_cast; ring_nf
    have hzpos : (0 : ℝ) ≤ (p : ℝ) ^ (-(L1 D L.sc p : ℤ)) := zpow_nonneg hp0.le _
    have i1 : Formalism.MainNotions.tableLineDegreeFive.La C (N1 L.sc) (L.sc.a - cG L) * (L.sc.a - cG L) / ((p : ℝ) * D.R.k) ≤
        La K L.sc * L.sc.a / ((p : ℝ) * D.R.k) :=
      div_le_div_of_nonneg_right (mul_le_mul hLaCK (by linarith) hapos.le (hLaC.trans hLaCK)) hpk.le
    have i2 : (L.sc.a - cG L) * (p : ℝ) ^ (-(L1 D L.sc p : ℤ)) ≤ L.sc.a * (p : ℝ) ^ (-(L1 D L.sc p : ℝ)) := by
      rw [hz]; exact mul_le_mul_of_nonneg_right (by linarith) hzpos
    have hin0 : 0 ≤ Formalism.MainNotions.tableLineDegreeFive.La C (N1 L.sc) (L.sc.a - cG L) * (L.sc.a - cG L) / ((p : ℝ) * D.R.k) +
        (L.sc.a - cG L) * (p : ℝ) ^ (-(L1 D L.sc p : ℤ)) + (⌊c0num L⌋₊ : ℝ) +
        (D.R.k : ℝ) * (p : ℝ) ^ goodG' (rG L.sc) L.sc.delta1 (hG L.sc) L.sc.x := by
      have : 0 ≤ Formalism.MainNotions.tableLineDegreeFive.La C (N1 L.sc) (L.sc.a - cG L) * (L.sc.a - cG L) / ((p : ℝ) * D.R.k) :=
        div_nonneg (mul_nonneg hLaC hapos.le) hpk.le
      have : 0 ≤ (L.sc.a - cG L) * (p : ℝ) ^ (-(L1 D L.sc p : ℤ)) := mul_nonneg hapos.le hzpos
      positivity
    have hin : Formalism.MainNotions.tableLineDegreeFive.La C (N1 L.sc) (L.sc.a - cG L) * (L.sc.a - cG L) / ((p : ℝ) * D.R.k) +
        (L.sc.a - cG L) * (p : ℝ) ^ (-(L1 D L.sc p : ℤ)) + (⌊c0num L⌋₊ : ℝ) +
        (D.R.k : ℝ) * (p : ℝ) ^ goodG' (rG L.sc) L.sc.delta1 (hG L.sc) L.sc.x ≤
        La K L.sc * L.sc.a / ((p : ℝ) * D.R.k) + L.sc.a * (p : ℝ) ^ (-(L1 D L.sc p : ℝ)) + c0num L +
        (D.R.k : ℝ) * Qp L.sc p := by
      unfold Qp Gp; linarith [Nat.floor_le hc0nn]
    have hC' : C * (rG L.sc : ℝ) * (TT.card : ℝ) ≤ K.tII * (rG L.sc : ℝ) * (TT.card : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCt hr0) hcard
    have hlast : 2 * (rG L.sc : ℝ) * (n' : ℝ) * (⌊cG L⌋₊ : ℝ) ≤ 2 * (rG L.sc : ℝ) * (n' : ℝ) * cG L :=
      mul_le_mul_of_nonneg_left hcpp (by positivity)
    have := mul_le_mul hC' hin hin0 (mul_nonneg (mul_nonneg (hC0.trans hCt) hr0) hcard)
    linarith
  have hκ : min 1 (C * (TT.card : ℝ) * (rG L.sc : ℝ) ^ 2 * ((D.R.k - 1 + 1 : ℕ) : ℝ) / L.sc.x ^ Scale.A) ≤
      kapIIf K L TT.card := by
    unfold kapIIf
    rw [hkR, Real.rpow_neg hx0.le, div_eq_mul_inv]
    apply min_le_min le_rfl
    apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hxA.le)
    have : (0 : ℝ) ≤ (TT.card : ℝ) * (rG L.sc : ℝ) ^ 2 * (D.R.k : ℝ) := by positivity
    have e1 : C * (TT.card : ℝ) * (rG L.sc : ℝ) ^ 2 * (D.R.k : ℝ) = C * ((TT.card : ℝ) * (rG L.sc : ℝ) ^ 2 * (D.R.k : ℝ)) := by ring
    have e2 : K.kII * (TT.card : ℝ) * (rG L.sc : ℝ) ^ 2 * (D.R.k : ℝ) = K.kII * ((TT.card : ℝ) * (rG L.sc : ℝ) ^ 2 * (D.R.k : ℝ)) := by ring
    rw [e1, e2]; exact mul_le_mul_of_nonneg_right hCk this
  exact LPprime_mono_kappa hκ (LPprime_min_one (key _ hT))
end Formalism.MainNotions.G.Joints
