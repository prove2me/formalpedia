-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.tI_le_tIf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:53:04.936824+00:00
-- url     : https://prove2.me/submissions/51f57466-2cb1-4163-8077-8087255d7f38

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
import Theorems.hex_99.hex_29.Thm_Formalism_MainNotions_G_Joints_nearestEven
import Theorems.hex_e6.hex_68.Thm_Formalism_MainNotions_G_Joints_scale_facts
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
open Formalism.MainNotions.G Formalism.BasicNotions
set_option maxHeartbeats 2000000
open Classical
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution (D : D7) (L : SizeData₂ D) (K : Consts) (C : ℝ) (hK : K.Nonneg) (hC0 : 0 ≤ C)
    (hCt1 : 2 * C ≤ K.kappaThresholdOne) (hCt2 : C ≤ K.kappaThresholdTwo) (hc : 0 ≤ cG L) (p n' : ℕ) (TT : Finset (Fin n'))
    (a b : Fin n' → ℤ) (hE : ∃ x ∈ TT, IsTypeV x) (hp1 : (1 : ℝ) < p) (hpb : (p : ℝ) < L.sc.a / L.sc.b')
    (hk : 1 ≤ D.R.k) (hNp : (TT.card : ℝ) ≤ NplusF L.sc n') :
    Formalism.MainNotions.flipOneThree.tI K.La C p n' (D.R.k - 1) TT (Gp L.sc) (N1 L.sc) L.sc.a L.sc.b' ⌊cG L⌋₊
      (8 * (DIf K L p n' + 1)) a b ≤ tIf K L p n' TT a b := by
  obtain ⟨ha1, hb', hX', haX⟩ := scale_facts L.sc
  have hkR : ((D.R.k - 1 : ℕ) : ℝ) + 1 = (D.R.k : ℝ) := by
    rw [Nat.cast_sub hk]; push_cast; ring
  have hk0 : (0 : ℝ) < D.R.k := by exact_mod_cast (show 0 < D.R.k by omega)
  have hp0 : (0 : ℝ) < p := by linarith
  have hLa0 : 0 ≤ La K L.sc := by
    unfold La; exact mul_nonneg (mul_nonneg hK.1 (by positivity)) (Real.log_nonneg ha1.le)
  have hlogb : 0 ≤ Real.logb p L.sc.a := Real.logb_nonneg hp1 ha1.le
  have hcl : ((⌊cG L⌋₊ : ℕ) : ℝ) ≤ cG L := Nat.floor_le hc
  have hN : (0 : ℝ) ≤ (TT.card : ℝ) := Nat.cast_nonneg _
  have hN1 : (0 : ℝ) ≤ (N1 L.sc : ℝ) := Nat.cast_nonneg _
  have hQ : 0 ≤ Qp L.sc p := by unfold Qp; positivity
  have hbp : L.sc.b' ≤ L.sc.a / p := by
    rw [le_div_iff₀ hp0]
    have := (lt_div_iff₀ hb').1 hpb
    linarith

  have hsum : (∑ y ∈ TT.filter (fun y => ¬ IsTypeV y),
        min (b y : ℝ) ((a (Formalism.MainNotions.flipOneThree.yPrev TT y) : ℝ) / (p : ℝ) ^ Formalism.MainNotions.flipOneThree.dPrev TT y)) =
      ∑ y ∈ TT.filter (fun y => ¬ IsTypeV y),
        (if dMinus TT y = 0 then 0 else
          min (b y : ℝ) ((a (posAdd y (n' - dMinus TT y)) : ℝ) / (p : ℝ) ^ dMinus TT y)) := by
    refine Finset.sum_congr rfl fun y hy => ?_
    obtain ⟨hne, hd, hyp⟩ := nearestEven TT y (Finset.mem_filter.1 hy).2 hE
    rw [if_neg hne, hd, hyp]
  unfold Formalism.MainNotions.flipOneThree.tI tIf
  dsimp only
  rw [hsum, hkR]

  have i1a : L.sc.b' / p ≤ L.sc.a / (p : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ hp0 (by positivity)]
    have := (le_div_iff₀ hp0).1 hbp
    nlinarith
  have i1b : Formalism.MainNotions.flipOneThree.LaI K.La (N1 L.sc) L.sc.a * L.sc.b' / (D.R.k : ℝ) ≤
      La K L.sc * L.sc.a / ((p : ℝ) * D.R.k) := by
    have hL : Formalism.MainNotions.flipOneThree.LaI K.La (N1 L.sc) L.sc.a = La K L.sc := rfl
    rw [hL]
    have e : La K L.sc * L.sc.a / ((p : ℝ) * D.R.k) = La K L.sc * (L.sc.a / p) / D.R.k := by
      field_simp
    rw [e]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbp hLa0) hk0.le
  have hin69 : 0 ≤ L.sc.a / (p : ℝ) ^ 2 + La K L.sc * L.sc.a / ((p : ℝ) * D.R.k) := by positivity
  have hL : Formalism.MainNotions.flipOneThree.LaI K.La (N1 L.sc) L.sc.a * L.sc.a / ((p : ℝ) * D.R.k) = La K L.sc * L.sc.a / ((p : ℝ) * D.R.k) := rfl
  have t1 : C * (TT.card : ℝ) * (N1 L.sc : ℝ) * (L.sc.a / (p : ℝ) ^ 2 + L.sc.b' / p +
        Formalism.MainNotions.flipOneThree.LaI K.La (N1 L.sc) L.sc.a * L.sc.a / (p * (D.R.k : ℝ)) +
        Formalism.MainNotions.flipOneThree.LaI K.La (N1 L.sc) L.sc.a * L.sc.b' / (D.R.k : ℝ)) ≤
      K.kappaThresholdOne * (TT.card : ℝ) * (N1 L.sc : ℝ) * (L.sc.a / (p : ℝ) ^ 2 + La K L.sc * L.sc.a / ((p : ℝ) * D.R.k)) := by
    rw [hL]
    have hin : L.sc.a / (p : ℝ) ^ 2 + L.sc.b' / p + La K L.sc * L.sc.a / ((p : ℝ) * D.R.k) +
        Formalism.MainNotions.flipOneThree.LaI K.La (N1 L.sc) L.sc.a * L.sc.b' / (D.R.k : ℝ) ≤
        2 * (L.sc.a / (p : ℝ) ^ 2 + La K L.sc * L.sc.a / ((p : ℝ) * D.R.k)) := by linarith
    have hNN : 0 ≤ (TT.card : ℝ) * (N1 L.sc : ℝ) := mul_nonneg hN hN1
    have key := mul_le_mul_of_nonneg_left hin (mul_nonneg hC0 hNN)
    calc C * (TT.card : ℝ) * (N1 L.sc : ℝ) * (L.sc.a / (p : ℝ) ^ 2 + L.sc.b' / p +
          La K L.sc * L.sc.a / ((p : ℝ) * D.R.k) + Formalism.MainNotions.flipOneThree.LaI K.La (N1 L.sc) L.sc.a * L.sc.b' / (D.R.k : ℝ))
        = C * ((TT.card : ℝ) * (N1 L.sc : ℝ)) * (L.sc.a / (p : ℝ) ^ 2 + L.sc.b' / p +
          La K L.sc * L.sc.a / ((p : ℝ) * D.R.k) + Formalism.MainNotions.flipOneThree.LaI K.La (N1 L.sc) L.sc.a * L.sc.b' / (D.R.k : ℝ)) := by ring
      _ ≤ C * ((TT.card : ℝ) * (N1 L.sc : ℝ)) * (2 * (L.sc.a / (p : ℝ) ^ 2 + La K L.sc * L.sc.a / ((p : ℝ) * D.R.k))) := key
      _ = (2 * C) * ((TT.card : ℝ) * (N1 L.sc : ℝ) * (L.sc.a / (p : ℝ) ^ 2 + La K L.sc * L.sc.a / ((p : ℝ) * D.R.k))) := by ring
      _ ≤ K.kappaThresholdOne * ((TT.card : ℝ) * (N1 L.sc : ℝ) * (L.sc.a / (p : ℝ) ^ 2 + La K L.sc * L.sc.a / ((p : ℝ) * D.R.k))) :=
          mul_le_mul_of_nonneg_right hCt1 (mul_nonneg hNN hin69)
      _ = _ := by ring

  have hc8 : (((8 * (DIf K L p n' + 1) : ℕ) : ℝ)) + C * (TT.card : ℝ) * (D.R.k : ℝ) * Real.logb p L.sc.a +
      4 * (TT.card : ℝ) * ((⌊cG L⌋₊ : ℕ) : ℝ) + 2 * (n' : ℝ) * ((⌊cG L⌋₊ : ℕ) : ℝ) ≤ c6f K L p n' := by
    push_cast
    unfold c6f
    have hNp0 : (0 : ℝ) ≤ NplusF L.sc n' := hN.trans hNp
    have hT2 : (0 : ℝ) ≤ K.kappaThresholdTwo := hC0.trans hCt2
    have e1 : C * (TT.card : ℝ) * (D.R.k : ℝ) * Real.logb p L.sc.a ≤
        K.kappaThresholdTwo * NplusF L.sc n' * (D.R.k : ℝ) * Real.logb p L.sc.a := by
      have := mul_le_mul hCt2 hNp hN hT2
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hk0.le) hlogb
    have e2 : 4 * (TT.card : ℝ) * ((⌊cG L⌋₊ : ℕ) : ℝ) ≤ 4 * NplusF L.sc n' * cG L := by
      have := mul_le_mul hNp hcl (Nat.cast_nonneg _) hNp0
      linarith
    have e3 := mul_le_mul_of_nonneg_left hcl (by positivity : (0 : ℝ) ≤ 2 * (n' : ℝ))
    push_cast at e2 e3
    linarith
  have hin2 : (p : ℝ) ^ Gp L.sc * ((((8 * (DIf K L p n' + 1) : ℕ) : ℝ)) + C * (TT.card : ℝ) * (D.R.k : ℝ) *
        Real.logb p L.sc.a + 4 * (TT.card : ℝ) * ((⌊cG L⌋₊ : ℕ) : ℝ) + 2 * (n' : ℝ) * ((⌊cG L⌋₊ : ℕ) : ℝ)) +
        (D.R.k : ℝ) * (p : ℝ) ^ Gp L.sc + (D.R.k : ℝ) * Real.logb p L.sc.a + ((⌊cG L⌋₊ : ℕ) : ℝ) ≤
      Qp L.sc p * c6f K L p n' + (D.R.k : ℝ) * Qp L.sc p +
        (D.R.k : ℝ) * Real.logb p L.sc.a + cG L := by
    have := mul_le_mul_of_nonneg_left hc8 hQ
    unfold Qp at this ⊢
    linarith
  have hin20 : 0 ≤ Qp L.sc p * c6f K L p n' + (D.R.k : ℝ) * Qp L.sc p +
      (D.R.k : ℝ) * Real.logb p L.sc.a + cG L := by
    have : 0 ≤ K.kappaThresholdTwo := hC0.trans hCt2
    have hNp0 : (0 : ℝ) ≤ NplusF L.sc n' := hN.trans hNp
    have : 0 ≤ c6f K L p n' := by unfold c6f; positivity
    positivity
  have hin2' : 0 ≤ (p : ℝ) ^ Gp L.sc * ((((8 * (DIf K L p n' + 1) : ℕ) : ℝ)) + C * (TT.card : ℝ) * (D.R.k : ℝ) *
        Real.logb p L.sc.a + 4 * (TT.card : ℝ) * ((⌊cG L⌋₊ : ℕ) : ℝ) + 2 * (n' : ℝ) * ((⌊cG L⌋₊ : ℕ) : ℝ)) +
        (D.R.k : ℝ) * (p : ℝ) ^ Gp L.sc + (D.R.k : ℝ) * Real.logb p L.sc.a + ((⌊cG L⌋₊ : ℕ) : ℝ) := by positivity
  have t2 := mul_le_mul (mul_le_mul_of_nonneg_right hCt2 hN) hin2 hin2' (mul_nonneg (hC0.trans hCt2) hN)
  have t3 : 2 * (n' : ℝ) * ((⌊cG L⌋₊ : ℕ) : ℝ) ≤ 2 * (n' : ℝ) * cG L :=
    mul_le_mul_of_nonneg_left hcl (by positivity)
  linarith
end Formalism.MainNotions.G.Joints
