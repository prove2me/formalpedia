-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.pc_count
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:38:40.332767+00:00
-- url     : https://prove2.me/submissions/7cabfb54-7d8b-4ecf-8184-d25e0e41d629

import Definitions.hex_4c.hex_04.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdStandardLarge
import Definitions.hex_9b.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TopDegreeLeTwoB
import Definitions.hex_4b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds
import Definitions.hex_c7.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_PairCount
import Theorems.hex_d3.hex_ec.Thm_Formalism_MainNotions_ColumnSystems_Pf_pc_shape
import Theorems.hex_41.hex_58.Thm_Formalism_MainNotions_ColumnSystems_Pf_pcEnc_inj
import Theorems.hex_83.hex_aa.Thm_Formalism_MainNotions_ColumnSystems_Pf_pcEnc_abs
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {s r : ℕ} {A : ℕ} {Ai Ci : Fin s → ℕ} {M : ℕ} (hA : ∀ i, Ai i ≤ M) (hC : ∀ i, Ci i ≤ M) :
    (pairSet r A Ai Ci).ncard ≤ (2 * (A + (2 * s + 1) * M) + 1) ^ ((2 * s + 3) * (2 * s + 1)) := by
  classical
  set T : ℤ := (A : ℤ) + (2 * (s : ℤ) + 1) * M with hTdef
  have hT0 : 0 ≤ T := by positivity
  have hbd : ∀ {mu : Fin (2 * s + 1 + 1) → Fin (r + 1) → ℤ}, IsChain (kLetters A Ai Ci) mu → ∀ n idx, |mu n idx| ≤ T := by
    intro mu h n idx
    refine (pc_shape hA hC h n idx).2.2.trans ?_
    have hn : (n.val : ℤ) ≤ 2 * (s : ℤ) + 1 := by have := n.2; omega
    have hM : (0 : ℤ) ≤ (M : ℤ) := Int.natCast_nonneg _
    have hA0 : (0 : ℤ) ≤ (A : ℤ) := Int.natCast_nonneg _
    have := mul_le_mul_of_nonneg_right hn hM
    split_ifs <;> linarith
  have hzero : ∀ {mu : Fin (2 * s + 1 + 1) → Fin (r + 1) → ℤ}, IsChain (kLetters A Ai Ci) mu → ∀ n (i : Fin (r + 1)),
      s + 1 ≤ i.val → i.val + s < r + 1 → mu n i = 0 := by
    intro mu h n i h1 h2
    have hn := n.2
    have hsh := pc_shape hA hC h n i
    have hU : pcU n.val ≤ i.val := by unfold pcU; split_ifs <;> omega
    have hL : i.val + pcL n.val < r + 1 := by unfold pcL; omega
    exact le_antisymm (hsh.1 hU) (hsh.2.1 hL)
  let tgt : Finset ((Fin (2 * s + 1 + 1) → Fin (2 * s + 1) → ℤ) × (Fin (2 * s + 1) → ℤ)) :=
    (Fintype.piFinset fun _ => Fintype.piFinset fun _ => Finset.Icc (-T) T) ×ˢ
      (Fintype.piFinset fun _ => Finset.Icc (-T) T)
  have hlamb : ∀ x ∈ pairSet r A Ai Ci, ∀ i, |x.2 i| ≤ T := by
    intro x hx i
    have h1 := abs_le.mp (hbd hx.1 (Fin.last _) i.succ)
    have h2 := abs_le.mp (hbd hx.1 (Fin.last _) i.castSucc)
    have h3 := hx.2 i
    exact abs_le.mpr ⟨by linarith [h1.1, h3.1], by linarith [h2.2, h3.2]⟩
  have hlamz : ∀ x ∈ pairSet r A Ai Ci, ∀ i : Fin r, s + 1 ≤ i.val → i.val + s < r → x.2 i = 0 := by
    intro x hx i h1 h2
    have h3 := hx.2 i
    have hsh1 := pc_shape hA hC hx.1 (Fin.last _) i.castSucc
    have hsh2 := pc_shape hA hC hx.1 (Fin.last _) i.succ
    have hl : (Fin.last (2 * s + 1)).val = 2 * s + 1 := rfl
    have hU : pcU (Fin.last (2 * s + 1)).val ≤ (i.castSucc : Fin (r + 1)).val := by
      rw [hl]; show pcU (2 * s + 1) ≤ i.val; unfold pcU; split_ifs <;> omega
    have hL : (i.succ : Fin (r + 1)).val + pcL (Fin.last (2 * s + 1)).val < r + 1 := by
      rw [hl, Fin.val_succ]; unfold pcL; omega
    exact le_antisymm (h3.2.trans (hsh1.1 hU)) ((hsh2.2.1 hL).trans h3.1)
  have hle := Set.ncard_le_ncard_of_injOn (s := pairSet r A Ai Ci) (t := (tgt : Set _))
    (fun x => (fun n => pcEnc (r + 1) s (x.1 n), pcEnc r s x.2))
    (by
      intro x hx
      simp only [tgt, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Fintype.mem_piFinset]
      exact ⟨fun n q => pcEnc_abs hT0 (hbd hx.1 n) q, fun q => pcEnc_abs hT0 (hlamb x hx) q⟩)
    (by
      intro x hx y hy hxy
      simp only [Prod.mk.injEq] at hxy
      refine Prod.ext ?_ ?_
      · funext n
        exact pcEnc_inj (hzero hx.1 n) (hzero hy.1 n) (congrFun hxy.1 n)
      · exact pcEnc_inj (hlamz x hx) (hlamz y hy) hxy.2)
    (Finset.finite_toSet tgt)
  rw [Set.ncard_coe_finset] at hle
  refine hle.trans (le_of_eq ?_)
  have hc : (Finset.Icc (-T) T).card = 2 * (A + (2 * s + 1) * M) + 1 := by
    rw [Int.card_Icc]
    have : T + 1 - -T = ((2 * (A + (2 * s + 1) * M) + 1 : ℕ) : ℤ) := by rw [hTdef]; push_cast; ring
    rw [this, Int.toNat_natCast]
  simp only [tgt, Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hc]
  rw [← pow_mul, ← pow_add]
  congr 1
  ring
end Formalism.MainNotions.ColumnSystems.Pf
