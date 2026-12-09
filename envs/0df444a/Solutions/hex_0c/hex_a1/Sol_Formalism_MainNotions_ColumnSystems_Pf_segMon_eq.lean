-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.segMon_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T20:37:46.669235+00:00
-- url     : https://prove2.me/submissions/28e98556-3650-4019-8a01-2fbf599718fa

import Definitions.hex_ab.hex_22.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_DensitySumsAndDomination
import Definitions.hex_2e.hex_85.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_SegmentBlockOfMonomial
import Theorems.hex_49.hex_6c.Thm_Formalism_MainNotions_ColumnSystems_Pf_prod_uTop
import Theorems.hex_da.hex_eb.Thm_Formalism_MainNotions_ColumnSystems_Pf_ioA_X
import Theorems.hex_33.hex_94.Thm_Formalism_MainNotions_ColumnSystems_Pf_ioA_mEps
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_9d.hex_1b.Thm_Formalism_GM_FrozenVariableComponents_comb_castSucc
import Theorems.hex_6e.hex_62.Thm_Formalism_GM_FrozenVariableComponents_comb_last
import Theorems.hex_10.hex_3f.Thm_Formalism_GM_FrozenVariableComponents_etaPart_apply
import Theorems.hex_68.hex_34.Thm_Formalism_GM_FrozenVariableComponents_etaPart_comb
import Theorems.hex_9d.hex_6b.Thm_Formalism_GM_FrozenVariableComponents_llPart_apply
import Theorems.hex_dc.hex_c6.Thm_Formalism_GM_FrozenVariableComponents_llPart_comb
import Theorems.hex_3b.hex_cb.Thm_Formalism_GM_M_FB_evVal_castSucc
import Theorems.hex_b5.hex_f9.Thm_Formalism_GM_M_FB_evVal_last
import Theorems.hex_7a.hex_72.Thm_Formalism_GM_M_FB_ext_castSucc
import Theorems.hex_27.hex_4e.Thm_Formalism_GM_M_FB_ext_last
import Theorems.hex_12.hex_5c.Thm_Formalism_GM_M_FB_res_apply
import Theorems.hex_f0.hex_3f.Thm_Formalism_GM_M_FB_res_ext
import Theorems.hex_21.hex_b4.Thm_Formalism_GM_M_FB_snoc_deg_castSucc
import Theorems.hex_65.hex_e6.Thm_Formalism_GM_M_FB_snoc_deg_last
import Theorems.hex_47.hex_68.Thm_Formalism_GM_M_FB_snoc_vec_castSucc
import Theorems.hex_0d.hex_48.Thm_Formalism_GM_M_FB_snoc_vec_last
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_71.hex_62.Thm_Formalism_MainNotions_ColumnSystems_Pf_cthL_apply
import Theorems.hex_42.hex_9d.Thm_Formalism_MainNotions_ColumnSystems_Pf_sl_Z
import Theorems.hex_31.hex_41.Thm_Formalism_MainNotions_ColumnSystems_Pf_sl_xi
import Theorems.hex_c5.hex_65.Thm_Formalism_MainNotions_ColumnSystems_Pf_sv_Z
import Theorems.hex_98.hex_09.Thm_Formalism_MainNotions_ColumnSystems_Pf_sv_xi
import Theorems.hex_8c.hex_cd.Thm_Formalism_MainNotions_ColumnSystems_Pf_symbol_level_last
import Theorems.hex_73.hex_ff.Thm_Formalism_MainNotions_ColumnSystems_Pf_symbol_variable_last
import Theorems.hex_c0.hex_47.Thm_Formalism_MainNotions_G_GLWeightTheory_homRepresentation_apply
import Theorems.hex_8a.hex_2d.Thm_Formalism_MainNotions_G_GLWeightTheory_prodRepresentation_apply
import Theorems.hex_43.hex_ca.Thm_Formalism_MainNotions_G_GLWeightTheory_restrictRepresentation_coe
import Theorems.hex_42.hex_88.Thm_Formalism_MainNotions_G_GLWeightTheory_restricted_operator_coe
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
attribute [local simp] Formalism.GM.FrozenVariableComponents.comb_castSucc
attribute [local simp] Formalism.GM.FrozenVariableComponents.comb_last
attribute [local simp] Formalism.GM.FrozenVariableComponents.etaPart_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.etaPart_comb
attribute [local simp] Formalism.GM.FrozenVariableComponents.llPart_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.llPart_comb
attribute [local simp] Formalism.GM.M.FB.evVal_castSucc
attribute [local simp] Formalism.GM.M.FB.evVal_last
attribute [local simp] Formalism.GM.M.FB.ext_castSucc
attribute [local simp] Formalism.GM.M.FB.ext_last
attribute [local simp] Formalism.GM.M.FB.res_apply
attribute [local simp] Formalism.GM.M.FB.res_ext
attribute [local simp] Formalism.GM.M.FB.snoc_deg_castSucc
attribute [local simp] Formalism.GM.M.FB.snoc_deg_last
attribute [local simp] Formalism.GM.M.FB.snoc_vec_castSucc
attribute [local simp] Formalism.GM.M.FB.snoc_vec_last
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.ColumnSystems.Pf.cthL_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.homRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.prodRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restrictRepresentation_coe
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restricted_operator_coe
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
open Formalism.MainNotions.G MvPolynomial
variable (O : Type) [CommRing O] [IsDomain O] (C0 CE1 CE2 : ℝ) (X : Loc) (j : Fin (numSeg X.TT))
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (ju : Fin (X.seg C0 CE1 CE2 j).t → ℕ) (jp : ℕ) (du : Fin (2 * segS X.TT j + 1) → ℕ) (A : MonH X)
    (γ : Fin X.m → ℕ)
    (hz0 : ∀ i : Fin (segS X.TT j), (i : ℕ) < (X.seg C0 CE1 CE2 j).sigma →
      coarseA X.p (X.seg C0 CE1 CE2 j) (segmentBlockOfMonomial C0 CE1 CE2 X j ju jp du A) i - (segmentBlockOfMonomial C0 CE1 CE2 X j ju jp du A).w i =
        z0A C0 CE1 CE2 X j A i)
    (hy0 : A ((topEnd X j, false), 0) = 0) (hγ : ∀ c : Fin X.m, A ((topEnd X j, false), c.succ) = γ c) :
    segMon O X j A =
      digitMon (KK O) C0 CE1 CE2 X j (segmentBlockOfMonomial C0 CE1 CE2 X j ju jp du A) *
        sTopMon (KK O) X.p C0 CE1 CE2 X j (segmentBlockOfMonomial C0 CE1 CE2 X j ju jp du A) *
      (ioA (KK O) X.p C0 CE1 CE2 X j (rename (chainEmb (2 * segS X.TT j + 1) X.m (X.seg C0 CE1 CE2 j).t)
          (mEps (KK O) (ezA C0 CE1 CE2 X j A) (eyA C0 CE1 CE2 X j A) (axA X j A))) *
        ioA (KK O) X.p C0 CE1 CE2 X j (∏ l : Fin (X.seg C0 CE1 CE2 j).t,
          (MvPolynomial.X (scalZ (2 * segS X.TT j + 1) X.m (X.seg C0 CE1 CE2 j).t (Fin.castSucc l)) ^
              z0A C0 CE1 CE2 X j A (uTop (X.seg C0 CE1 CE2 j) l) *
            MvPolynomial.X (scalS (2 * segS X.TT j + 1) X.m (X.seg C0 CE1 CE2 j).t (Fin.castSucc l)) ^
              y0A C0 CE1 CE2 X j A (uTop (X.seg C0 CE1 CE2 j) l))) *
        ioA (KK O) X.p C0 CE1 CE2 X j
          (MvPolynomial.X (scalZ (2 * segS X.TT j + 1) X.m (X.seg C0 CE1 CE2 j).t (Fin.last _)) ^ A ((topEnd X j, true), 0)) *
        ioA (KK O) X.p C0 CE1 CE2 X j (∏ c, MvPolynomial.X (xiVar (2 * segS X.TT j + 1) X.m (X.seg C0 CE1 CE2 j).t c) ^ γ c)) := by
  classical
  set P := fun i => (X.seg C0 CE1 CE2 j).P X.p i with hP
  set Xz : Fin (segS X.TT j) → Fin (X.m + 1) → RHH O X := fun i c => MvPolynomial.X ((topOdd X j i, true), c) with hXz
  set Xy : Fin (segS X.TT j) → Fin (X.m + 1) → RHH O X := fun i c => MvPolynomial.X ((topOdd X j i, false), c) with hXy

  have i2 : ioA (KK O) X.p C0 CE1 CE2 X j (∏ l : Fin (X.seg C0 CE1 CE2 j).t,
          (MvPolynomial.X (scalZ (2 * segS X.TT j + 1) X.m (X.seg C0 CE1 CE2 j).t (Fin.castSucc l)) ^
              z0A C0 CE1 CE2 X j A (uTop (X.seg C0 CE1 CE2 j) l) *
            MvPolynomial.X (scalS (2 * segS X.TT j + 1) X.m (X.seg C0 CE1 CE2 j).t (Fin.castSucc l)) ^
              y0A C0 CE1 CE2 X j A (uTop (X.seg C0 CE1 CE2 j) l))) =
      ∏ l : Fin (X.seg C0 CE1 CE2 j).t, ((fun i => (Xz i 0 ^ P i) ^ z0A C0 CE1 CE2 X j A i *
        (Xy i 0 ^ P i) ^ y0A C0 CE1 CE2 X j A i) (uTop (X.seg C0 CE1 CE2 j) l)) := by
    simp only [map_prod, map_mul, map_pow, ioA_X]
    refine Finset.prod_congr rfl fun l _ => ?_
    unfold scalZ scalS
    rw [sv_Z, sl_Z, sv_Z, sl_Z]
    rfl
  have i3 : ioA (KK O) X.p C0 CE1 CE2 X j
      (MvPolynomial.X (scalZ (2 * segS X.TT j + 1) X.m (X.seg C0 CE1 CE2 j).t (Fin.last _)) ^ A ((topEnd X j, true), 0)) =
      MvPolynomial.X ((topEnd X j, true), 0) ^ A ((topEnd X j, true), 0) := by
    rw [map_pow, ioA_X]
    unfold scalZ
    rw [symbol_variable_last, symbol_level_last, pow_one]
    rfl
  have i4 : ioA (KK O) X.p C0 CE1 CE2 X j
      (∏ c, MvPolynomial.X (xiVar (2 * segS X.TT j + 1) X.m (X.seg C0 CE1 CE2 j).t c) ^ γ c) =
      ∏ c : Fin X.m, MvPolynomial.X ((topEnd X j, false), c.succ) ^ γ c := by
    simp only [map_prod, map_pow, ioA_X]
    refine Finset.prod_congr rfl fun c _ => ?_
    unfold xiVar
    rw [sv_xi, sl_xi, pow_one]
  rw [ioA_mEps, i2, i3, i4]

  have hS : sTopMon (KK O) X.p C0 CE1 CE2 X j (segmentBlockOfMonomial C0 CE1 CE2 X j ju jp du A) =
      ∏ i : Fin (segS X.TT j), if (i : ℕ) < (X.seg C0 CE1 CE2 j).sigma then
        (fun i => (Xz i 0 ^ P i) ^ z0A C0 CE1 CE2 X j A i * (Xy i 0 ^ P i) ^ y0A C0 CE1 CE2 X j A i) i else 1 := by
    unfold sTopMon
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases h : (i : ℕ) < (X.seg C0 CE1 CE2 j).sigma
    · rw [if_pos h, if_pos h, hz0 i h]
      have : (segmentBlockOfMonomial C0 CE1 CE2 X j ju jp du A).sg i = y0A C0 CE1 CE2 X j A i := by
        show (if (i : ℕ) < (X.seg C0 CE1 CE2 j).sigma then _ else 0) = _
        rw [if_pos h]
      rw [this, pow_mul, pow_mul]
    · rw [if_neg h, if_neg h]
  rw [hS]

  have hodd : ∀ i : Fin (segS X.TT j), ∏ c : Fin (X.m + 1),
      (Xz i c ^ A ((topOdd X j i, true), c) * Xy i c ^ A ((topOdd X j i, false), c)) =
      (∏ c : Fin (X.m + 1), (Xz i c ^ (A ((topOdd X j i, true), c) % P i) * Xy i c ^ (A ((topOdd X j i, false), c) % P i))) *
      ((Xz i 0 ^ P i) ^ z0A C0 CE1 CE2 X j A i * (Xy i 0 ^ P i) ^ y0A C0 CE1 CE2 X j A i) *
      ∏ c : Fin X.m, ((Xz i c.succ ^ P i) ^ ezA C0 CE1 CE2 X j A i c * (Xy i c.succ ^ P i) ^ eyA C0 CE1 CE2 X j A i c) := by
    intro i
    have e1 : ∀ c : Fin (X.m + 1), Xz i c ^ A ((topOdd X j i, true), c) * Xy i c ^ A ((topOdd X j i, false), c) =
        (Xz i c ^ (A ((topOdd X j i, true), c) % P i) * Xy i c ^ (A ((topOdd X j i, false), c) % P i)) *
        ((Xz i c ^ P i) ^ (A ((topOdd X j i, true), c) / P i) * (Xy i c ^ P i) ^ (A ((topOdd X j i, false), c) / P i)) := by
      intro c
      conv_lhs => rw [← Nat.mod_add_div (A ((topOdd X j i, true), c)) (P i),
        ← Nat.mod_add_div (A ((topOdd X j i, false), c)) (P i)]
      rw [pow_add, pow_add, pow_mul, pow_mul]
      ring
    rw [Finset.prod_congr rfl fun c _ => e1 c, Finset.prod_mul_distrib, mul_assoc]
    congr 1
    rw [Fin.prod_univ_succ]
    rfl
  unfold segMon digitMon
  rw [Finset.prod_congr rfl fun i _ => hodd i, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    prod_uTop (X.seg C0 CE1 CE2 j) (fun i => (Xz i 0 ^ P i) ^ z0A C0 CE1 CE2 X j A i * (Xy i 0 ^ P i) ^ y0A C0 CE1 CE2 X j A i)]
  have hend : ∏ c : Fin (X.m + 1), ((MvPolynomial.X ((topEnd X j, true), c) : RHH O X) ^ A ((topEnd X j, true), c) *
      MvPolynomial.X ((topEnd X j, false), c) ^ A ((topEnd X j, false), c)) =
      (∏ c : Fin X.m, MvPolynomial.X ((topEnd X j, true), c.succ) ^ axA X j A c) *
      MvPolynomial.X ((topEnd X j, true), 0) ^ A ((topEnd X j, true), 0) *
      ∏ c : Fin X.m, MvPolynomial.X ((topEnd X j, false), c.succ) ^ γ c := by
    rw [Fin.prod_univ_succ, hy0, pow_zero, mul_one, Finset.prod_mul_distrib]
    simp only [hγ]
    unfold axA
    ring
  rw [hend]
  show (∏ i, ∏ c : Fin (X.m + 1), (Xz i c ^ (A ((topOdd X j i, true), c) % P i) *
      Xy i c ^ (A ((topOdd X j i, false), c) % P i))) * _ * _ * _ =
    (∏ i, ∏ c : Fin (X.m + 1), (Xz i c ^ (A ((topOdd X j i, true), c) % P i) *
      Xy i c ^ (A ((topOdd X j i, false), c) % P i))) * _ * _
  ring
end Formalism.MainNotions.ColumnSystems.Pf
