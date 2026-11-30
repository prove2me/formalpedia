-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.Col.symbol_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:33:48.152716+00:00
-- url     : https://prove2.me/submissions/a15640e3-8c51-4418-bc30-c7d95db2e84e

import Definitions.hex_b9.hex_ad.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_NotCostlyZero
import Definitions.hex_f9.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_JointTypeLatticeSaturated
import Definitions.hex_41.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_SymbolEq
import Theorems.hex_e2.hex_66.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_colH_one
import Theorems.hex_d2.hex_bf.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_hsOf_kaS
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ec.hex_bb.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_KG_congr
import Theorems.hex_6b.hex_27.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_KG_one
import Theorems.hex_31.hex_ff.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_KG_shift
import Theorems.hex_c0.hex_47.Thm_Formalism_MainNotions_G_GLWeightTheory_homRepresentation_apply
import Theorems.hex_8a.hex_2d.Thm_Formalism_MainNotions_G_GLWeightTheory_prodRepresentation_apply
import Theorems.hex_43.hex_ca.Thm_Formalism_MainNotions_G_GLWeightTheory_restrictRepresentation_coe
import Theorems.hex_42.hex_88.Thm_Formalism_MainNotions_G_GLWeightTheory_restricted_operator_coe
import Theorems.hex_93.hex_8b.Thm_Formalism_MainNotions_LemmaBAlt_B2_Kcol_eq_KG
import Theorems.hex_e2.hex_bb.Thm_Formalism_MainNotions_LemmaBAlt_B2_map_KG
import Theorems.hex_d0.hex_7d.Thm_Formalism_MainNotions_LemmaBAlt_joinI_pl
import Theorems.hex_9c.hex_22.Thm_Formalism_MainNotions_LemmaBAlt_joinI_tan
import Theorems.hex_b7.hex_9f.Thm_Formalism_MainNotions_LemmaBAlt_tanPart_join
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
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.LemmaBAlt Formalism.MainNotions.LemmaBAlt.B2
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf Formalism.MainNotions.ColumnSystems.Pf.Col
variable {N K : ℕ} {vecc : Fin N → Bool} {B : Fin N → ℕ} {ka : Fin (N + 1) → Fin K → ℤ} {nu : ℕ → ℤ}
namespace Formalism.MainNotions.ColumnSystems.Pf.Col
theorem _root_.solution (h : PH vecc B ka nu) (R : Type) [CommRing R] {P : Type} [CommRing P]
    (Ψ : MvPolynomial (Fin (N + 1) × Fin (1 + K)) R →+* P) (c : ℤ) (I'' : Finset (Fin K)) :
    Ψ (plTanCol R (muP nu ka) c (Jc nu N c I'')) =
      (∏ t ∈ range (N + 1), if nu t < c ∧ c ≤ nu (t + 1) then Ψ (xOf R (N + 1) (1 + K) t (Fin.castAdd K 0)) else 1) *
        KG c (hsOf ka c) (fun a b => Ψ (xOf R (N + 1) (1 + K) (a + 1) (Fin.natAdd 1 b))) N I'' := by
  unfold plTanCol Jc
  rw [joinI_pl, joinI_tan, map_mul]
  have hpl : plPart (muP nu ka) = fun t _ => nu t.val := by
    funext t a; simp [plPart, muP, joinPT]
  have htan : tanPart (muP nu ka) = kaS ka := tanPart_join _ _
  rw [hpl, htan]
  congr 1
  ·
    rw [Kcol_eq_KG R (fun (t : Fin (N + 1 + 1)) (_ : Fin 1) => nu t.val) c (N + 1) le_rfl]
    have e1 := map_KG (Ψ.comp (rename (plVar (N := N + 1) (r := 1) (K := K))).toRingHom) c
      (hsOf (fun (t : Fin (N + 1 + 1)) (_ : Fin 1) => nu t.val) c) (xOf R (N + 1) 1) (N + 1)
      (if 1 ≤ c ∧ c ≤ nu (N + 1) then ({0} : Finset (Fin 1)) else ∅)
    have e1' : Ψ (rename (plVar (N := N + 1) (r := 1) (K := K)) (KG c
        (hsOf (fun (t : Fin (N + 1 + 1)) (_ : Fin 1) => nu t.val) c) (xOf R (N + 1) 1) (N + 1)
        (if 1 ≤ c ∧ c ≤ nu (N + 1) then ({0} : Finset (Fin 1)) else ∅))) = _ := e1
    rw [e1']
    have e2 := KG_one (P := P) c (fun t => nu (min t (N + 1))) (by simpa using h.nu0)
      (fun t => by
        rcases Nat.lt_or_ge t (N + 1) with ht | ht
        · rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]; exact h.numono t
        · rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)])
      (hsOf (fun (t : Fin (N + 1 + 1)) (_ : Fin 1) => nu t.val) c)
      (fun t => by unfold hsOf; exact colH_one _ _)
      (fun j m => (Ψ.comp (rename (plVar (N := N + 1) (r := 1) (K := K))).toRingHom) (xOf R (N + 1) 1 j m)) (N + 1)
    simp only [Nat.min_self] at e2
    rw [e2]
    refine Finset.prod_congr rfl fun t ht => ?_
    have ht' : t < N + 1 := Finset.mem_range.1 ht
    rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
    congr 1
    simp [xOf, ht', plVar]
  ·
    rw [Kcol_eq_KG R (kaS ka) c (N + 1) le_rfl]
    have e1 := map_KG (Ψ.comp (rename (tanVar (N := N + 1) (r := 1) (K := K))).toRingHom) c
      (hsOf (kaS ka) c) (xOf R (N + 1) K) (N + 1) I''
    have e1' : Ψ (rename (tanVar (N := N + 1) (r := 1) (K := K)) (KG c (hsOf (kaS ka) c) (xOf R (N + 1) K) (N + 1) I'')) = _ := e1
    rw [e1']
    have h01 : hsOf (kaS ka) c 0 = hsOf (kaS ka) c 1 := by
      rw [hsOf_kaS]
      unfold hsOf
      show colH (0 : Fin K → ℤ) c = colH (ka ⟨min 0 N, by omega⟩) c
      have : (⟨min 0 N, by omega⟩ : Fin (N + 1)) = 0 := Fin.ext (by simp)
      rw [this, h.ka0]
    rw [KG_shift c _ _ h01 N]
    have e3 := KG_congr (P := P) c (hs := fun j => hsOf (kaS ka) c (j + 1)) (hs' := hsOf ka c)
      (x := fun j => (fun m => (Ψ.comp (rename (tanVar (N := N + 1) (r := 1) (K := K))).toRingHom) (xOf R (N + 1) K (j + 1) m)))
      (x' := fun a b => Ψ (xOf R (N + 1) (1 + K) (a + 1) (Fin.natAdd 1 b))) N
      (fun j _ => hsOf_kaS ka c j)
      (fun j hj => by
        funext m
        have : j + 1 < N + 1 := by omega
        simp [xOf, this, tanVar])
    rw [e3]
end Formalism.MainNotions.ColumnSystems.Pf.Col
