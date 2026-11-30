-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.lifted_column_congruence
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:18:03.279221+00:00
-- url     : https://prove2.me/submissions/9d97c392-1229-4647-b6d7-06a124c9ce92

import Definitions.hex_a6.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ColStepFactor
import Definitions.hex_2d.hex_5b.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftedColumnCongruence
import Theorems.hex_e5.hex_51.Thm_Formalism_MainNotions_LemmaBAlt_lift_KKc
import Theorems.hex_3d.hex_69.Thm_Formalism_MainNotions_LemmaBAlt_SgW_map
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_70.hex_04.Thm_Formalism_MainNotions_LemmaBAlt_Inv_main
import Theorems.hex_0d.hex_88.Thm_Formalism_MainNotions_LemmaBAlt_oS_top
import Theorems.hex_0c.hex_4b.Thm_Formalism_MainNotions_LemmaBAlt_piR_ker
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable (p f : ℕ) [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Algebra (WF p f) O] {N r K : ℕ}
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution (S : UniformizedDVR p O) (LL : LiftLetters (Fin N)) (g : Matrix (Fin (r + K)) (Fin (r + K)) (WF p f))
    (hg : IsGLW g) (z : ℤ) (mu : Fin (N + 1) → Fin (r + K) → ℤ) (c : ℤ) (hmono : Monotone LL.pos)
    (hz : ∀ i, LL.pos i ≤ z)
    (hposc : ∀ i j : Fin N, i < j → IsUsed mu c i → IsCostly mu c j → LL.pos i < LL.pos j)
    (HV : SgVanish LL mu c) (hS2 : ∀ J, plTanCol O mu c J = SgW O LL mu c N J) (J : Finset (Fin (r + K))) :
    InWj S.w (liftSubst p f O S.w r LL g (KKc p f (O := O) LL g z mu c J) -
        C (algebraMap O (KK O) S.w ^ oc (fun i => p ^ (z - LL.pos i).toNat) mu c) *
          powSubst p LL z (plTanCol O mu c J))
      (oc (fun i => p ^ (z - LL.pos i).toNat) mu c + 1) := by
  have : CharP (FF O) p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 (by
    rw [← map_natCast (IsLocalRing.residue O), IsLocalRing.residue_eq_zero_iff]; exact S.p_mem)
  obtain ⟨Y, hY, hYres⟩ := Inv_main p S LL mu c hmono hposc HV N le_rfl z (fun i _ _ => hz i) J
  rw [oS_top] at hY
  set o := oc (fun i => p ^ (z - LL.pos i).toNat) mu c with ho
  let P : Fin N × Fin (r + K) → MvPolynomial (Fin N × Fin (r + K)) O := fun v => X v ^ p ^ (z - LL.pos v.1).toNat
  have hps : ∀ F : MvPolynomial (Fin N × Fin (r + K)) O,
      powSubst p LL z F = MvPolynomial.map (algebraMap O (KK O)) (aeval P F) := by
    intro F
    induction F using MvPolynomial.induction_on with
    | C a => simp [powSubst, MvPolynomial.algebraMap_eq]
    | add F G hF hG => simp only [map_add, hF, hG]
    | mul_X F v hF => simp [powSubst, hF, P] at hF ⊢
  have hres : ∀ F : MvPolynomial (Fin N × Fin (r + K)) ℤ,
      MvPolynomial.map (IsLocalRing.residue O) (aeval P (MvPolynomial.map (Int.castRingHom O) F)) =
        piS p O LL.pos z F := by
    intro F
    induction F using MvPolynomial.induction_on with
    | C a => simp [piS]
    | add F G hF hG => simp only [map_add, hF, hG]
    | mul_X F v hF => simp [piS, hF, P] at hF ⊢
  set Q := aeval P (SgW O LL mu c N J) with hQ
  have hQres : MvPolynomial.map (IsLocalRing.residue O) Q = piS p O LL.pos z (SgW ℤ LL mu c N J) := by
    rw [hQ, ← SgW_map (Int.castRingHom O) LL mu c N J, hres]
  obtain ⟨T, hT⟩ := piR_ker p S (Y - Q) (by rw [map_sub, hYres, hQres, sub_self])
  have key : liftSubst p f O S.w r LL g (KKc p f (O := O) LL g z mu c J) -
      C (algebraMap O (KK O) S.w ^ o) * powSubst p LL z (plTanCol O mu c J) =
      MvPolynomial.map (algebraMap O (KK O)) (C (S.w ^ (o + 1)) * T) := by
    rw [lift_KKc p f S.w LL g hg z mu c J, hY, hS2 J, hps, ← hQ, ← map_pow]
    have e : (C ((algebraMap O (KK O)) S.w ^ o) : MvPolynomial (Fin N × Fin (r + K)) (KK O)) =
        MvPolynomial.map (algebraMap O (KK O)) (C (S.w ^ o)) := by
      rw [map_C, map_pow (algebraMap O (KK O))]
    rw [e, ← map_mul, ← map_sub, ← mul_sub, hT, ← mul_assoc, ← C_mul, ← pow_succ]
  intro m
  refine ⟨T.coeff m, ?_⟩
  rw [key, coeff_map, coeff_C_mul]
end Formalism.MainNotions.LemmaBAlt
