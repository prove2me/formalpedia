-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.restEdgeCount
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:40:28.702263+00:00
-- url     : https://prove2.me/submissions/9af32efc-994d-4f1d-b4f2-17f0c3b8646a

import Definitions.hex_c0.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MapMDetUnit
import Definitions.hex_ad.hex_c9.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoUpperBoundSmallDepth
import Theorems.hex_ac.hex_06.Thm_Formalism_MainNotions_flipOneThree_Pf_emb_inj
import Theorems.hex_8b.hex_a7.Thm_Formalism_MainNotions_flipOneThree_Pf_phi_col
import Theorems.hex_6e.hex_4e.Thm_Formalism_MainNotions_flipOneThree_Pf_famT
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_92.hex_c2.Thm_Formalism_MainNotions_flipOneThree_Pf_transport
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
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.LatticeSystems
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution : RestEdgeCount := by
  intro p n' R k hk L hL
  haveI hmax : (Ideal.span {(p : R.W)}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible R.std.1.p_unif
  letI : Field (R.W ⧸ Ideal.span {(p : R.W)}) := Ideal.Quotient.field _
  haveI := R.std.1.frac_alt
  have hcard : Nat.card (R.W ⧸ Ideal.span {(p : R.W)}) = p ^ n' := R.std.1.res_card
  have hp5 : 5 ≤ p := R.std.1.five_le
  have hq2 : 2 ≤ p ^ n' := le_trans (by omega) (Nat.le_self_pow (by have := R.std.1.two_le; omega) p)
  haveI : Finite (R.W ⧸ Ideal.span {(p : R.W)}) := Nat.finite_of_card_ne_zero (by rw [hcard]; omega)
  haveI : Finite (Projectivization (R.W ⧸ Ideal.span {(p : R.W)}) (Fin k → R.W ⧸ Ideal.span {(p : R.W)})) := by
    unfold Projectivization
    infer_instance
  set Ne := Nat.card (Projectivization (R.W ⧸ Ideal.span {(p : R.W)}) (Fin k → R.W ⧸ Ideal.span {(p : R.W)}))
  let eqv := Finite.equivFin (Projectivization (R.W ⧸ Ideal.span {(p : R.W)}) (Fin k → R.W ⧸ Ideal.span {(p : R.W)}))
  set cc : Fin Ne → Fin k → R.W ⧸ Ideal.span {(p : R.W)} := fun i => (eqv.symm i).rep with hccdef
  have hc0 : ∀ i, cc i ≠ 0 := fun i => Projectivization.rep_nonzero _
  choose jj hjj using fun i => Function.ne_iff.mp (hc0 i)
  have hjj' : ∀ i, cc i (jj i) ≠ 0 := fun i => by simpa using hjj i
  choose aa haa using fun i l => Ideal.Quotient.mk_surjective (cc i l * (cc i (jj i))⁻¹)
  have hres : ∀ i l, R.res (aa i l) = cc i l * (cc i (jj i))⁻¹ := haa
  have hA : ∀ i l, R.res (aa i l) * cc i (jj i) = cc i l := by
    intro i l
    rw [hres, mul_assoc, inv_mul_cancel₀ (hjj' i), mul_one]
  have hf := fun i => famT R (cc i) (jj i) (aa i) (hA i)
  let es : Fin Ne → Edge R.W R.Qq k := fun i =>
    ⟨colSpan R.W (mapM (VT R (jj i) (aa i)) * dj (jj i) (p : R.Qq)), colSpan R.W (1 : Matrix (Fin k) (Fin k) R.Qq)⟩
  have hinj : Function.Injective es := by
    intro i i' hii
    have hsrc := congrArg Edge.src hii
    have key : ∀ l, cc i l = cc i' l * (cc i' (jj i'))⁻¹ * cc i (jj i') := by
      intro l
      by_cases hl : l = jj i'
      · subst hl
        rw [mul_inv_cancel₀ (hjj' i'), one_mul]
      · have hmem := (hf i').2.2 l hl
        have hmem' : (emb (fun l' => VT R (jj i') (aa i') l' l) : Fin k → R.Qq) ∈ (es i).src := by
          rw [hsrc]
          exact hmem
        obtain ⟨w, hw, hphi⟩ := (hf i).2.1 _ hmem'
        have hw' := emb_inj R hw
        rw [← hw', phi_col R (cc i) (jj i') (aa i') l hl, hres] at hphi
        linear_combination hphi
    have hv : (cc i (jj i') * (cc i' (jj i'))⁻¹) • cc i' = cc i := by
      funext l
      rw [Pi.smul_apply, smul_eq_mul, key l]
      ring
    have hne : cc i (jj i') * (cc i' (jj i'))⁻¹ ≠ 0 := by
      intro h0
      apply hc0 i
      rw [← hv, h0, zero_smul]
    have key2 : Projectivization.mk (R.W ⧸ Ideal.span {(p : R.W)}) (cc i) (hc0 i) =
        Projectivization.mk (R.W ⧸ Ideal.span {(p : R.W)}) (cc i') (hc0 i') :=
      (Projectivization.mk_eq_mk_iff _ _ _ _ _).2 ⟨Units.mk0 _ hne, by rw [Units.smul_def, Units.val_mk0]; exact hv⟩
    apply eqv.symm.injective
    rw [← Projectivization.mk_rep (eqv.symm i), ← Projectivization.mk_rep (eqv.symm i')]
    exact key2
  obtain ⟨es', hinj', hedge', htgt', -⟩ := transport R L hL es hinj (fun i => (hf i).1)
  refine ⟨Ne, es', hinj', fun i => ⟨hedge' i, htgt' i rfl⟩, ?_⟩
  have hV : Nat.card (Fin k → R.W ⧸ Ideal.span {(p : R.W)}) = (p ^ n') ^ k := by
    rw [Nat.card_fun, hcard, Nat.card_fin]
  have h1 : (p ^ n') ^ k - 1 = Ne * (p ^ n' - 1) := by
    have h2 := Projectivization.card (R.W ⧸ Ideal.span {(p : R.W)}) (Fin k → R.W ⧸ Ideal.span {(p : R.W)})
    rwa [hV, hcard] at h2
  have hqk : 1 ≤ (p ^ n') ^ k := Nat.one_le_pow _ _ (by omega)
  have h1' : (((p ^ n' : ℕ) : ℝ)) ^ k - 1 = (Ne : ℝ) * (((p ^ n' : ℕ) : ℝ) - 1) := by
    have h3 := congrArg (Nat.cast : ℕ → ℝ) h1
    rw [Nat.cast_sub hqk, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p ^ n'), Nat.cast_pow, Nat.cast_one] at h3
    exact h3
  have hq2' : (2 : ℝ) ≤ ((p ^ n' : ℕ) : ℝ) := by exact_mod_cast hq2
  unfold gaussianNumber
  rw [div_le_iff₀ (by linarith)]
  linarith
end Formalism.MainNotions.flipOneThree.Pf
