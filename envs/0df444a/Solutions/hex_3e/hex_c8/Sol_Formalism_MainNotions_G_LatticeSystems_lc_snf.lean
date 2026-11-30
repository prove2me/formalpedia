-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.lc_snf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:44:39.815261+00:00
-- url     : https://prove2.me/submissions/77a1b328-4113-4e39-a1fc-7464bdf4e45d

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_5e.hex_e7.Thm_Formalism_MainNotions_G_LatticeSystems_smith_normal_form_card
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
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
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution {W Qq : Type} [CommRing W] [IsDomain W] [IsPrincipalIdealRing W] [Field Qq] [Algebra W Qq]
    [IsFractionRing W Qq] (p n' r k : ℕ) (hp0 : (p : W) ≠ 0) (e : Edge W Qq k) (he : IsEdge p n' r e) :
    ∃ (b' : Fin k → (Fin k → Qq)) (a : Fin k → W),
      e.tgt = Submodule.span W (Set.range b') ∧
      e.src = Submodule.span W (Set.range fun i => a i • b' i) ∧
      (∀ i, a i ∣ (p : W)) ∧
      Nat.card (↥e.tgt ⧸ Submodule.comap e.tgt.subtype e.src) = ∏ i, Nat.card (W ⧸ Ideal.span {a i}) := by
  classical
  obtain ⟨-, ⟨gL, hgL, hL⟩, hle, hpL, -⟩ := he
  obtain ⟨φ, hφ⟩ : ∃ φ : (Fin k → W) →ₗ[W] (Fin k → Qq),
      φ = Fintype.linearCombination W (fun (c : Fin k) (i : Fin k) => gL i c) := ⟨_, rfl⟩
  have hφr : LinearMap.range φ = e.tgt := by
    rw [hL, hφ]; exact Fintype.range_linearCombination W _
  have hφi : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h1 : gL.mulVec (fun c => algebraMap W Qq (x c)) = 0 := by
      funext i
      have h0 := congrFun hx i
      rw [hφ] at h0
      simp only [Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at h0
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      rw [← h0]
      apply Finset.sum_congr rfl
      intro c _
      rw [Algebra.smul_def, mul_comm]
    have h2 := Matrix.eq_zero_of_mulVec_eq_zero hgL.ne_zero h1
    funext c
    exact (IsFractionRing.injective W Qq) (by simpa using congrFun h2 c)
  obtain ⟨N, hN⟩ : ∃ N : Submodule W (Fin k → W), N = e.src.comap φ := ⟨_, rfl⟩
  have hpN : ∀ x, (p : W) • x ∈ N := fun x => by
    rw [hN, Submodule.mem_comap, map_smul]
    exact hpL _ (hφr ▸ LinearMap.mem_range_self φ x)
  obtain ⟨bT, a, hNs, hdiv, hcd⟩ := smith_normal_form_card p k hp0 N hpN
  refine ⟨fun i => φ (bT i), a, ?_, ?_, hdiv, ?_⟩
  · rw [← hφr, LinearMap.range_eq_map, ← bT.span_eq, Submodule.map_span, ← Set.range_comp]
    rfl
  · have h1 : e.src = N.map φ := by
      rw [hN, Submodule.map_comap_eq, hφr]
      exact (inf_eq_right.2 hle).symm
    rw [h1, hNs, Submodule.map_span, ← Set.range_comp]
    congr 2
    funext i
    simp only [Function.comp_apply, map_smul]
  · obtain ⟨φ', hφ'⟩ : ∃ φ' : (Fin k → W) ≃ₗ[W] e.tgt, ∀ x, ((φ' x : e.tgt) : Fin k → Qq) = φ x :=
      ⟨(LinearEquiv.ofInjective φ hφi).trans (LinearEquiv.ofEq _ _ hφr), fun x => rfl⟩
    have hmap : N.map (φ' : (Fin k → W) →ₗ[W] e.tgt) = Submodule.comap e.tgt.subtype e.src := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [hN] at hx
        show ((φ' x : e.tgt) : Fin k → Qq) ∈ e.src
        rw [hφ']
        exact hx
      · intro hy
        refine ⟨φ'.symm y, ?_, by simp⟩
        rw [hN]
        show φ (φ'.symm y) ∈ e.src
        rw [← hφ', LinearEquiv.apply_symm_apply]
        exact hy
    rw [← Nat.card_congr (Submodule.Quotient.equiv N _ φ' hmap).toEquiv, hcd]
end Formalism.MainNotions.G.LatticeSystems
