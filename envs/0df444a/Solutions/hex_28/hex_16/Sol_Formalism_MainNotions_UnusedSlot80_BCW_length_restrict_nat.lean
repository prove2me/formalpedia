-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.BCW.length_restrict_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:04:40.843239+00:00
-- url     : https://prove2.me/submissions/cefd324f-c3d4-4b7b-ba2c-855c725c1485

import Definitions.hex_f9.hex_be.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangeMapMemLattice
import Definitions.hex_e2.hex_00.Def_Formalism_SharpRestriction_LevelLetterCocycles_LengthRestrictNat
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
open Classical TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.BCW
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
variable {O O' : Type} [CommRing O] [CommRing O'] [Algebra O O'] [IsLocalRing O']
namespace Formalism.MainNotions.UnusedSlot80.BCW
theorem _root_.solution (n : ℕ) : ∀ (M : Type) [AddCommGroup M] [Module O' M] [Module O M]
    [IsScalarTower O O' M], Module.length O' M = n →
    Module.length O M = Module.length O (O' ⧸ IsLocalRing.maximalIdeal O') * n := by
  induction n with
  | zero =>
    intro M _ _ _ _ h
    have hs : Subsingleton M := Module.length_eq_zero_iff.1 (by simpa using h)
    rw [Module.length_eq_zero_iff.2 hs]
    simp
  | succ n ih =>
    intro M _ _ _ _ h
    have hfin : IsFiniteLength O' M :=
      Module.length_ne_top_iff.1 (by rw [h]; exact ENat.natCast_ne_top _)
    obtain ⟨_, hA⟩ := isFiniteLength_iff_isNoetherian_isArtinian.1 hfin
    have hnt : Nontrivial M := by
      by_contra hc
      rw [not_nontrivial_iff_subsingleton] at hc
      rw [Module.length_eq_zero_iff.2 hc] at h
      exact absurd h (by norm_cast)
    have hne : ({N : Submodule O' M | N ≠ ⊥} : Set _).Nonempty := ⟨⊤, top_ne_bot⟩
    obtain ⟨N, hN0, hmin⟩ := IsArtinian.set_has_minimal _ hne
    have hat : IsAtom N := ⟨hN0, fun I hI => by
      by_contra hI0
      exact hmin I hI0 hI⟩
    haveI hS : IsSimpleModule O' N := isSimpleModule_iff_isAtom.2 hat
    obtain ⟨I, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.1 hS
    have hIm := IsLocalRing.eq_maximalIdeal hI
    subst hIm
    have hNO : Module.length O N = Module.length O (O' ⧸ IsLocalRing.maximalIdeal O') :=
      (e.restrictScalars O).length_eq
    have hN1 : Module.length O' N = 1 := Module.length_eq_one_iff.2 hS
    have ex' := Module.length_eq_add_of_exact N.subtype N.mkQ (Submodule.injective_subtype N)
      (Submodule.mkQ_surjective N) (LinearMap.exact_subtype_mkQ N)
    have ex := Module.length_eq_add_of_exact (N.subtype.restrictScalars O) (N.mkQ.restrictScalars O)
      (Submodule.injective_subtype N) (Submodule.mkQ_surjective N) (LinearMap.exact_subtype_mkQ N)
    have hQ : Module.length O' (M ⧸ N) = n := by
      rw [h, hN1] at ex'
      cases hL : Module.length O' (M ⧸ N) using ENat.recTopCoe with
      | top => rw [hL] at ex'; simp at ex'
      | coe m =>
        rw [hL] at ex'
        have : n + 1 = 1 + m := by exact_mod_cast ex'
        congr 1; omega
    have hQO := ih (M ⧸ N) hQ
    rw [ex, hNO, hQO]
    push_cast
    ring
end Formalism.MainNotions.UnusedSlot80.BCW
