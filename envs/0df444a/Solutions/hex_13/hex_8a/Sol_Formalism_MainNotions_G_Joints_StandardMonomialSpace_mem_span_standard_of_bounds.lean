-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.mem_span_standard_of_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:14:14.353236+00:00
-- url     : https://prove2.me/submissions/f52918a6-87d1-4324-a269-1ee228623a7f

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Theorems.hex_0a.hex_70.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_zero
import Theorems.hex_cb.hex_a9.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_pre_succ
import Theorems.hex_73.hex_ab.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_pre_zero
import Theorems.hex_a7.hex_19.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_sDegs_empty
import Theorems.hex_87.hex_5d.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_exists_thr_top
import Theorems.hex_f0.hex_7d.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_exists_thr_bot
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
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G
open Formalism.MainNotions.CovariantDegrees
variable {R : Type} [CommRing R]
namespace Formalism.MainNotions.G.Joints.StandardMonomialSpace
theorem _root_.solution [IsDomain R] {N n : ℕ} [NeZero n] (LL : Letters (Fin N)) (B : Fin N → ℕ)
    (hA3 : ∀ th M : Fin N → ℤ, A3at R N n LL B th M) (A : MvPolynomial (Fin N × Fin n) R) (hA : A ∈ Pol R n B)
    (Bv Bl : Finset ℤ) :
    A ∈ Submodule.span R {G | ∃ P : PPath n N LL B, ∃ I : ℤ → Finset (Fin n), IsSt P.mu I ∧
      (∀ i : Fin (N + 1), (∀ X ∈ Bv, (X : WithTop ℤ) ≤ valS LL (pre i) A → X ≤ P.mu i (lastIdx n)) ∧
        (∀ Y ∈ Bl, lam1S LL (pre i) A ≤ (Y : WithBot ℤ) → P.mu i 0 ≤ Y)) ∧ G = Psi R P.mu I} := by
  by_cases h0 : A = 0
  · rw [h0]; exact Submodule.zero_mem _
  choose th hth using fun k : Fin N => exists_thr_top (valS LL {i | i ≤ k} A) Bv
  choose M hM using fun k : Fin N => exists_thr_bot (lam1S LL {i | i ≤ k} A) Bl
  have hmem : A ∈ {G : MvPolynomial (Fin N × Fin n) R | G ∈ Pol R n B ∧ ∀ i : Fin N,
      ((th i : ℤ) : WithTop ℤ) ≤ valS LL {j | j ≤ i} G ∧ lam1S LL {j | j ≤ i} G ≤ ((M i : ℤ) : WithBot ℤ)} :=
    ⟨hA, fun i => ⟨(hth i).1, (hM i).1⟩⟩
  rw [hA3 th M] at hmem
  refine Submodule.span_mono ?_ hmem
  rintro G ⟨P, I, hI, hc, rfl⟩
  refine ⟨P, I, hI, fun i => ?_, rfl⟩
  induction i using Fin.cases with
  | zero =>
    rw [pre_zero, P.zero]
    constructor
    · intro X _ hX
      unfold valS at hX
      rw [sDegs_empty LL _ A h0] at hX
      simpa using hX
    · intro Y _ hY
      unfold lam1S at hY
      rw [sDegs_empty LL _ A h0] at hY
      simpa using hY
  | succ k =>
    rw [pre_succ]
    exact ⟨fun X hX h => ((hth k).2 X hX h).trans (hc k).1, fun Y hY h => (hc k).2.trans ((hM k).2 Y hY h)⟩
end Formalism.MainNotions.G.Joints.StandardMonomialSpace
