-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ProGW.congPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:58:31.101317+00:00
-- url     : https://prove2.me/submissions/2acecd4a-c418-45de-9c6c-d3fa25b48f6a

import Mathlib
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_39.hex_3d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SplitUnitaryGroupIso
import Definitions.hex_ef.hex_96.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Transport
import Definitions.hex_10.hex_e4.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_ProGTransfer
import Definitions.hex_64.hex_6c.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_OneAddPowOfSq
import Definitions.hex_ec.hex_b4.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_SmallOrderPrimeLogSumBound
import Definitions.hex_ea.hex_09.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_GramDetIsUnit
import Definitions.hex_15.hex_77.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_Statement
import Definitions.hex_03.hex_29.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_LevelsProGOfSplitAlgebra
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c7.hex_eb.Thm_Formalism_L2_G_Triv_SmallOrderPrimeLogSumBound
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


section
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Topology Filter
open scoped TensorProduct
namespace Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ProGW
open Formalism.UG.P
section Ring
variable {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R] [T2Space R]
  [IsNoetherianRing R]
end Ring
private lemma ent_mul_left_lemma_3 {R : Type} [CommRing R] {k : ℕ} (J : Ideal R)
    (M D : Matrix (Fin k) (Fin k) R) (hD : ∀ i j, D i j ∈ J) (i j : Fin k) : (M * D) i j ∈ J := by
  rw [Matrix.mul_apply]
  exact sum_mem fun l _ => J.mul_mem_left _ (hD l j)
private lemma ent_mul_mul_lemma_5 {R : Type} [CommRing R] {k : ℕ} (J K : Ideal R)
    (D E : Matrix (Fin k) (Fin k) R) (hD : ∀ i j, D i j ∈ J) (hE : ∀ i j, E i j ∈ K) (i j : Fin k) :
    (D * E) i j ∈ J * K := by
  rw [Matrix.mul_apply]
  exact sum_mem fun l _ => Ideal.mul_mem_mul (hD i l) (hE l j)
private lemma ent_pow_sub_one_lemma_6 {R : Type} [CommRing R] {k : ℕ} (J : Ideal R)
    (B : Matrix (Fin k) (Fin k) R) (hB : ∀ i j, (B - 1) i j ∈ J) (n : ℕ) (i j : Fin k) :
    (B ^ n - 1) i j ∈ J := by
  rw [← geom_sum_mul B n]
  exact ent_mul_left_lemma_3 J _ _ hB i j
section Iw
variable {F : Type} [Field F] [NumberField F]
end Iw
open Formalism.UG.P
section Lift
variable {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n]
end Lift
section Link
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end Link
end Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ProGW
namespace Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
end Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
end
end

set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Topology Filter
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ProGW
open Formalism.UG.P
namespace Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ProGW
theorem _root_.solution {R : Type} [CommRing R] (I : Ideal R) (g k : ℕ) (hg : (g : R) ∈ I)
    (A : Matrix (Fin k) (Fin k) R) (hA : ∀ i j, (A - 1) i j ∈ I) (m : ℕ) (i j : Fin k) :
    (A ^ (g ^ m) - 1) i j ∈ I ^ (m + 1) := by
  induction m generalizing i j with
  | zero => simpa using hA i j
  | succ m ih =>
    have hB : ∀ a b, (A ^ (g ^ m) - 1) a b ∈ I ^ (m + 1) := ih
    have hE : ∀ a b, (∑ t ∈ Finset.range g, ((A ^ (g ^ m)) ^ t - 1)) a b ∈ I ^ (m + 1) := by
      intro a b
      rw [Matrix.sum_apply]
      exact sum_mem fun t _ => ent_pow_sub_one_lemma_6 _ _ hB t a b
    have hS : ∑ t ∈ Finset.range g, (A ^ (g ^ m)) ^ t =
        ∑ t ∈ Finset.range g, ((A ^ (g ^ m)) ^ t - 1) + g • (1 : Matrix (Fin k) (Fin k) R) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, sub_add_cancel]
    have hkey : A ^ (g ^ (m + 1)) - 1 =
        (∑ t ∈ Finset.range g, ((A ^ (g ^ m)) ^ t - 1)) * (A ^ (g ^ m) - 1) + g • (A ^ (g ^ m) - 1) := by
      rw [pow_succ, pow_mul, ← geom_sum_mul (A ^ (g ^ m)) g, hS, add_mul, smul_mul_assoc, one_mul]
    rw [hkey, Matrix.add_apply, Matrix.smul_apply, nsmul_eq_mul]
    have h2 : I ^ (m + 1) * I ^ (m + 1) ≤ I ^ (m + 1 + 1) := by
      rw [← pow_add]
      exact Ideal.pow_le_pow_right (by omega)
    refine add_mem (h2 (ent_mul_mul_lemma_5 _ _ _ _ hE hB i j)) ?_
    rw [pow_succ' I (m + 1)]
    exact Ideal.mul_mem_mul hg (hB i j)
end Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ProGW
