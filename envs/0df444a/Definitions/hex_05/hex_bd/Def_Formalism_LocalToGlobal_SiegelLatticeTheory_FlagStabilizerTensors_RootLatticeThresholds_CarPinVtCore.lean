-- Prove2me | Definitions.hex_05.hex_bd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarPinVtCore
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarPinVtCore
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T04:15:30.807467+00:00
-- url     : https://prove2.me/theorems/05bd2bbf-1363-5846-a618-14a73eb04ea1
-- title:
--   Car Pin Vt Core
-- statement:
--   Definitions and structural lemmas for Car Pin Vt Core, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarPinVtCore.lean

import Mathlib
import Definitions.hex_24.hex_41.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PackageTie
import Definitions.hex_08.hex_00.Def_Formalism_HermitianCurvature_StatementB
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
open scoped InnerProductSpace
namespace Formalism.L2.SG.Pf.Carrier.CarPinVt
section Trace
variable {H' H : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [FiniteDimensional ℂ H']
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
end Trace
section Tensor
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V' : ι → Type*} [∀ i, NormedAddCommGroup (V' i)]
  [∀ i, InnerProductSpace ℂ (V' i)] [∀ i, FiniteDimensional ℂ (V' i)]
  {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [FiniteDimensional ℂ H']
def tB (t' : (∀ i, V' i) → H') (k : ∀ i, Fin (Module.finrank ℂ (V' i))) : H' :=
  t' (fun i => stdOrthonormalBasis ℂ (V' i) (k i))
theorem tB_orthonormal (t' : (∀ i, V' i) → H') (ht : ∀ x y, ⟪t' x, t' y⟫_ℂ = ∏ i, ⟪x i, y i⟫_ℂ) :
    Orthonormal ℂ (tB t') := by
  rw [orthonormal_iff_ite]
  intro k l
  simp only [tB, ht]
  have hs : ∀ i, ⟪stdOrthonormalBasis ℂ (V' i) (k i), stdOrthonormalBasis ℂ (V' i) (l i)⟫_ℂ =
      if k i = l i then 1 else 0 := fun i =>
    orthonormal_iff_ite.mp (stdOrthonormalBasis ℂ (V' i)).orthonormal (k i) (l i)
  simp_rw [hs]
  rw [Finset.prod_boole]
  by_cases h : k = l
  · subst h
    simp
  · rw [if_neg h, if_neg]
    intro hall
    exact h (funext fun i => hall i (Finset.mem_univ i))
theorem inner_tB_self_sum (t' : (∀ i, V' i) → H') (ht : ∀ x y, ⟪t' x, t' y⟫_ℂ = ∏ i, ⟪x i, y i⟫_ℂ)
    (x : ∀ i, V' i) : ⟪t' x, t' x⟫_ℂ = ∑ k, ⟪t' x, tB t' k⟫_ℂ * ⟪tB t' k, t' x⟫_ℂ := by
  simp only [tB, ht]
  calc ∏ i, ⟪x i, x i⟫_ℂ = ∏ i, ∑ j, ⟪x i, stdOrthonormalBasis ℂ (V' i) j⟫_ℂ *
        ⟪stdOrthonormalBasis ℂ (V' i) j, x i⟫_ℂ := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [OrthonormalBasis.sum_inner_mul_inner]
    _ = _ := by
        rw [Finset.prod_univ_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.prod_mul_distrib]
theorem mem_span_tB (t' : (∀ i, V' i) → H') (ht : ∀ x y, ⟪t' x, t' y⟫_ℂ = ∏ i, ⟪x i, y i⟫_ℂ)
    (x : ∀ i, V' i) : t' x ∈ Submodule.span ℂ (Set.range (tB t')) := by

  have hon := tB_orthonormal t' ht
  set v := t' x with hv
  set u := ∑ k, ⟪tB t' k, v⟫_ℂ • tB t' k with hu
  have huu : ⟪u, u⟫_ℂ = ∑ k, ⟪v, tB t' k⟫_ℂ * ⟪tB t' k, v⟫_ℂ := by
    rw [hu, hon.inner_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_conj_symm]
  have hvu : ⟪v, u⟫_ℂ = ⟪u, u⟫_ℂ := by
    rw [huu]
    conv_lhs => rw [hu]
    rw [inner_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_smul_right, mul_comm]
  have huv : ⟪u, v⟫_ℂ = ⟪u, u⟫_ℂ := by
    rw [← inner_conj_symm, hvu, inner_conj_symm]
  have hvv : ⟪v, v⟫_ℂ = ⟪u, u⟫_ℂ := by
    rw [huu, hv]
    exact inner_tB_self_sum t' ht x
  have hz : ⟪v - u, v - u⟫_ℂ = 0 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hvu, huv, hvv]
    ring
  have hvu' : v = u := sub_eq_zero.mp (inner_self_eq_zero.mp hz)
  rw [hvu', hu]
  exact Submodule.sum_mem _ fun k _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
def tONB (t' : (∀ i, V' i) → H') (ht : ∀ x y, ⟪t' x, t' y⟫_ℂ = ∏ i, ⟪x i, y i⟫_ℂ)
    (hsp : Submodule.span ℂ (Set.range t') = ⊤) : OrthonormalBasis (∀ i, Fin (Module.finrank ℂ (V' i))) ℂ H' :=
  OrthonormalBasis.mk (tB_orthonormal t' ht) (by
    rw [← hsp]
    exact Submodule.span_le.mpr (by rintro _ ⟨x, rfl⟩; exact mem_span_tB t' ht x))
variable {V : ι → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℂ (V i)]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
end Tensor
end Formalism.L2.SG.Pf.Carrier.CarPinVt


