-- Prove2me | solution 1 for GlobalTheory.OverCompare.IsRow.mem_stabFun_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:12:45.081396+00:00
-- url     : https://prove2.me/submissions/93fe6942-eb31-498f-88f7-3e39434aa091

import Mathlib
import Definitions.hex_6b.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SplittingProjection
import Definitions.hex_04.hex_72.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_OverPlaceIntegralForm
import Definitions.hex_d2.hex_86.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsGlobalUniformizerResidueRepresentatives
import Definitions.hex_39.hex_3d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SplitUnitaryGroupIso
import Definitions.hex_ef.hex_96.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Transport
import Definitions.hex_8e.hex_04.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stabstd
import Definitions.hex_93.hex_80.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValuedAlgebraMapLtOneIff
import Theorems.hex_78.hex_16.Thm_GlobalTheory_OverCompare_mul_inv_mulVec
import Theorems.hex_90.hex_0c.Thm_GlobalTheory_OverCompare_IsFrame_exists_coord
import Theorems.hex_bb.hex_ea.Thm_GlobalTheory_OverCompare_IsFrame_mem_stabGL_iff
import Theorems.hex_87.hex_8d.Thm_GlobalTheory_OverCompare_rowEval_single
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
open GlobalTheory GlobalTheory.OverCompare
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions
open scoped TensorProduct
variable {K : Type} [Field K] {O : ValuationSubring K} {n : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.OverCompare
namespace IsRow
theorem _root_.solution {Λ : Submodule O (n → K)} {b : GL n K} (h : IsFrame Λ b)
    {f : Λ →ₗ[O] IsLocalRing.ResidueField O} {φ : n → O ⧸ IsLocalRing.maximalIdeal O}
    (hf : IsRow b f φ) (g : GL n K) :
    g ∈ stabFun Λ f ↔ b⁻¹ * g * b ∈ congPre (algebraMap O K) (IsLocalRing.maximalIdeal O)
      (GlobalTheory.IndefiniteRowSideFullHecke.OverPlaceIntegralForm.stabRow φ) := by
  have key : ∀ (u : GL n O), bc (algebraMap O K) u = b⁻¹ * g * b → ∀ z : n → O,
      (g : Matrix n n K) *ᵥ ((b : Matrix n n K) *ᵥ fun i => (z i : K)) =
        (b : Matrix n n K) *ᵥ fun i => (((u : Matrix n n O) *ᵥ z) i : K) := by
    intro u hu z
    have h1 : (fun i => (((u : Matrix n n O) *ᵥ z) i : K)) =
        ((bc (algebraMap O K) u : GL n K) : Matrix n n K) *ᵥ fun i => (z i : K) := by
      funext i
      exact RingHom.map_mulVec (algebraMap O K) _ _ _
    rw [h1, hu, Units.val_mul, Units.val_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      mul_inv_mulVec]
  have sum : ∀ (u : GL n O) (z : n → O),
      rowEval φ ((u : Matrix n n O) *ᵥ z) =
        rowEval (φ ᵥ* ((redGL (IsLocalRing.maximalIdeal O) u : GL n _) : Matrix n n _)) z := by
    intro u z
    have h1 : ∀ i, Ideal.Quotient.mk (IsLocalRing.maximalIdeal O) (((u : Matrix n n O) *ᵥ z) i) =
        (((redGL (IsLocalRing.maximalIdeal O) u : GL n _) : Matrix n n _) *ᵥ
          fun j => Ideal.Quotient.mk _ (z j)) i := fun i => RingHom.map_mulVec _ _ _ _
    simp only [rowEval, h1]
    exact Matrix.dotProduct_mulVec φ _ _
  constructor
  · rintro ⟨hg, hg'⟩
    obtain ⟨u, hu⟩ := (h.mem_stabGL_iff g).1 hg
    refine ⟨u, ?_, hu⟩
    show φ ᵥ* ((redGL (IsLocalRing.maximalIdeal O) u : GL n _) : Matrix n n _) = φ
    funext j
    have h1 := hg' ⟨_, (h _).2 fun i => ((Pi.single j 1 : n → O) i).2⟩
    rw [hf _ _ (key u hu _), hf _ _ rfl, sum] at h1
    have h2 : ∀ ψ : n → O ⧸ IsLocalRing.maximalIdeal O, rowEval ψ (Pi.single j 1) = ψ j :=
      fun ψ => by rw [rowEval_single, map_one, mul_one]
    exact (h2 _).symm.trans (h1.trans (h2 _))
  · rintro ⟨u, hu, hu'⟩
    have hu2 : φ ᵥ* ((redGL (IsLocalRing.maximalIdeal O) u : GL n _) : Matrix n n _) = φ := hu
    refine ⟨(h.mem_stabGL_iff g).2 ⟨u, hu'⟩, fun x => ?_⟩
    obtain ⟨z, hz⟩ := h.exists_coord x
    rw [hf x z hz, hf _ ((u : Matrix n n O) *ᵥ z) (by rw [← key u hu', ← hz]), sum, hu2]
end IsRow
end GlobalTheory.OverCompare
