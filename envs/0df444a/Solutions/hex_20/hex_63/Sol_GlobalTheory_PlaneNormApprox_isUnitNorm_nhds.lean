-- Prove2me | solution 1 for GlobalTheory.PlaneNormApprox.isUnitNorm_nhds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:13:15.244686+00:00
-- url     : https://prove2.me/submissions/42e3fd8b-4ac5-45b2-b24b-2783759ac3de

import Mathlib
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_e6.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitNormOne
import Definitions.hex_24.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianFormFiniteZerosOnLineCmExt
import Definitions.hex_7d.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquaringOpenAtOneOfCompleteTwoNeZero
import Definitions.hex_78.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitNormGramDetRationalApproximation
import Theorems.hex_6a.hex_1d.Thm_GlobalTheory_PlaneNormApprox_exists_lam
import Theorems.hex_cb.hex_9c.Thm_P2M_GlobalTheory_PlaneNormApprox_two_ne_zero__fc60b0afdff9
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_5f.hex_28.Thm_GlobalTheory_PlaneNorm_IsUnitNorm_isUnit
import Theorems.hex_aa.hex_cb.Thm_GlobalTheory_sqOpen_of_two_ne_zero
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
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published GlobalTheory.PlaneNorm Topology
open scoped TensorProduct
open GlobalTheory GlobalTheory.PlaneNormApprox
variable {F E : Type} [Field F] [Field E] [Algebra F E]
variable [NumberField F] [NumberField E] (K : Type) [NontriviallyNormedField K] [CompleteSpace K] [Algebra F K]
variable [IsModuleTopology K (K ⊗[F] E)] [IsTopologicalRing (K ⊗[F] E)]
namespace GlobalTheory.PlaneNormApprox
theorem _root_.solution {σ : E →ₐ[F] E} (h : IsCMExt F E σ) {a₀ : K ⊗[F] E} (ha : IsUnitNorm K σ a₀)
    (hfix : sigR K σ a₀ = a₀) : ∀ᶠ b in 𝓝 a₀, sigR K σ b = b → IsUnitNorm K σ b := by
  obtain ⟨lam, hlam⟩ := exists_lam K h
  have h2 := two_ne_zero' F K
  set ι := algebraMap K (K ⊗[F] E) with hι
  have hcancel : ∀ b c : K ⊗[F] E, b + b = c + c → b = c := by
    intro b c hbc
    have e1 : ι 2 * b = ι 2 * c := by rw [map_ofNat, two_mul, two_mul, hbc]
    have hu : IsUnit (ι 2) := (IsUnit.mk0 _ h2).map ι
    exact hu.mul_left_cancel e1
  set k₀ := lam a₀ with hk₀def
  have hk₀ : ι k₀ = a₀ + a₀ := by rw [hk₀def, ← hlam, hfix]
  have hk0 : k₀ ≠ 0 := by
    intro hk
    have : a₀ = 0 := hcancel _ _ (by rw [← hk₀, hk, map_zero, add_zero])
    exact ha.isUnit.ne_zero this
  obtain ⟨U, hU, hUsq⟩ := GlobalTheory.sqOpen_of_two_ne_zero K h2 {μ | μ ≠ 0} (isOpen_ne.mem_nhds one_ne_zero)
  have hc : Continuous fun b => lam b / k₀ := (IsModuleTopology.continuous_of_linearMap lam).div_const k₀
  have hmem : (fun b => lam b / k₀) ⁻¹' U ∈ 𝓝 a₀ :=
    hc.continuousAt.preimage_mem_nhds (by simpa [← hk₀def, div_self hk0] using hU)
  filter_upwards [hmem] with b hb hbfix
  obtain ⟨μ, hμ0, hμ⟩ := hUsq _ hb
  obtain ⟨s, hs, hss⟩ := ha
  refine ⟨ι μ * s, ((IsUnit.mk0 _ hμ0).map ι).mul hs, ?_⟩
  apply hcancel
  rw [map_mul, sigR_algebraMap']
  have e2 : ι (lam b) = b + b := by rw [← hlam, hbfix]
  have e3 : lam b = μ ^ 2 * k₀ := by rw [hμ]; field_simp
  rw [← e2, e3, map_mul, hk₀, ← hss, map_pow]
  ring
end GlobalTheory.PlaneNormApprox
