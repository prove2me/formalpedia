-- Prove2me | solution 1 for GlobalTheory.IsoTorus.exists_iwasawa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:14:04.457147+00:00
-- url     : https://prove2.me/submissions/548186e6-4248-4271-a562-881eb231771f

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_f2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormPosOfIsUnit
import Definitions.hex_52.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicSplitTorusIwasawaUnitaryGroup
import Theorems.hex_7a.hex_63.Thm_GlobalTheory_IsoTorus_ext_mulVec
import Theorems.hex_05.hex_1a.Thm_GlobalTheory_IsoTorus_exists_proj
import Theorems.hex_84.hex_17.Thm_GlobalTheory_IsoTorus_exists_K
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6b.hex_8c.Thm_Formalism_REAL_Jm_conjTranspose
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self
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


section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace ComplexOrder ContDiff
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace GlobalTheory.IsoTorus
variable {n : ℕ}
section Tor
variable {P Q : Matrix (Fin n) (Fin n) ℂ}
end Tor
private lemma mul_inv_mul_proj_of_ker_iff {n : ℕ} {P G Gi P' : Matrix (Fin n) (Fin n) ℂ} (hP : P * P = P) (hG : G * Gi = 1)
    (hW : ∀ x, x ∈ LinearMap.ker (Matrix.toLin' (P * G - G)) ↔ P' *ᵥ x = x) :
    P' * Gi * P = Gi * P := by
  apply ext_mulVec
  intro v
  have hx : (Gi * P) *ᵥ v ∈ LinearMap.ker (Matrix.toLin' (P * G - G)) := by
    have e : G * (Gi * P) = P := by rw [← Matrix.mul_assoc, hG, Matrix.one_mul]
    have h0 : (P * G - G) * (Gi * P) = 0 := by
      rw [sub_mul, Matrix.mul_assoc, e, hP, sub_self]
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.mulVec_mulVec, h0, Matrix.zero_mulVec]
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  exact (hW _).1 hx
private lemma proj_mul_mul_proj_of_ker_iff {n : ℕ} {P G P' : Matrix (Fin n) (Fin n) ℂ} (hP' : P' * P' = P')
    (hW : ∀ x, x ∈ LinearMap.ker (Matrix.toLin' (P * G - G)) ↔ P' *ᵥ x = x) :
    P * G * P' = G * P' := by
  apply ext_mulVec
  intro v
  have hx : P' *ᵥ v ∈ LinearMap.ker (Matrix.toLin' (P * G - G)) :=
    (hW _).2 (by rw [Matrix.mulVec_mulVec, hP'])
  rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.mulVec_mulVec, sub_mul, Matrix.sub_mulVec,
    sub_eq_zero] at hx
  exact hx
end GlobalTheory.IsoTorus
end
end

set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace ComplexOrder ContDiff
open scoped Matrix.Norms.L2Operator
noncomputable section
open GlobalTheory GlobalTheory.IsoTorus
variable {n : ℕ}
namespace GlobalTheory.IsoTorus
theorem _root_.solution {ε : Fin n → Bool} {P : Matrix (Fin n) (Fin n) ℂ}
    (h : Pᴴ = P) (h' : P * P = P) (hi : P * Jm ε * P = 0) (g : UJ ε) :
    ∃ k : UJ ε, umat k ∈ Kset ε ∧ P * (umat (g * k⁻¹) * P) = umat (g * k⁻¹) * P ∧
      P * (umat (g * k⁻¹)⁻¹ * P) = umat (g * k⁻¹)⁻¹ * P := by
  have hG : umat g * umat g⁻¹ = 1 := by simp only [umat, Subgroup.coe_inv, Units.mul_inv]
  have hGi : umat g⁻¹ * umat g = 1 := by simp only [umat, Subgroup.coe_inv, Units.inv_mul]
  obtain ⟨P', hP'h, hP'i, hW⟩ := exists_proj (LinearMap.ker (Matrix.toLin' (P * umat g - umat g)))
  have ha : P' * umat g⁻¹ * P = umat g⁻¹ * P := mul_inv_mul_proj_of_ker_iff h' hG hW
  have hb : P * umat g * P' = umat g * P' := proj_mul_mul_proj_of_ker_iff hP'i hW

  have htr : P.trace = P'.trace := by
    have hAP : umat g * (P' * umat g⁻¹ * P) = P := by rw [ha, ← Matrix.mul_assoc, hG, Matrix.one_mul]
    calc P.trace = (umat g * (P' * umat g⁻¹ * P)).trace := by rw [hAP]
      _ = ((umat g * P' * umat g⁻¹) * P).trace := by simp only [Matrix.mul_assoc]
      _ = (P * (umat g * P' * umat g⁻¹)).trace := Matrix.trace_mul_comm _ _
      _ = (umat g * P' * umat g⁻¹).trace := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hb]
      _ = (umat g⁻¹ * (umat g * P')).trace := Matrix.trace_mul_comm _ _
      _ = P'.trace := by rw [← Matrix.mul_assoc, hGi, Matrix.one_mul]

  have hg : (umat g)ᴴ * Jm ε * umat g = Jm ε := g.2
  have hiso : P' * Jm ε * P' = 0 := by
    calc P' * Jm ε * P' = P'ᴴ * ((umat g)ᴴ * Jm ε * umat g) * P' := by rw [hg, hP'h]
      _ = (P * umat g * P')ᴴ * Jm ε * (P * umat g * P') := by
          rw [hb]; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = P'ᴴ * (umat g)ᴴ * (Pᴴ * Jm ε * P) * (umat g * P') := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 0 := by rw [h, hi]; simp
  obtain ⟨k0, hk0u, hk0J, hk0P⟩ :=
    exists_K (Formalism.REAL.Jm_mul_self ε) (Formalism.REAL.Jm_conjTranspose ε) h h' hi hP'h hP'i hiso htr
  have hk0u' : k0 * k0ᴴ = 1 := mul_eq_one_comm.mp hk0u
  let u : (Matrix (Fin n) (Fin n) ℂ)ˣ := ⟨k0, k0ᴴ, hk0u', hk0u⟩
  have hu : u ∈ UJ ε := by
    show k0ᴴ * Jm ε * k0 = Jm ε
    rw [Matrix.mul_assoc, ← hk0J, ← Matrix.mul_assoc, hk0u, Matrix.one_mul]
  have hk0P' : P' * k0ᴴ = k0ᴴ * P := by
    have := congrArg Matrix.conjTranspose hk0P
    simpa [Matrix.conjTranspose_mul, h, hP'h] using this
  refine ⟨⟨u, hu⟩, ?_, ?_, ?_⟩
  · show k0 ∈ Matrix.unitaryGroup (Fin n) ℂ ∧ k0 * Jm ε = Jm ε * k0
    exact ⟨Matrix.mem_unitaryGroup_iff.mpr (by rw [Matrix.star_eq_conjTranspose]; exact hk0u'), hk0J⟩
  · show P * (umat g * k0ᴴ * P) = umat g * k0ᴴ * P
    calc P * (umat g * k0ᴴ * P) = P * umat g * P' * k0ᴴ := by
          rw [Matrix.mul_assoc (umat g), ← hk0P']; simp only [Matrix.mul_assoc]
      _ = umat g * P' * k0ᴴ := by rw [hb]
      _ = umat g * k0ᴴ * P := by rw [Matrix.mul_assoc (umat g), hk0P', ← Matrix.mul_assoc]
  · show P * (k0 * umat g⁻¹ * P) = k0 * umat g⁻¹ * P
    have e : k0 * umat g⁻¹ * P = P * (k0 * umat g⁻¹ * P) := by
      calc k0 * umat g⁻¹ * P = k0 * (P' * umat g⁻¹ * P) := by rw [ha, Matrix.mul_assoc]
        _ = P * k0 * umat g⁻¹ * P := by rw [← hk0P]; simp only [Matrix.mul_assoc]
        _ = P * (k0 * umat g⁻¹ * P) := by simp only [Matrix.mul_assoc]
    rw [e, ← Matrix.mul_assoc P P, h']
end GlobalTheory.IsoTorus
