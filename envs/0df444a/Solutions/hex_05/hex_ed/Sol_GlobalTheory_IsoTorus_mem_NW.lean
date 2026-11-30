-- Prove2me | solution 1 for GlobalTheory.IsoTorus.mem_NW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:51:00.141139+00:00
-- url     : https://prove2.me/submissions/33503082-0f7a-4665-899b-9872b2e7152e

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_f2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormPosOfIsUnit
import Definitions.hex_52.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicSplitTorusIwasawaUnitaryGroup
import Theorems.hex_7a.hex_63.Thm_GlobalTheory_IsoTorus_ext_mulVec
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



set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace ComplexOrder ContDiff
open scoped Matrix.Norms.L2Operator
noncomputable section
open GlobalTheory GlobalTheory.IsoTorus
variable {n : ℕ}
namespace GlobalTheory.IsoTorus
theorem _root_.solution {ε : Fin n → Bool} {W : Submodule ℂ (Fin n → ℂ)} {P : Matrix (Fin n) (Fin n) ℂ}
    (h : Pᴴ = P) (h' : P * P = P) (hW : ∀ x, x ∈ W ↔ P *ᵥ x = x) (m : UJ ε) :
    m ∈ NW ε W ↔ (umat m - 1) * P = 0 ∧ (Jm ε * P * Jm ε) * (umat m - 1) = 0 ∧
      (1 - P) * (umat m - 1) * (1 - Jm ε * P * Jm ε) = 0 := by
  have memnw1 : ∀ (M : Matrix (Fin n) (Fin n) ℂ) (y : Fin n → ℂ),
      (∀ v, star y ⬝ᵥ (M *ᵥ v) = 0) ↔ Mᴴ *ᵥ y = 0 := by
    intro M y
    have e : ∀ v, star y ⬝ᵥ (M *ᵥ v) = star (Mᴴ *ᵥ y) ⬝ᵥ v := by
      intro v
      rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    constructor
    · intro hv
      have hself := hv (Mᴴ *ᵥ y)
      rw [e] at hself
      exact dotProduct_star_self_eq_zero.1 hself
    · intro hz v
      simp [e, hz]
  have memnw2 : ∀ (M : Matrix (Fin n) (Fin n) ℂ), M = 0 ↔ ∀ v, M *ᵥ v = 0 := fun M =>
    ⟨fun hM v => by rw [hM, Matrix.zero_mulVec], fun hv => ext_mulVec fun v => by rw [hv, Matrix.zero_mulVec]⟩
  have hJJ : Jm ε * Jm ε = 1 := Jm_mul_self ε
  have hJh : (Jm ε)ᴴ = Jm ε := Jm_conjTranspose ε
  have hQ : (Jm ε * P * Jm ε) * (Jm ε * P * Jm ε) = Jm ε * P * Jm ε := by
    calc (Jm ε * P * Jm ε) * (Jm ε * P * Jm ε) = Jm ε * P * (Jm ε * Jm ε) * P * Jm ε := by
          simp only [Matrix.mul_assoc]
      _ = Jm ε * P * Jm ε := by rw [hJJ, Matrix.mul_one, Matrix.mul_assoc (Jm ε) P P, h']
  have hQQ0 : (Jm ε * P * Jm ε) * (1 - Jm ε * P * Jm ε) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, hQ, sub_self]

  have ko : ∀ y, (∀ x ∈ W, star y ⬝ᵥ (Jm ε *ᵥ x) = 0) ↔ (Jm ε * P * Jm ε) *ᵥ y = 0 := by
    intro y
    have hr : (∀ x ∈ W, star y ⬝ᵥ (Jm ε *ᵥ x) = 0) ↔ ∀ v, star y ⬝ᵥ ((Jm ε * P) *ᵥ v) = 0 := by
      constructor
      · intro hy v
        rw [← Matrix.mulVec_mulVec]
        exact hy _ ((hW _).2 (by rw [Matrix.mulVec_mulVec, h']))
      · intro hv x hx
        have hx' := hv x
        rwa [← Matrix.mulVec_mulVec, (hW x).1 hx] at hx'
    have e2 : P * Jm ε = Jm ε * (Jm ε * P * Jm ε) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hJJ, Matrix.one_mul]
    rw [hr, memnw1, Matrix.conjTranspose_mul, h, hJh]
    constructor
    · intro hz
      rw [Matrix.mul_assoc (Jm ε) P (Jm ε), ← Matrix.mulVec_mulVec, hz, Matrix.mulVec_zero]
    · intro hz
      rw [e2, ← Matrix.mulVec_mulVec, hz, Matrix.mulVec_zero]
  simp only [NW, Set.mem_setOf_eq]
  unfold herm
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · refine (memnw2 _).2 fun v => ?_
      rw [← Matrix.mulVec_mulVec]
      exact h1 _ ((hW _).2 (by rw [Matrix.mulVec_mulVec, h']))
    · refine (memnw2 _).2 fun v => ?_
      rw [← Matrix.mulVec_mulVec]
      exact (ko _).1 (fun x hx => h3 v x hx)
    · refine (memnw2 _).2 fun v => ?_
      have hy : (Jm ε * P * Jm ε) *ᵥ ((1 - Jm ε * P * Jm ε) *ᵥ v) = 0 := by
        rw [Matrix.mulVec_mulVec, hQQ0, Matrix.zero_mulVec]
      have hin := h2 _ ((ko _).2 hy)
      rw [hW] at hin
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hin, sub_self]
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rw [← (hW x).1 hx, Matrix.mulVec_mulVec, h1, Matrix.zero_mulVec]
    · intro y hy
      have hQy : (Jm ε * P * Jm ε) *ᵥ y = 0 := (ko y).1 hy
      have e3 := congrArg (fun M => M *ᵥ y) h3
      simp only [Matrix.zero_mulVec] at e3
      rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hQy, sub_zero, ← Matrix.mulVec_mulVec,
        Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at e3
      rw [hW]
      exact e3.symm
    · intro y x hx
      have hz : (Jm ε * P * Jm ε) *ᵥ ((umat m - 1) *ᵥ y) = 0 := by
        rw [Matrix.mulVec_mulVec, h2, Matrix.zero_mulVec]
      exact (ko _).2 hz x hx
end GlobalTheory.IsoTorus
