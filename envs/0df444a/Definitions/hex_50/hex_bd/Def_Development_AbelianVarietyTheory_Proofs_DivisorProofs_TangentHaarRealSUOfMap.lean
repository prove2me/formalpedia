-- Prove2me | Definitions.hex_50.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentHaarRealSUOfMap
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentHaarRealSUOfMap
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T01:22:31.147134+00:00
-- url     : https://prove2.me/theorems/50bd9bfb-ac63-5bf3-8275-6414b4179f88
-- title:
--   Tangent Haar Real SUOf Map
-- statement:
--   Definitions and structural lemmas for Tangent Haar Real SUOf Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentHaarRealSUOfMap.lean

import Mathlib
import Definitions.hex_3a.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EmbGLMemRealSU_dd53fabb718cd1c0
import Definitions.hex_8f.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDensityOfImmersion
import Definitions.hex_29.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousMatrixEntryAbsSum
import Definitions.hex_17.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealIndependentSkewMatricesStatement
import Definitions.hex_6a.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearIndependentComplexMapStatement
import Definitions.hex_0c.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieAlgebraSpannedStatement
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_fb.hex_52.Thm_GlobalTheory_UpqExpChart_exp_twist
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
namespace GlobalTheory.SUVol.DensOne
open MeasureTheory Filter Topology Matrix Metric Set GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD
open scoped ENNReal NNReal
variable {E : Type} [Field E] {r : ℕ}
theorem hermC_eq (τ : E →+* ℂ) (G : Matrix (Fin r) (Fin r) E) (u w : Fin r → ℂ) :
    hermC τ G u w = u ⬝ᵥ (G.map τ *ᵥ star w) := by
  simp [hermC, dotProduct, mulVec, Finset.mul_sum, mul_assoc]
theorem dot_mulVec_star (A P : Matrix (Fin r) (Fin r) ℂ) (u v : Fin r → ℂ) :
    (P *ᵥ u) ⬝ᵥ (A *ᵥ star v) = u ⬝ᵥ ((Pᵀ * A) *ᵥ star v) := by
  rw [← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose]
theorem star_mulVec' (P : Matrix (Fin r) (Fin r) ℂ) (v : Fin r → ℂ) :
    star (P *ᵥ v) = P.map (starRingEnd ℂ) *ᵥ star v := by
  ext a; simp [mulVec, dotProduct]
theorem eq_of_forall_dot (B C : Matrix (Fin r) (Fin r) ℂ)
    (h : ∀ u v : Fin r → ℂ, u ⬝ᵥ (B *ᵥ star v) = u ⬝ᵥ (C *ᵥ star v)) : B = C := by
  ext a b
  have := h (Pi.single a 1) (Pi.single b 1)
  have e : star (Pi.single b (1 : ℂ) : Fin r → ℂ) = Pi.single b 1 := by
    ext c; by_cases hc : c = b <;> simp [hc]
  simpa [e] using this
theorem mem_realSU_iff (Ψ : Finset (E →+* ℂ)) (G : Matrix (Fin r) (Fin r) E) (g : Ψ → GL (Fin r) ℂ) :
    g ∈ realSU Ψ G ↔ ∀ τ : Ψ, (g τ : Matrix (Fin r) (Fin r) ℂ)ᵀ * G.map τ.1 *
      (g τ : Matrix (Fin r) (Fin r) ℂ).map (starRingEnd ℂ) = G.map τ.1 ∧
        (g τ : Matrix (Fin r) (Fin r) ℂ).det = 1 := by
  change (∀ τ : Ψ, _ ∧ _) ↔ _
  refine forall_congr' fun τ => ?_
  rw [and_comm]
  refine and_congr_left fun _ => ?_
  have key : ∀ u v : Fin r → ℂ, hermC τ.1 G ((g τ : Matrix (Fin r) (Fin r) ℂ) *ᵥ u)
      ((g τ : Matrix (Fin r) (Fin r) ℂ) *ᵥ v) = u ⬝ᵥ (((g τ : Matrix (Fin r) (Fin r) ℂ)ᵀ * G.map τ.1 *
        (g τ : Matrix (Fin r) (Fin r) ℂ).map (starRingEnd ℂ)) *ᵥ star v) := by
    intro u v
    rw [hermC_eq, star_mulVec', mulVec_mulVec, dot_mulVec_star, Matrix.mul_assoc]
  simp only [key, hermC_eq]
  constructor
  · intro h
    exact eq_of_forall_dot _ _ h
  · intro h u v
    rw [h]
theorem mem_realLie_iff (Ψ : Finset (E →+* ℂ)) (G : Matrix (Fin r) (Fin r) E)
    (X : Ψ → Fin r → Fin r → ℂ) :
    X ∈ realLie Ψ G ↔ ∀ τ : Ψ, (Matrix.of (X τ))ᵀ * G.map τ.1 + G.map τ.1 * (Matrix.of (X τ)).map (starRingEnd ℂ) = 0 ∧
        (Matrix.of (X τ)).trace = 0 := by
  change (∀ τ : Ψ, _ ∧ _) ↔ _
  refine forall_congr' fun τ => ?_
  rw [and_comm]
  refine and_congr_left fun _ => ?_
  simp only [hermC_eq, dot_mulVec_star, star_mulVec', mulVec_mulVec, ← dotProduct_add, ← add_mulVec]
  constructor
  · intro h
    exact eq_of_forall_dot _ 0 fun u v => by simpa using h u v
  · intro h u v
    rw [h]; simp
section Chart
variable (Ψ : Finset (E →+* ℂ)) (G : Matrix (Fin r) (Fin r) E)
theorem det_map_ne (hG : G.det ≠ 0) (τ : E →+* ℂ) : (G.map τ).det ≠ 0 := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact (map_ne_zero τ).2 hG
theorem exp_mem_realSU (hG : G.det ≠ 0) (X : realLie Ψ G) :
    (fun τ : Ψ => (⟨NormedSpace.exp (Matrix.of (X.1 τ)), NormedSpace.exp (-Matrix.of (X.1 τ)),
      GlobalTheory.UpqExpChart.exp_mul_exp_neg _, GlobalTheory.UpqExpChart.exp_neg_mul_exp _⟩ : GL (Fin r) ℂ)) ∈ realSU Ψ G := by
  rw [mem_realSU_iff]
  intro τ
  have hX := (mem_realLie_iff Ψ G X.1).1 X.2 τ
  refine ⟨?_, ?_⟩
  · have := exp_twist (det_map_ne G hG τ.1) (Matrix.of (X.1 τ))
    rwa [(twist_eq_iff (det_map_ne G hG τ.1) _).2 hX.1] at this
  · change (NormedSpace.exp (Matrix.of (X.1 τ))).det = 1
    rw [det_exp, hX.2, Complex.exp_zero]
def chartExp (hG : G.det ≠ 0) (X : realLie Ψ G) : realSU Ψ G := ⟨_, exp_mem_realSU Ψ G hG X⟩
def matR (g : realSU Ψ G) : Ψ → Matrix (Fin r) (Fin r) ℂ := fun τ => (g.1 τ : GL (Fin r) ℂ)
end Chart
section Density
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable (Ψ : Finset (E →+* ℂ)) (G : Matrix (Fin r) (Fin r) E)
def incl : realLie Ψ G →L[ℝ] (Ψ → Matrix (Fin r) (Fin r) ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X τ => Matrix.of (X.1 τ), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
end Density
section Corollaries
variable (Ψ : Finset (E →+* ℂ)) (G : Matrix (Fin r) (Fin r) E)
end Corollaries
section FormLie
variable (Ψ : Finset (E →+* ℂ)) (G : Matrix (Fin r) (Fin r) E)
def coordMap {n : ℕ} (e : Fin n → Matrix (Fin r) (Fin r) E) :
    (Ψ → Fin n → ℝ) →ₗ[ℝ] (Ψ → Fin r → Fin r → ℂ) where
  toFun c τ a b := ∑ i, (c τ i : ℂ) * τ.1 (e i a b)
  map_add' c d := by ext τ a b; simp [add_mul, Finset.sum_add_distrib]
  map_smul' s c := by ext τ a b; simp [Finset.mul_sum, mul_assoc]
end FormLie
end GlobalTheory.SUVol.DensOne


