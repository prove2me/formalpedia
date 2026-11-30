-- Prove2me | Definitions.hex_7d.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LineLatticeClassMeanTraceFormDualLattice
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_LineLatticeClassMeanTraceFormDualLattice
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T14:32:28.749168+00:00
-- url     : https://prove2.me/theorems/7d20c00c-af8d-4211-9414-c7da702e1b65
-- title:
--   Line Lattice Class Mean Trace Form Dual Lattice
-- statement:
--   Definitions and structural lemmas for Line Lattice Class Mean Trace Form Dual Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LineLatticeClassMeanTraceFormDualLattice.lean

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_fb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetDetNormPos
import Definitions.hex_53.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DetMatrixSandwichLinearMapStatement
import Definitions.hex_7c.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLatticeTraceDualAndTraceDualTraceDualStatement
import Definitions.hex_da.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TraceFormDualTranslatedLatticeEqInverseTransposeStatement
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_da.hex_e2.Thm_GlobalTheory_MeanDual_mem_trDual
import Theorems.hex_a6.hex_62.Thm_GlobalTheory_MeanDual_of_mul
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.MeanDual
namespace GlobalTheory.MeanDual
noncomputable def sandwich {ι : Type} {j : ℕ} (A B : ι → Matrix (Fin j) (Fin j) ℂ) :
    (ι → Fin j → Fin j → ℂ) →ₗ[ℝ] (ι → Fin j → Fin j → ℂ) where
  toFun h w a b := (A w * Matrix.of (h w) * B w) a b
  map_add' h k := by
    funext w a b
    change (A w * (Matrix.of (h w) + Matrix.of (k w)) * B w) a b = _
    rw [Matrix.mul_add, Matrix.add_mul]; rfl
  map_smul' c h := by
    funext w a b
    change (A w * (c • Matrix.of (h w)) * B w) a b = _
    rw [Matrix.mul_smul, Matrix.smul_mul]; rfl
noncomputable def transp (ι : Type) (j : ℕ) : (ι → Fin j → Fin j → ℂ) →ₗ[ℝ] (ι → Fin j → Fin j → ℂ) where
  toFun h w a b := h w b a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
variable (E : Type) [Field E] [NumberField E] (j : ℕ)
end GlobalTheory.MeanDual
namespace GlobalTheory.MeanDual
variable (E : Type) [Field E] [NumberField E] (j : ℕ)
noncomputable def embInf (γ : GL (Fin j) E) : MatInf E j :=
  fun w a b => w.embedding ((γ : Matrix (Fin j) (Fin j) E) a b)
omit [NumberField E] in
theorem of_embInf (γ : GL (Fin j) E) (w : InfinitePlace E) :
    Matrix.of (embInf E j γ w) = (γ : Matrix (Fin j) (Fin j) E).map w.embedding := rfl
omit [NumberField E] in
theorem embInf_inv_mul (γ : GL (Fin j) E) (w : InfinitePlace E) :
    Matrix.of (embInf E j γ⁻¹ w) * Matrix.of (embInf E j γ w) = 1 := by
  rw [of_embInf, of_embInf, ← Matrix.map_mul, Units.inv_mul,
    Matrix.map_one _ (map_zero _) (map_one _)]
omit [NumberField E] in
theorem inv_embInf (γ : GL (Fin j) E) (w : InfinitePlace E) :
    (Matrix.of (embInf E j γ w))⁻¹ = Matrix.of (embInf E j γ⁻¹ w) :=
  Matrix.inv_eq_left_inv (embInf_inv_mul E j γ w)
def Carries (γ : GL (Fin j) E) (Λ Λ' : Submodule (𝓞 E) (Fin j → E)) : Prop :=
  ∀ y, (γ : Matrix (Fin j) (Fin j) E) *ᵥ y ∈ Λ' ↔ y ∈ Λ
variable {E j}
theorem Carries.inv {γ : GL (Fin j) E} {Λ Λ' : Submodule (𝓞 E) (Fin j → E)} (h : Carries E j γ Λ Λ') :
    Carries E j γ⁻¹ Λ' Λ := fun y => by
  rw [← h, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
def glInvT (γ : GL (Fin j) E) : GL (Fin j) E :=
  ⟨((γ⁻¹ : GL (Fin j) E) : Matrix (Fin j) (Fin j) E)ᵀ, (γ : Matrix (Fin j) (Fin j) E)ᵀ,
    by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]⟩
theorem Carries.trDual {γ : GL (Fin j) E} {Λ Λ' : Submodule (𝓞 E) (Fin j → E)} (h : Carries E j γ Λ Λ') :
    Carries E j (glInvT γ) (trDual E j Λ) (trDual E j Λ') := fun y => by
  have key : ∀ x : Fin j → E, x ⬝ᵥ ((glInvT γ : GL (Fin j) E) : Matrix (Fin j) (Fin j) E) *ᵥ y =
      (((γ⁻¹ : GL (Fin j) E) : Matrix (Fin j) (Fin j) E) *ᵥ x) ⬝ᵥ y := fun x => by
    change x ⬝ᵥ ((γ⁻¹ : GL (Fin j) E) : Matrix (Fin j) (Fin j) E)ᵀ *ᵥ y = _
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [mem_trDual, mem_trDual]
  constructor
  · intro H x hx
    have := H _ ((h x).2 hx)
    rwa [key, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] at this
  · intro H x hx
    rw [key]
    exact H _ ((h.inv x).2 hx)
theorem Carries.latAt {γ : GL (Fin j) E} {Λ Λ' : Submodule (𝓞 E) (Fin j → E)} (h : Carries E j γ Λ Λ')
    (g : MatInf E j) : latAt E j Λ' (embInf E j γ * g) = latAt E j Λ g := by
  have key : ∀ (y : Fin j → E) (w : InfinitePlace E),
      (Matrix.of ((embInf E j γ * g) w))⁻¹ *ᵥ (fun a => w.embedding (y a)) =
      (Matrix.of (g w))⁻¹ *ᵥ fun a =>
        w.embedding ((((γ⁻¹ : GL (Fin j) E) : Matrix (Fin j) (Fin j) E) *ᵥ y) a) := fun y w => by
    rw [of_mul, Matrix.mul_inv_rev, inv_embInf, of_embInf, ← Matrix.mulVec_mulVec]
    congr 1
    funext a
    exact (RingHom.map_mulVec w.embedding _ y a).symm
  unfold FlagBase.latAt
  congr 1
  ext v
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, (h.inv y).2 hy, funext fun w => (key y w).symm⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨_, (h y).2 hy, funext fun w => ?_⟩
    simp only []
    rw [key, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
variable (E j)
noncomputable def term (F : Submodule ℤ (VecInf E j) → ENNReal) (Λ : Submodule (𝓞 E) (Fin j → E)) : ENNReal :=
  covol (autGL E j Λ) ((haarGL E j).withDensity fun g => F (latAt E j Λ g)) {g | 0 < detNorm E j g}
variable {E j}
end GlobalTheory.MeanDual


