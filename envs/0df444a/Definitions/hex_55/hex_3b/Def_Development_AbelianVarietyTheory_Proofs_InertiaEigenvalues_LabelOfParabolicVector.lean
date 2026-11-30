-- Prove2me | Definitions.hex_55.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LabelOfParabolicVector
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LabelOfParabolicVector
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T13:25:20.235417+00:00
-- url     : https://prove2.me/theorems/553b073d-64ff-5307-a262-047e7bf04d69
-- title:
--   Label Of Parabolic Vector
-- statement:
--   Definitions and structural lemmas for Label Of Parabolic Vector, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LabelOfParabolicVector.lean

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_8d.hex_85.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCharLab
import Definitions.hex_e5.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralIdempotentOfIrrCharacterOrthogonalCentralStatement
import Definitions.hex_b4.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteIrrCharactersAndFinsumCentralIdempotentsEqStatement
import Definitions.hex_08.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GroupAlgebraTraceIdempotentAndIrreducibleDegreeStatement
import Definitions.hex_e2.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraFrobeniusReciprocityStatement
import Definitions.hex_cc.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionActionOnFixK1
import Definitions.hex_78.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesLabelMulOfConstituentStatement
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6c.hex_a5.Thm_GlobalTheory_GLm_HcAssoc_inPar_iff
import Theorems.hex_87.hex_29.Thm_GlobalTheory_GLm_ParBasic_inPar_iff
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
attribute [local simp] Formalism.L2.Host.restr_apply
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
open GlobalTheory.GLq GlobalTheory.GLp Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
namespace GlobalTheory.GLp.ParLabel
section Abstract
variable {G : Type} [Group G] [Fintype G]
def mean (U : Subgroup G) : MonoidAlgebra ℂ G := ∑ u : U, MonoidAlgebra.single (u : G) (Fintype.card U : ℂ)⁻¹
variable {A : Type} [Group A] [Fintype A]
def push (i : A →* G) (e : MonoidAlgebra ℂ A) : MonoidAlgebra ℂ G := ∑ x, MonoidAlgebra.single (i x) (e.coeff x)
variable {B : Type} [Group B] [Fintype B]
end Abstract
section Blocks
variable {g : ℕ} [Fact g.Prime] {a b : ℕ}
def sp (M : Mt g (a + b)) : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) (ZMod g) := M.submatrix finSumFinEquiv finSumFinEquiv
theorem sp_mul (M N : Mt g (a + b)) : sp (M * N) = sp M * sp N := by
  simp [sp, Matrix.submatrix_mul_equiv]
theorem sp_one : sp (1 : Mt g (a + b)) = 1 := by simp [sp]
theorem sp_inj {M N : Mt g (a + b)} (h : sp M = sp N) : M = N := by
  ext i j
  have := congrFun (congrFun h (finSumFinEquiv.symm i)) (finSumFinEquiv.symm j)
  simpa [sp] using this
theorem tl_eq (M : Mt g (a + b)) : tl a M = (sp M).toBlocks₁₁ := by
  ext i j
  have hi := i.2
  have hj := j.2
  simp only [tl, entN, sp, Matrix.toBlocks₁₁, Matrix.of_apply, Matrix.submatrix_apply, finSumFinEquiv_apply_left]
  rw [dif_pos ⟨by omega, by omega⟩]
  rfl
theorem br_eq (M : Mt g (a + b)) : br a b M = (sp M).toBlocks₂₂ := by
  ext i j
  have hi := i.2
  have hj := j.2
  simp only [br, entN, sp, Matrix.toBlocks₂₂, Matrix.of_apply, Matrix.submatrix_apply, finSumFinEquiv_apply_right]
  rw [dif_pos ⟨by omega, by omega⟩]
  rfl
theorem inPar_iff (M : Mt g (a + b)) : InPar a M ↔ (sp M).toBlocks₂₁ = 0 := by
  constructor
  · intro h
    ext i j
    exact h _ _ (by simp) (by simp)
  · intro h i j hj hi
    have hi' := i.2
    have := congrFun (congrFun h ⟨i - a, by omega⟩) ⟨j, hj⟩
    simp only [sp, Matrix.toBlocks₂₁, Matrix.of_apply, Matrix.submatrix_apply, finSumFinEquiv_apply_left,
      finSumFinEquiv_apply_right, Matrix.zero_apply] at this
    convert this using 2 <;> ext <;> simp <;> omega
theorem sp_blk (x : Gn g a) (y : Gn g b) :
    sp (blk a b (a + b) x y : Mt g (a + b)) = Matrix.fromBlocks (x : Mt g a) 0 0 (y : Mt g b) := by
  set M : Mt g (a + b) := fun i j : Fin (a + b) =>
    if (i : ℕ) < a ∧ (j : ℕ) < a then entN (x : Mt g a) i j
    else if a ≤ (i : ℕ) ∧ a ≤ (j : ℕ) then entN (y : Mt g b) (i - a) (j - a) else 0 with hM
  have h1 : sp M = Matrix.fromBlocks (x : Mt g a) 0 0 (y : Mt g b) := by
    ext (i | i) (j | j) <;> have hi := i.2 <;> have hj := j.2 <;> change M _ _ = _ <;> simp [hM, entN, hi, hj]
  have h2 : IsUnit M := by
    rw [Matrix.isUnit_iff_isUnit_det, ← Matrix.det_submatrix_equiv_self finSumFinEquiv]
    change IsUnit (sp M).det
    rw [h1, Matrix.det_fromBlocks_zero₂₁]
    exact (Matrix.isUnits_det_units x).mul (Matrix.isUnits_det_units y)
  rw [← h1]
  change sp (toG M : Mt g (a + b)) = _
  rw [toG, dif_pos h2]
  rfl
theorem blk_mul (x x' : Gn g a) (y y' : Gn g b) :
    blk a b (a + b) (x * x') (y * y') = blk a b (a + b) x y * blk a b (a + b) x' y' := by
  apply Units.ext
  apply sp_inj
  rw [Units.val_mul, sp_mul, sp_blk, sp_blk, sp_blk]
  simp [Matrix.fromBlocks_multiply]
theorem blk_one : blk a b (a + b) (1 : Gn g a) 1 = 1 := by
  apply Units.ext
  apply sp_inj
  rw [sp_blk, Units.val_one, Units.val_one, Units.val_one, sp_one, Matrix.fromBlocks_one]
def Over (p : Gn g (a + b)) (x : Gn g a) (y : Gn g b) : Prop :=
  InPar a (p : Mt g (a + b)) ∧ tl a (p : Mt g (a + b)) = (x : Mt g a) ∧ br a b (p : Mt g (a + b)) = (y : Mt g b)
theorem over_iff (p : Gn g (a + b)) (x : Gn g a) (y : Gn g b) :
    Over p x y ↔ ∃ Z, sp (p : Mt g (a + b)) = Matrix.fromBlocks (x : Mt g a) Z 0 (y : Mt g b) := by
  rw [Over, inPar_iff, tl_eq, br_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨_, by rw [← h1, ← h2, ← h3, Matrix.fromBlocks_toBlocks]⟩
  · rintro ⟨Z, h⟩
    rw [h]
    simp
theorem Over.mul {p q : Gn g (a + b)} {x x' : Gn g a} {y y' : Gn g b} (h : Over p x y) (h' : Over q x' y') :
    Over (p * q) (x * x') (y * y') := by
  rw [over_iff] at *
  obtain ⟨Z, h⟩ := h
  obtain ⟨Z', h'⟩ := h'
  refine ⟨(x : Mt g a) * Z' + Z * (y' : Mt g b), ?_⟩
  rw [Units.val_mul, sp_mul, h, h']
  simp [Matrix.fromBlocks_multiply]
theorem over_blk (x : Gn g a) (y : Gn g b) : Over (blk a b (a + b) x y) x y := (over_iff _ _ _).2 ⟨0, sp_blk x y⟩
def rad (g a b : ℕ) [Fact g.Prime] : Subgroup (Gn g (a + b)) where
  carrier := {u | Over u (1 : Gn g a) (1 : Gn g b)}
  one_mem' := by simpa [blk_one] using over_blk (1 : Gn g a) (1 : Gn g b)
  mul_mem' := fun h h' => by simpa using Over.mul h h'
  inv_mem' := fun {u} h => by
    have hp : ∀ k : ℕ, Over (u ^ k) (1 : Gn g a) (1 : Gn g b) := by
      intro k
      induction k with
      | zero => simpa [blk_one] using over_blk (1 : Gn g a) (1 : Gn g b)
      | succ k ih => simpa [pow_succ] using Over.mul ih h
    have : u⁻¹ = u ^ (orderOf u - 1) := by
      rw [inv_eq_iff_mul_eq_one, ← pow_succ', Nat.sub_add_cancel (orderOf_pos u), pow_orderOf_eq_one]
    rw [Set.mem_setOf_eq, this]
    exact hp _
def levi (g a b : ℕ) [Fact g.Prime] : Gn g a × Gn g b →* Gn g (a + b) where
  toFun p := blk a b (a + b) p.1 p.2
  map_one' := blk_one
  map_mul' p q := blk_mul _ _ _ _
end Blocks
section Main
variable {g : ℕ} [Fact g.Prime] {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  (π : Representation ℂ (GL (Fin n) ℚ_[g]) V)
end Main
end GlobalTheory.GLp.ParLabel


