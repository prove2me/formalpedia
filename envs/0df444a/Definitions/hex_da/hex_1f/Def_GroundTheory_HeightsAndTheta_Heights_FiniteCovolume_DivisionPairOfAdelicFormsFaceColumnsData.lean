-- Prove2me | Definitions.hex_da.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_DivisionPairOfAdelicFormsFaceColumnsData
-- name    : GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_DivisionPairOfAdelicFormsFaceColumnsData
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T11:46:51.140448+00:00
-- url     : https://prove2.me/theorems/da1f4530-e51f-5fb2-806e-8f27b399a0a4
-- title:
--   Division Pair Of Adelic Forms Face Columns Data
-- statement:
--   Definitions and structural lemmas for Division Pair Of Adelic Forms Face Columns Data, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/DivisionPairOfAdelicFormsFaceColumnsData.lean

import Mathlib
import Definitions.hex_1b.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_Statements
import Definitions.hex_ef.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_IsClosedUnitaryOfComplex
import Definitions.hex_0c.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StDualIndexFinite
import Theorems.hex_85.hex_58.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_finrank_eq
import Theorems.hex_e5.hex_19.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_trans
import Theorems.hex_3a.hex_d8.Thm_GroundTheory_Automorphic_HermitianForm_equivOfIsometry_apply
import Theorems.hex_52.hex_ac.Thm_GroundTheory_Automorphic_HermitianForm_restrict_apply
import Theorems.hex_bc.hex_05.Thm_GroundTheory_Automorphic_conj_conj
import Theorems.hex_a0.hex_42.Thm_GroundTheory_Automorphic_finiteAdeleUnitaryEquiv_apply
import Theorems.hex_27.hex_d5.Thm_GroundTheory_Automorphic_isHermitianFor_gram
import Theorems.hex_ab.hex_12.Thm_GroundTheory_Automorphic_isUnit_det_gram
import Theorems.hex_76.hex_44.Thm_GroundTheory_Automorphic_matrixCoords_zero
import Theorems.hex_78.hex_8f.Thm_GroundTheory_Automorphic_unitaryPiEquiv_apply
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.HermitianForm.equivOfIsometry_apply
attribute [local simp] GroundTheory.Automorphic.HermitianForm.restrict_apply
attribute [local simp] GroundTheory.Automorphic.conj_conj
attribute [local simp] GroundTheory.Automorphic.finiteAdeleUnitaryEquiv_apply
attribute [local simp] GroundTheory.Automorphic.matrixCoords_zero
attribute [local simp] GroundTheory.Automorphic.unitaryPiEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.FiniteCovolume.HermitianSpaceComparison
open NumberField GroundTheory.Automorphic Module Matrix MeasureTheory
open scoped ENNReal ComplexOrder Pointwise
noncomputable section
set_option linter.unusedSectionVars false
theorem unitaryGroupMatrix_eq_unitaryOf {A : Type*} [CommRing A] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (s : A →+* A) (H : Matrix ι ι A) :
    unitaryGroupMatrix s H = IndefiniteRowSideFullHecke.FiniteCovolume.unitaryOf s Hᵀ := by
  ext g
  rw [mem_unitaryGroupMatrix]
  change _ ↔ (g : Matrix ι ι A)ᵀ * Hᵀ * (g : Matrix ι ι A).map s = Hᵀ
  constructor
  · intro hg
    have := congrArg Matrix.transpose hg
    simpa [Matrix.transpose_mul, Matrix.mul_assoc] using this
  · intro hg
    have := congrArg Matrix.transpose hg
    simpa [Matrix.transpose_mul, Matrix.mul_assoc] using this
theorem mul_inv_mul_swap {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ}
    (hA : IsUnit A.det) (hB : IsUnit B.det) (h : A * B⁻¹ * A = B) : B * A⁻¹ * B = A := by
  calc B * A⁻¹ * B = (A * B⁻¹ * A) * A⁻¹ * (A * B⁻¹ * A) := by rw [h]
    _ = A * B⁻¹ * (A * A⁻¹) * (A * B⁻¹) * A := by simp only [Matrix.mul_assoc]
    _ = (A * B⁻¹ * A) * B⁻¹ * A := by
        rw [Matrix.mul_nonsing_inv _ hA, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = A := by rw [h, Matrix.mul_nonsing_inv _ hB, Matrix.one_mul]
def subgroupHomeo {G : Type*} [Group G] [TopologicalSpace G] {S T : Subgroup G} (e : S = T) :
    S ≃ₜ T :=
  Homeomorph.setCongr (congrArg SetLike.coe e)
section HidaSetting
variable {F : Type*} {E : Type} [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [IsTotallyReal F] [IsTotallyComplex E]
variable [IsCMField E]
theorem conjHom_eq_conjE : conjHom F E = IndefiniteRowSideFullHecke.FiniteCovolume.conjE E := by
  ext x
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace E))
  apply w.embedding.injective
  rw [IndefiniteRowSideFullHecke.FiniteCovolume.conjE_apply, IsCMField.complexEmbedding_complexConj]
  exact embedding_conj w.embedding x
theorem fDeg.equiv : finrank ℚ F = IndefiniteRowSideFullHecke.FiniteCovolume.fDeg E :=
  (CMExtension.equivMaximalRealSubfield F E).toRatAlgEquiv.toLinearEquiv.finrank_eq
variable {W : Type*} [AddCommGroup W] [Module E W] {N : ℕ}
def divisionPairOfAdelicFormsFaceColumnsData (h : HermitianForm F E W) (v : Basis (Fin N) E W) :
    IndefiniteRowSideFullHecke.FiniteCovolume.HermSpace E N where
  J := (gram h.toSesq v)ᵀ
  herm := by
    rw [Matrix.transpose_transpose, Matrix.transpose_map, ← conjHom_eq_conjE (F := F)]
    exact (isHermitianFor_gram h v).symm
  nondeg := by
    rw [Matrix.det_transpose]
    exact isUnit_det_gram h v
theorem matrixHermSpace_gram (h : HermitianForm F E W) (v : Basis (Fin N) E W) :
    (divisionPairOfAdelicFormsFaceColumnsData h v).J = (gram h.toSesq v)ᵀ := rfl
theorem HermSpace.h.equiv (h : HermitianForm F E W) (v : Basis (Fin N) E W) (x y : W) :
    (divisionPairOfAdelicFormsFaceColumnsData h v).h (v.equivFun x) (v.equivFun y) = h.toSesq y x := by
  rw [sesq_eq_sum h.toSesq v y x, Finset.sum_comm]
  simp only [IndefiniteRowSideFullHecke.FiniteCovolume.HermSpace.h, ReciprocityTheory.ChartRestriction.G.SA.hf, matrixHermSpace_gram,
    Matrix.transpose_apply, Basis.equivFun_apply, ← conjHom_eq_conjE (F := F)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change _ = (conjHom F E) ((v.repr y) j) * _ * _
  ring
variable (h : HermitianForm F E W) (v : Basis (Fin N) E W)
theorem unitaryGroup.equiv :
    unitaryGroupMatrix (conjHom F E) (gram h.toSesq v) =
      IndefiniteRowSideFullHecke.FiniteCovolume.unitaryGroup (divisionPairOfAdelicFormsFaceColumnsData h v) := by
  rw [unitaryGroupMatrix_eq_unitaryOf, conjHom_eq_conjE]
  rfl
def unitaryEquiv : h.unitaryGroup ≃* IndefiniteRowSideFullHecke.FiniteCovolume.unitaryGroup (divisionPairOfAdelicFormsFaceColumnsData h v) :=
  (unitaryGroupEquivMatrix h v).trans (MulEquiv.subgroupCongr (unitaryGroup.equiv h v))
theorem archUnitary.equiv : archUnitary h v = IndefiniteRowSideFullHecke.FiniteCovolume.realPoints (divisionPairOfAdelicFormsFaceColumnsData h v) := by
  unfold archUnitary IndefiniteRowSideFullHecke.FiniteCovolume.realPoints
  congr 1
  funext w
  rw [unitaryGroupMatrix_eq_unitaryOf]
  congr 1
def realEquiv : archUnitary h v ≃* IndefiniteRowSideFullHecke.FiniteCovolume.RealPts (divisionPairOfAdelicFormsFaceColumnsData h v) :=
  MulEquiv.subgroupCongr (archUnitary.equiv h v)
@[simp]
theorem coe_realEquiv (g : archUnitary h v) :
    ((realEquiv h v g : IndefiniteRowSideFullHecke.FiniteCovolume.RealPts (divisionPairOfAdelicFormsFaceColumnsData h v)) :
      InfinitePlace E → GL (Fin N) ℂ) = g :=
  MulEquiv.subgroupCongr_apply _ g
def realHomeo : archUnitary h v ≃ₜ IndefiniteRowSideFullHecke.FiniteCovolume.RealPts (divisionPairOfAdelicFormsFaceColumnsData h v) :=
  subgroupHomeo (archUnitary.equiv h v)
def realMeas : archUnitary h v ≃ᵐ IndefiniteRowSideFullHecke.FiniteCovolume.RealPts (divisionPairOfAdelicFormsFaceColumnsData h v) :=
  (realHomeo h v).toMeasurableEquiv
omit [NumberField F] [NumberField E] [IsTotallyReal F] [IsTotallyComplex E] [IsCMField E] in
theorem isUnit_det_gramAt (w : InfinitePlace E) : IsUnit (gramAt h v w).det := by
  have := (isUnit_det_gram h v).map w.embedding
  rw [RingHom.map_det] at this
  exact this
theorem placeGram_matrixHermSpace (w : InfinitePlace E) :
    IndefiniteRowSideFullHecke.FiniteCovolume.placeJ (divisionPairOfAdelicFormsFaceColumnsData h v) w = (gramAt h v w)ᵀ := by
  simp [gramAt, IndefiniteRowSideFullHecke.FiniteCovolume.placeJ, matrixHermSpace_gram, Matrix.transpose_map]
variable {h v}
def majOf (M : Majorant h v) : IndefiniteRowSideFullHecke.FiniteCovolume.Majorant (divisionPairOfAdelicFormsFaceColumnsData h v) where
  H w := (M.P w)ᵀ
  posDef w := (M.posDef w).transpose
  involution w := by
    have key := mul_inv_mul_swap ((Matrix.isUnit_iff_isUnit_det _).mp (M.posDef w).isUnit)
      (isUnit_det_gramAt h v w) (M.siegel w)
    rw [placeGram_matrixHermSpace]
    calc (gramAt h v w)ᵀ * (M.P w)ᵀ⁻¹ * (gramAt h v w)ᵀ
        = (gramAt h v w * (M.P w)⁻¹ * gramAt h v w)ᵀ := by
          simp [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, Matrix.mul_assoc]
      _ = (M.P w)ᵀ := by rw [key]
def majorantOfMatrixForm (M : IndefiniteRowSideFullHecke.FiniteCovolume.Majorant (divisionPairOfAdelicFormsFaceColumnsData h v)) : Majorant h v where
  P w := (M.H w)ᵀ
  posDef w := (M.posDef w).transpose
  siegel w := by
    have hP : IsUnit ((M.H w)ᵀ).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (M.posDef w).transpose.isUnit
    refine mul_inv_mul_swap (isUnit_det_gramAt h v w) hP ?_
    have := congrArg Matrix.transpose (M.involution w)
    rw [placeGram_matrixHermSpace] at this
    simpa [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, Matrix.mul_assoc] using this
def majEquiv : Majorant h v ≃ IndefiniteRowSideFullHecke.FiniteCovolume.Majorant (divisionPairOfAdelicFormsFaceColumnsData h v) where
  toFun := majOf
  invFun := majorantOfMatrixForm
  left_inv M := by
    cases M
    simp [majOf, majorantOfMatrixForm]
  right_inv M := by
    cases M
    simp [majOf, majorantOfMatrixForm]
variable (v) in

def latOf (L : Submodule (𝓞 E) (Fin N → E)) : AddSubgroup W :=
  L.toAddSubgroup.comap (v.equivFun : W →+ (Fin N → E))
theorem matrixHermSpace_form_eq (V : IndefiniteRowSideFullHecke.FiniteCovolume.HermSpace E N) (y x : Fin N → E) :
    V.h y x = y ⬝ᵥ (V.J *ᵥ fun j => IndefiniteRowSideFullHecke.FiniteCovolume.conjE E (x j)) := by
  simp [IndefiniteRowSideFullHecke.FiniteCovolume.HermSpace.h, ReciprocityTheory.ChartRestriction.G.SA.hf, dotProduct, mulVec,
    Finset.mul_sum, mul_assoc]
theorem matrixHermSpace_form_single (V : IndefiniteRowSideFullHecke.FiniteCovolume.HermSpace E N) (i : Fin N) (a : E)
    (x : Fin N → E) :
    V.h (Pi.single i a) x = a * (V.J *ᵥ fun j => IndefiniteRowSideFullHecke.FiniteCovolume.conjE E (x j)) i := by
  rw [matrixHermSpace_form_eq, single_dotProduct]
theorem conj_matrixHermSpace_form (V : IndefiniteRowSideFullHecke.FiniteCovolume.HermSpace E N) (x y : Fin N → E) :
    IndefiniteRowSideFullHecke.FiniteCovolume.conjE E (V.h y x) = V.h x y := by
  have hJ : ∀ i j, IndefiniteRowSideFullHecke.FiniteCovolume.conjE E (V.J i j) = V.J j i := fun i j =>
    (congrFun (congrFun V.herm i) j).symm
  simp only [IndefiniteRowSideFullHecke.FiniteCovolume.HermSpace.h, ReciprocityTheory.ChartRestriction.G.SA.hf, map_sum, map_mul, hJ,
    IndefiniteRowSideFullHecke.FiniteCovolume.conjE_apply, IsCMField.complexConj_apply_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring
theorem matrixSesq_apply (V : IndefiniteRowSideFullHecke.FiniteCovolume.HermSpace E N) (x y : Fin N → E) :
    Matrix.toLinearMapₛₗ₂' E (conjHom F E) (RingHom.id E) V.Jᵀ x y = V.h y x := by
  rw [Matrix.toLinearMapₛₗ₂'_apply]
  simp only [IndefiniteRowSideFullHecke.FiniteCovolume.HermSpace.h, ReciprocityTheory.ChartRestriction.G.SA.hf, Matrix.transpose_apply,
    smul_eq_mul, RingHom.id_apply, conjHom_eq_conjE]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring
variable (F) in

def hermitianFormOfMatrix (V : IndefiniteRowSideFullHecke.FiniteCovolume.HermSpace E N) : HermitianForm F E (Fin N → E) where
  toSesq := Matrix.toLinearMapₛₗ₂' E (conjHom F E) (RingHom.id E) V.Jᵀ
  isSymm := ⟨fun x y => by
    have key := matrixSesq_apply (F := F) V
    rw [key, key, conjHom_eq_conjE, conj_matrixHermSpace_form]⟩
  nonsingular := by
    have key := matrixSesq_apply (F := F) V
    have hJ : IsUnit V.J.det := V.nondeg
    have cc : ∀ a : E, IndefiniteRowSideFullHecke.FiniteCovolume.conjE E (IndefiniteRowSideFullHecke.FiniteCovolume.conjE E a) = a := fun a => by
      simp [IndefiniteRowSideFullHecke.FiniteCovolume.conjE_apply, IsCMField.complexConj_apply_apply]
    constructor
    · intro x x' hxx
      have hv : (V.J *ᵥ fun j => IndefiniteRowSideFullHecke.FiniteCovolume.conjE E (x j)) =
          V.J *ᵥ fun j => IndefiniteRowSideFullHecke.FiniteCovolume.conjE E (x' j) := by
        funext i
        have := LinearMap.congr_fun hxx (Pi.single i 1)
        rw [key, key, matrixHermSpace_form_single, matrixHermSpace_form_single, one_mul, one_mul] at this
        exact this
      have hc := congrArg (fun u => V.J⁻¹ *ᵥ u) hv
      simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hJ, Matrix.one_mulVec] at hc
      funext j
      rw [← cc (x j), ← cc (x' j), congrFun hc j]
    · intro f
      refine ⟨fun j => IndefiniteRowSideFullHecke.FiniteCovolume.conjE E ((V.J⁻¹ *ᵥ fun i => f (Pi.single i 1)) j), ?_⟩
      refine LinearMap.pi_ext fun i a => ?_
      rw [key, matrixHermSpace_form_single]
      rw [show (fun j => IndefiniteRowSideFullHecke.FiniteCovolume.conjE E (IndefiniteRowSideFullHecke.FiniteCovolume.conjE E
          ((V.J⁻¹ *ᵥ fun i => f (Pi.single i 1)) j))) = V.J⁻¹ *ᵥ fun i => f (Pi.single i 1) from
        funext fun j => cc _]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hJ, Matrix.one_mulVec]
      rw [show (Pi.single i a : Fin N → E) = a • Pi.single i 1 by
        ext k
        by_cases hk : k = i
        · subst hk; simp
        · simp [hk], map_smul, smul_eq_mul]
end HidaSetting
universe u w
end
end GroundTheory.Heights₂.Heights.FiniteCovolume.HermitianSpaceComparison


