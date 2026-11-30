-- Prove2me | Definitions.hex_10.hex_73.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_ReindexBasis
-- name    : GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_ReindexBasis
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T09:41:44.219159+00:00
-- url     : https://prove2.me/theorems/107399c3-9ae8-4d9e-b4b5-20d60877f725
-- title:
--   Reindex Basis
-- statement:
--   Definitions and structural lemmas for Reindex Basis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/ReindexBasis.lean

import Mathlib
import Definitions.hex_5a.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_Objects
import Theorems.hex_bc.hex_05.Thm_GroundTheory_Automorphic_conj_conj
import Theorems.hex_a0.hex_42.Thm_GroundTheory_Automorphic_finiteAdeleUnitaryEquiv_apply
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
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.FiniteCovolume.Reindex
open NumberField GroundTheory.Automorphic Module Matrix Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
def reGL (e : ι ≃ κ) : GL ι ℂ →* GL κ ℂ :=
  Units.map (Matrix.reindexRingEquiv ℂ e).toMonoidHom
theorem coe_reGL (e : ι ≃ κ) (g : GL ι ℂ) :
    ((reGL e g : GL κ ℂ) : Matrix κ κ ℂ) = reindex e e (g : Matrix ι ι ℂ) := rfl
theorem reGL_reGL_symm (e : ι ≃ κ) (g : GL κ ℂ) : reGL e (reGL e.symm g) = g := by
  ext i j
  simp [coe_reGL, Matrix.reindex_apply]
theorem reGL_mem_unitary (e : ι ≃ κ) (s : ℂ →+* ℂ) (H : Matrix ι ι ℂ) (g : GL ι ℂ) :
    reGL e g ∈ unitaryGroupMatrix s (reindex e e H) ↔ g ∈ unitaryGroupMatrix s H := by
  rw [mem_unitaryGroupMatrix, mem_unitaryGroupMatrix, coe_reGL]
  have : ((reindex e e (g : Matrix ι ι ℂ)).map s)ᵀ * reindex e e H * reindex e e (g : Matrix ι ι ℂ) =
      reindex e e (((g : Matrix ι ι ℂ).map s)ᵀ * H * (g : Matrix ι ι ℂ)) := by
    simp only [Matrix.reindex_apply]
    rw [← Matrix.submatrix_map, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_mul_equiv]
  rw [this, (reindex e e).injective.eq_iff]
variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
variable {W : Type*} [AddCommGroup W] [Module E W]
theorem gramAt_reindex (h : HermitianForm F E W) (v : Basis ι E W) (e : ι ≃ κ)
    (w : InfinitePlace E) : gramAt h (v.reindex e) w = reindex e e (gramAt h v w) := by
  ext i j
  simp [gramAt, Automorphic.gram_apply, Basis.reindex_apply, Matrix.reindex_apply]
variable [NumberField E]
def archReindex (h : HermitianForm F E W) (v : Basis ι E W) (e : ι ≃ κ) :
    archUnitary h v →* archUnitary h (v.reindex e) where
  toFun g := ⟨fun w => reGL e ((g : InfinitePlace E → GL ι ℂ) w), (Subgroup.mem_pi _).2 fun w _ => by
    rw [gramAt_reindex, reGL_mem_unitary]
    exact (Subgroup.mem_pi _).1 g.2 w trivial⟩
  map_one' := by
    ext w : 2
    simp
  map_mul' a b := by
    ext w : 2
    simp
def archReindexBack (h : HermitianForm F E W) (v : Basis ι E W) (e : ι ≃ κ) :
    archUnitary h (v.reindex e) →* archUnitary h v where
  toFun g := ⟨fun w => reGL e.symm ((g : InfinitePlace E → GL κ ℂ) w),
    (Subgroup.mem_pi _).2 fun w _ => by
      rw [← reGL_mem_unitary e, reGL_reGL_symm, ← gramAt_reindex]
      exact (Subgroup.mem_pi _).1 g.2 w trivial⟩
  map_one' := by
    ext w : 2
    simp
  map_mul' a b := by
    ext w : 2
    simp
def majReindex {h : HermitianForm F E W} {v : Basis ι E W} (e : ι ≃ κ) (M : Majorant h v) :
    Majorant h (v.reindex e) where
  P w := Matrix.reindex e e (M.P w)
  posDef w := by
    rw [Matrix.reindex_apply]
    exact (M.posDef w).submatrix e.symm.injective
  siegel w := by
    rw [gramAt_reindex, Matrix.inv_reindex]
    simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
    rw [M.siegel w]
variable [NumberField F] [IsTotallyReal F] [IsTotallyComplex E]
end
end GroundTheory.Heights₂.Heights.FiniteCovolume.Reindex


