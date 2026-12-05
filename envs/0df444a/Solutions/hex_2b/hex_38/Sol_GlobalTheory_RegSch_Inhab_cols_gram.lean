-- Prove2me | solution 1 for GlobalTheory.RegSch.Inhab.cols_gram
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:10:28.749141+00:00
-- url     : https://prove2.me/submissions/3c84b3dd-2ec1-4a0f-9fd8-24b0fdee5e1d

import Mathlib
import Definitions.hex_be.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SphericalEisensteinSeriesOnGroup
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ContinuesConst
import Definitions.hex_8f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSelfDualAtSumLattice
import Theorems.hex_d0.hex_58.Thm_GlobalTheory_RegSch_Inhab_cT_fromCols
import Theorems.hex_cd.hex_93.Thm_GlobalTheory_RegSch_Inhab_cT_smul_add
import Theorems.hex_d6.hex_1b.Thm_GlobalTheory_RegSch_Inhab_cT_smul_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix Classical TensorProduct
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.RegSW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RegSch GlobalTheory.RegSch.Inhab
variable {D : D7}
open Matrix Formalism.UG
variable {A B : Type} [CommRing A] [CommRing B] (σ : A →+* A) {n m k : Type}
variable [Fintype n] [Fintype m] [Fintype k] [DecidableEq n] [DecidableEq m] [DecidableEq k]
theorem solution (φ : A →+* B) {s : A} (h : σ s = s) (hs : φ (2 * (s * s)) = 1) {x y : Matrix n k A} {z : Matrix n m A}
    {G : Matrix n n A} (xx : cT σ x ⬝ (G ⬝ x) = 0) (xy : cT σ x ⬝ (G ⬝ y) = 1) (yx : cT σ y ⬝ (G ⬝ x) = 1)
    (yy : cT σ y ⬝ (G ⬝ y) = 0) (xz : cT σ x ⬝ (G ⬝ z) = 0) (yz : cT σ y ⬝ (G ⬝ z) = 0) (zx : cT σ z ⬝ (G ⬝ x) = 0)
    (zy : cT σ z ⬝ (G ⬝ y) = 0) {ε : m → Bool} (zz : (cT σ z ⬝ (G ⬝ z)).map φ = diagonal fun i => if ε i = true then 1 else -1)
    (e : n ≃ (k ⊕ m) ⊕ k) : ∃ ε' : n → Bool,
    (cT σ ((frameCols s x y z).submatrix id e) ⬝ G ⬝ (frameCols s x y z).submatrix id e).map φ =
      diagonal fun i => if ε' i = true then 1 else -1 := by
  have h1 : cT σ (frameCols s x y z) ⬝ G ⬝ frameCols s x y z =
      fromBlocks (fromBlocks ((2 * (s * s)) • 1) 0 0 (cT σ z ⬝ (G ⬝ z))) 0 0 (-(2 * (s * s)) • 1) := by
    rw [frameCols, cT_fromCols, cT_fromCols, Matrix.mul_assoc, mul_fromCols G, mul_fromCols G, fromRows_mul_fromCols,
      fromRows_mul_fromCols, fromRows_mul, mul_fromCols, cT_smul_add σ h, cT_smul_sub σ h]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
      xx, xy, yx, yy, xz, yz, zx, zy, add_zero, zero_add, sub_zero, zero_sub, smul_zero, sub_self,
      add_neg_cancel, neg_add_cancel, fromRows_zero, fromCols_zero, smul_neg, sub_neg_eq_add]
    congr 1
    · congr 1
      module
    · module
  have h2 : cT σ ((frameCols s x y z).submatrix id e) ⬝ G ⬝ (frameCols s x y z).submatrix id e =
      (cT σ (frameCols s x y z) ⬝ G ⬝ frameCols s x y z).submatrix e e := rfl
  have h4 : ∀ a : A, (a • (1 : Matrix k k A)).map φ = diagonal fun _ => φ a := fun a => by
    rw [smul_one_eq_diagonal, diagonal_map (map_zero _)]
  refine ⟨Sum.elim (Sum.elim (fun _ => true) ε) (fun _ => false) ∘ e, ?_⟩
  rw [h2, ← submatrix_map, h1, fromBlocks_map, fromBlocks_map, zz, h4, h4, map_neg, hs]
  simp only [Matrix.map_zero _ (map_zero φ), fromBlocks_diagonal, submatrix_diagonal_equiv]
  congr 1
  ext i
  have h5 : ∀ j : (k ⊕ m) ⊕ k, Sum.elim (Sum.elim (fun _ => (1 : B)) fun i => if ε i = true then 1 else -1) (fun _ => -1) j =
      if Sum.elim (Sum.elim (fun _ => true) ε) (fun _ => false) j = true then 1 else -1 := by
    rintro ((j | j) | j) <;> rfl
  exact h5 (e i)
