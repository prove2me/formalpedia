-- Prove2me | Definitions.hex_65.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchSmoothCompTransposeInv
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchSmoothCompTransposeInv
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T14:50:25.039018+00:00
-- url     : https://prove2.me/theorems/65dd4910-0c0a-57dc-b2e0-199241ba4312
-- title:
--   Arch Smooth Comp Transpose Inv
-- statement:
--   Definitions and structural lemmas for Arch Smooth Comp Transpose Inv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchSmoothCompTransposeInv.lean

import Mathlib
import Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md Dt KA Set0 Coord LInv pt dia2 pri)
open GlobalTheory.CompanionTheory.UnfoldingAlt
open scoped NumberField.AdeleRing ENNReal
namespace GlobalTheory.CompanionTheory.TiArch
open scoped ContDiff
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
def tr (A : ArchMatrix K n) : ArchMatrix K n :=
  Matrix.transpose (show Matrix (Fin n) (Fin n) (mixedEmbedding.mixedSpace K) from A)
theorem tr_mul (A B : ArchMatrix K n) : tr (A * B) = tr B * tr A :=
  Matrix.transpose_mul (show Matrix (Fin n) (Fin n) (mixedEmbedding.mixedSpace K) from A)
    (show Matrix (Fin n) (Fin n) (mixedEmbedding.mixedSpace K) from B)
theorem tr_one : tr (1 : ArchMatrix K n) = 1 :=
  Matrix.transpose_one
theorem tr_add (A B : ArchMatrix K n) : tr (A + B) = tr A + tr B :=
  Matrix.transpose_add _ _
theorem tr_smul (r : ℝ) (A : ArchMatrix K n) : tr (r • A) = r • tr A :=
  Matrix.transpose_smul _ _
def tiA (x : archGroup K n) : archGroup K n :=
  ⟨⟨tr (((x : (ArchMatrix K n)ˣ)⁻¹ : (ArchMatrix K n)ˣ) : ArchMatrix K n),
    tr ((x : (ArchMatrix K n)ˣ) : ArchMatrix K n),
    by rw [← tr_mul, Units.mul_inv, tr_one],
    by rw [← tr_mul, Units.inv_mul, tr_one]⟩, trivial⟩
def dtiA : archLie K n →ₗ[ℝ] archLie K n where
  toFun Y := ⟨-tr (Y : ArchMatrix K n), trivial⟩
  map_add' X Y := by
    apply Subtype.ext
    show -tr ((X : ArchMatrix K n) + (Y : ArchMatrix K n)) = -tr (X : ArchMatrix K n) + -tr (Y : ArchMatrix K n)
    rw [tr_add, neg_add]
  map_smul' r Y := by
    apply Subtype.ext
    show -tr (r • (Y : ArchMatrix K n)) = r • -tr (Y : ArchMatrix K n)
    rw [tr_smul, smul_neg]
end GlobalTheory.CompanionTheory.TiArch


