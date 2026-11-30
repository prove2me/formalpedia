-- Prove2me | Definitions.hex_34.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BigMatConjTransposeMul
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BigMatConjTransposeMul
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T12:01:03.265232+00:00
-- url     : https://prove2.me/theorems/34c9b43e-b6bd-5528-8d7a-ba2dfd193e4c
-- title:
--   Big Mat Conj Transpose Mul
-- statement:
--   Definitions and structural lemmas for Big Mat Conj Transpose Mul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BigMatConjTransposeMul.lean

import Mathlib
import Definitions.hex_a7.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdMinorsMemInv
import Definitions.hex_37.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColumnInclusionRenaming
import Definitions.hex_d3.hex_1d.Def_ReciprocityTheory_DualLattices_FischerSelfNeZero
import Definitions.hex_60.hex_11.Def_ReciprocityTheory_DualLattices_ConstantCoeffRowSubst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Classical
noncomputable section
open MvPolynomial Matrix
namespace GlobalTheory.MinorFrame.FockRowSub
variable {ι : Type} [Fintype ι] {a d : ℕ}
def rowEquiv (ι : Type) [Fintype ι] (d : ℕ) : Fin d × ι ≃ Fin (Fintype.card (Fin d × ι)) :=
  Fintype.equivFin _
def varFlat (ι : Type) [Fintype ι] (d a : ℕ) : Var ι d a → Fin (Fintype.card (Fin d × ι)) × Fin a :=
  fun y => (rowEquiv ι d (y.2.1, y.1), y.2.2)
def bigMat (κ : ι → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin (Fintype.card (Fin d × ι))) (Fin (Fintype.card (Fin d × ι))) ℂ :=
  (blockDiagonal κ).submatrix (rowEquiv ι d).symm (rowEquiv ι d).symm
end GlobalTheory.MinorFrame.FockRowSub
namespace GlobalTheory.MinorFrame
open FockRowSub
end GlobalTheory.MinorFrame


