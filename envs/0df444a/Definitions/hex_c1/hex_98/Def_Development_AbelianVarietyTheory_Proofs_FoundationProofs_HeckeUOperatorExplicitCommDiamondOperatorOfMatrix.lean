-- Prove2me | Definitions.hex_c1.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeUOperatorExplicitCommDiamondOperatorOfMatrix
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeUOperatorExplicitCommDiamondOperatorOfMatrix
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T15:57:54.030339+00:00
-- url     : https://prove2.me/theorems/c19809dd-bef5-5c8d-af56-882b3507503c
-- title:
--   Hecke UOperator Explicit Comm Diamond Operator Of Matrix
-- statement:
--   Definitions and structural lemmas for Hecke UOperator Explicit Comm Diamond Operator Of Matrix, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeUOperatorExplicitCommDiamondOperatorOfMatrix.lean

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane ModularForm CongruenceSubgroup MeasureTheory
open scoped MatrixGroups ModularForm Manifold
noncomputable section
namespace GlobalTheory.Hk.UDia
def gam (a b c d : ℤ) (j j' q : ℕ) (Y : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![a*d - b*q*c - a*j*c, a*b + b*j'*c + a*Y; c*d - c^2*j - c*d*q, a*d + c*d*j' + c*Y]
end GlobalTheory.Hk.UDia


