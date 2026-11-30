-- Prove2me | Definitions.hex_a4.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowerTransvectionMulVecMemSpanWeightVectorsDomin
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowerTransvectionMulVecMemSpanWeightVectorsDomin
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T12:39:44.860929+00:00
-- url     : https://prove2.me/theorems/a4ea3990-7e1c-4a8d-b156-ef3f4cfb9d95
-- title:
--   Lower Transvection Mul Vec Mem Span Weight Vectors Domin
-- statement:
--   Definitions and structural lemmas for Lower Transvection Mul Vec Mem Span Weight Vectors Domin, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LowerTransvectionMulVecMemSpanWeightVectorsDomin.lean

import Mathlib
import Definitions.hex_e1.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolyRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.L2.NG ReciprocityTheory.Aut Formalism.AUTREP NumberField GlobalTheory.AlgWtHW
noncomputable section
namespace GlobalTheory.AlgWtHW.LowerTransv
open Polynomial
def tGL {n : ℕ} (i j : Fin n) (h : i ≠ j) (s : ℂ) : GL (Fin n) ℂ :=
  ⟨transvection i j s, transvection i j (-s),
    by rw [transvection_mul_transvection_same i j h, add_neg_cancel, transvection_zero],
    by rw [transvection_mul_transvection_same i j h, neg_add_cancel, transvection_zero]⟩
end GlobalTheory.AlgWtHW.LowerTransv
namespace GlobalTheory.AlgWtHW.LowerTransv
open Polynomial
end GlobalTheory.AlgWtHW.LowerTransv
namespace GlobalTheory.AlgWtHW.LowerTransv
open Polynomial
def shiftWt {n : ℕ} (ν : Fin n → ℤ) (i j : Fin n) (k : ℕ) : Fin n → ℤ :=
  fun m => ν m + (k : ℤ) * (if m = i then 1 else 0) - (k : ℤ) * (if m = j then 1 else 0)
end GlobalTheory.AlgWtHW.LowerTransv
namespace GlobalTheory.AlgWtHW
open Polynomial LowerTransv
end GlobalTheory.AlgWtHW


