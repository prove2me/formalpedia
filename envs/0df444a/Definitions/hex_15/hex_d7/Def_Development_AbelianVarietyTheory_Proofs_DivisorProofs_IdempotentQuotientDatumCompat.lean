-- Prove2me | Definitions.hex_15.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentQuotientDatumCompat
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentQuotientDatumCompat
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T10:17:52.010829+00:00
-- url     : https://prove2.me/theorems/15d74a9c-3bdd-535b-bb8e-f3d4f2f1bda4
-- title:
--   Idempotent Quotient Datum Compat
-- statement:
--   Definitions and structural lemmas for Idempotent Quotient Datum Compat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdempotentQuotientDatumCompat.lean

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_e6.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentMatrixLocalSplitStatement
import Definitions.hex_1a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumScalarActionStatement
import Definitions.hex_ea.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixSandwichTraceEqStatement
import Definitions.hex_c3.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrderStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
namespace GlobalTheory.DetInv
def cornerHom {Γ R : Type} [CommRing Γ] [CommRing R] {h n : ℕ}
    (ρ : Γ →+* Matrix (Fin h) (Fin h) R) (e : Γ) (i : Matrix (Fin h) (Fin n) R)
    (q : Matrix (Fin n) (Fin h) R) (hqi : q * i = 1) (hiq : i * q = ρ e) :
    Γ →+* Matrix (Fin n) (Fin n) R where
  toFun x := q * ρ x * i
  map_one' := by simp [hqi]
  map_mul' x y := by
    have h1 : q * ρ e = q := by rw [← hiq, ← Matrix.mul_assoc, hqi, Matrix.one_mul]
    have h2 : ρ x * ρ e = ρ e * ρ x := by rw [← map_mul, ← map_mul, mul_comm]
    calc q * ρ (x * y) * i = (q * ρ e) * (ρ x * ρ y) * i := by rw [h1, map_mul]
      _ = q * (ρ x * ρ e) * ρ y * i := by rw [h2]; simp only [Matrix.mul_assoc]
      _ = q * ρ x * i * (q * ρ y * i) := by rw [← hiq]; simp only [Matrix.mul_assoc]
  map_zero' := by simp
  map_add' x y := by simp [Matrix.mul_add, Matrix.add_mul]
end GlobalTheory.DetInv


