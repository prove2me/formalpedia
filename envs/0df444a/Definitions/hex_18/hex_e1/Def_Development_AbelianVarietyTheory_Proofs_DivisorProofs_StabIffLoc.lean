-- Prove2me | Definitions.hex_18.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabIffLoc
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabIffLoc
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T21:08:10.537589+00:00
-- url     : https://prove2.me/theorems/18e1b4fa-31fd-5190-9dfc-6bad746d1798
-- title:
--   Stab Iff Loc
-- statement:
--   Definitions and structural lemmas for Stab Iff Loc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabIffLoc.lean

import Mathlib
import Definitions.hex_b8.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIdemOfAlgebraMap
import Definitions.hex_08.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicUnitarySupportedAtFinitePlaceEqLocalUnitar
import Definitions.hex_bb.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalMatrixDoubleCosetOfElementaryDivisors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField GlobalTheory.PlaceComp
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.IsomTransport
section Ring
variable {A : Type} [CommRing A] {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
def conjGL (φ : Matrix m n A) (ψ : Matrix n m A) (h1 : φ * ψ = 1) (h2 : ψ * φ = 1) (g : GL n A) : GL m A where
  val := φ * g.1 * ψ
  inv := φ * (g⁻¹).1 * ψ
  val_inv := by
    rw [Matrix.mul_assoc (φ * g.1), ← Matrix.mul_assoc ψ, ← Matrix.mul_assoc ψ, h2, Matrix.one_mul,
      ← Matrix.mul_assoc, Matrix.mul_assoc φ, Units.mul_inv, Matrix.mul_one, h1]
  inv_val := by
    rw [Matrix.mul_assoc (φ * (g⁻¹).1), ← Matrix.mul_assoc ψ, ← Matrix.mul_assoc ψ, h2, Matrix.one_mul,
      ← Matrix.mul_assoc, Matrix.mul_assoc φ, Units.inv_mul, Matrix.mul_one, h1]
end Ring
end GlobalTheory.IsomTransport


