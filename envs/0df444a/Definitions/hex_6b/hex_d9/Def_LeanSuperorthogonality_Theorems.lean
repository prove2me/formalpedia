-- Prove2me | Definitions.hex_6b.hex_d9.Def_LeanSuperorthogonality_Theorems
-- name    : LeanSuperorthogonality_Theorems
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T09:06:09.284018+00:00
-- url     : https://prove2.me/theorems/6bd995c2-5eaf-5c67-b345-8a292c64d0b9
-- title:
--   Theorems
-- statement:
--   Definitions and structural lemmas for Theorems, from Joris Roos (roos-j/lean-superorthogonality; see pinned Apache-2.0 LICENSE and source headers)'s pinned Superorthogonality and sharp L^4 cone square-function estimates development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Theorems.lean

module
public import Definitions.hex_db.hex_96.Def_LeanSuperorthogonality_Defs
public import Definitions.hex_9a.hex_c0.Def_LeanSuperorthogonality_Auto_MainTheorem
public import Definitions.hex_09.hex_d8.Def_LeanSuperorthogonality_Auto_PointwiseEstimate
public import Definitions.hex_6c.hex_cc.Def_LeanSuperorthogonality_Auto_Theorems
set_option autoImplicit true
@[expose] public section
@[expose] public noncomputable section
namespace Superorthogonal
open MeasureTheory Nat Set Complex SchwartzMap Function FourierTransform
open scoped ComplexConjugate
variable {α : Type*} [MeasurableSpace α]
variable (μ : Measure α)
variable {ι : Type*}
variable {r : ℕ}
namespace CDW
end CDW
section GPRY
open GPRY
variable [Countable ι]
variable {k : ℕ}
end GPRY
end Superorthogonal
end


