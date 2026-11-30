-- Prove2me | Definitions.hex_6c.hex_cc.Def_LeanSuperorthogonality_Auto_Theorems
-- name    : LeanSuperorthogonality_Auto_Theorems
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T09:00:07.166134+00:00
-- url     : https://prove2.me/theorems/6ccce07c-b384-5c7d-8c24-f9cf1124378a
-- title:
--   Theorems
-- statement:
--   Definitions and structural lemmas for Theorems, from Joris Roos (roos-j/lean-superorthogonality; see pinned Apache-2.0 LICENSE and source headers)'s pinned Superorthogonality and sharp L^4 cone square-function estimates development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/Theorems.lean

module
public import Definitions.hex_db.hex_96.Def_LeanSuperorthogonality_Defs
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
set_option autoImplicit true
@[expose] public section
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Auto
open MeasureTheory
open scoped ContDiff
variable {α : Type*} [MeasurableSpace α]
open FourierTransform SchwartzMap LineDeriv
end Auto
end


