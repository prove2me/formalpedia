-- Prove2me | Definitions.hex_50.hex_aa.Def_MacMahon_Rotations
-- name    : MacMahon_Rotations
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T21:27:05.157011+00:00
-- url     : https://prove2.me/theorems/50aa3535-d175-5fe6-8c17-43148eabc82d
-- title:
--   Rotations
-- statement:
--   Definitions and structural lemmas for Rotations, from Jason Davies (jasondavies/macmahon-min-universal-sets; see pinned Apache-2.0 LICENSE and source headers)'s pinned The ten minimum universal sets of MacMahon cubes development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Rotations.lean

module
public import Definitions.hex_d7.hex_7c.Def_MacMahon_Definitions
set_option autoImplicit true
@[expose] public section
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace MacMahon
theorem faceOne_bound : 1 < 6 := by decide
def opposite (f : Fin 6) : Fin 6 :=
  if f.val % 2 = 0 then f + ⟨1, faceOne_bound⟩ else f - ⟨1, faceOne_bound⟩
def fromAxes (a b c : Fin 6) : Fin 6 → Fin 6 :=
  ![a, opposite a, b, opposite b, c, opposite c]
def ValidAxes (a b c : Fin 6) : Prop :=
  a.val / 2 ≠ b.val / 2 ∧ a.val / 2 ≠ c.val / 2 ∧ b.val / 2 ≠ c.val / 2 ∧
  (a.val % 2 + b.val % 2 + c.val % 2) % 2 =
    ((if a.val / 2 > b.val / 2 then 1 else 0) +
     (if a.val / 2 > c.val / 2 then 1 else 0) +
     (if b.val / 2 > c.val / 2 then 1 else 0)) % 2
instance (a b c : Fin 6) : Decidable (ValidAxes a b c) := by
  unfold ValidAxes; infer_instance
def ProperRotation (r : Fin 6 → Fin 6) : Prop :=
  ∃ a b c, ValidAxes a b c ∧ r = fromAxes a b c
end MacMahon


