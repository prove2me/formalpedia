-- Prove2me | Definitions.hex_61.hex_96.Def_Tile_Witness_T18_Frontier
-- name    : Tile_Witness_T18_Frontier
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:22:21.965749+00:00
-- url     : https://prove2.me/theorems/61961dc0-95fd-4462-a07b-f6f9896b35b4
-- title:
--   Tile.Witness.T18.Frontier
-- statement:
--   Exact frontier of the Figure-4 witness.
--
--   Definition layer of module `Tile.Witness.T18.Frontier` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`: the module's definitions, structures and instances needed by the paper-1 nodes, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/Witness/T18/Frontier.lean

import Definitions.hex_16.hex_9f.Def_Tile_Witness_T18_Production
import Definitions.hex_24.hex_7b.Def_Tile_ATAM_Terminal

namespace Tile

namespace Witness

namespace T18

open ATAM

def faceStrength : GluePort Glue → ℕ
  | none => 0
  | some label => strength label

/-- Oriented strength-two predecessor edges of the literal Figure-4 tile
table.  The direction is read from the child toward its already-present
parent.  The two arm-choice sites deliberately have two possible child roles
and two possible horizontal parent roles. -/
def StrongForward (child : Role) (direction : Geometry.Direction 2)
    (parent : Role) : Prop :=
  (child = .topArm0 ∧ direction = south ∧ parent = .seed) ∨
  (child = .topArm1 ∧ direction = south ∧ parent = .topArm0) ∨
  (child = .topArmTurn ∧ direction = south ∧ parent = .topArm1) ∨
  (child = .topArmRepeat ∧ direction = west ∧ parent = .topArmTurn) ∨
  (child = .topArmRepeat ∧ direction = west ∧ parent = .topArmRepeat) ∨
  (child = .topFingerTurn ∧ direction = west ∧ parent = .topArmTurn) ∨
  (child = .topFingerTurn ∧ direction = west ∧ parent = .topArmRepeat) ∨
  (child = .topFingerMid ∧ direction = north ∧ parent = .topFingerTurn) ∨
  (child = .topFingerTip ∧ direction = north ∧ parent = .topFingerMid) ∨
  (child = .bottomArm0 ∧ direction = north ∧ parent = .seed) ∨
  (child = .bottomArm1 ∧ direction = north ∧ parent = .bottomArm0) ∨
  (child = .bottomArmTurn ∧ direction = north ∧ parent = .bottomArm1) ∨
  (child = .bottomArmRepeat ∧ direction = west ∧ parent = .bottomArmTurn) ∨
  (child = .bottomArmRepeat ∧ direction = west ∧ parent = .bottomArmRepeat) ∨
  (child = .bottomFingerTurn ∧ direction = west ∧ parent = .bottomArmTurn) ∨
  (child = .bottomFingerTurn ∧ direction = west ∧ parent = .bottomArmRepeat) ∨
  (child = .bottomFingerMid ∧ direction = south ∧ parent = .bottomFingerTurn) ∨
  (child = .bottomFingerTip ∧ direction = south ∧ parent = .bottomFingerMid) ∨
  (child = .flagpole ∧ direction = west ∧ parent = .keystone) ∨
  (child = .flag ∧ direction = west ∧ parent = .flagpole)

instance (child parent : Role) (direction : Geometry.Direction 2) :
    Decidable (StrongForward child direction parent) := by
  unfold StrongForward
  infer_instance

end T18

end Witness

end Tile


