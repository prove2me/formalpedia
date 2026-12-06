-- Prove2me | Definitions.hex_b6.hex_77.Def_Tile_Construction_Intake_OwnIntakeCd
-- name    : Tile_Construction_Intake_OwnIntakeCd
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T04:45:01.247159+00:00
-- url     : https://prove2.me/theorems/b677be37-5462-4b84-949d-2a4e98051075
-- title:
--   Tile.Construction.Intake.OwnIntakeCd
-- statement:
--   M4 §2.3: own intake versus CD and the SELECT entry LU; `OwnIntakeClear`.
--
--   Definition layer of module `Tile.Construction.Intake.OwnIntakeCd` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Intake/OwnIntakeCd.lean

import Definitions.hex_0c.hex_3b.Def_Tile_Construction_Probe_ScheduleIdx
import Definitions.hex_19.hex_7c.Def_Tile_Construction_Model_PayloadScale_grp

set_option autoImplicit false

namespace Tile.Construction.Intake.OwnIntakeCd

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

noncomputable section

section CD

/-- The lane shape of a C′/D′ cell of station `K`. -/
def CdLane (K : ℕ) (X Y Z : ℤ) : Prop :=
  13 ≤ Y ∧ Y ≤ 21 ∧ -2 ≤ Z ∧ Z ≤ 0 ∧ X ≤ 32 * (K : ℤ) - 1 ∧
  ((X = 32 * (K : ℤ) - 3 ∧ (Z = -2 → Y ≤ 17)) ∨
    (Z = 0 ∧ 20 ≤ Y ∧ (X = 32 * (K : ℤ) - 2 ∨ X = 32 * (K : ℤ) - 1)) ∨
    (20 ≤ Y ∧ ∃ j : ℤ, 1 ≤ j ∧
      ((Z = -1 ∧ 32 * j - 32 ≤ X) ∨ (Z = 0 ∧ 32 * j - 33 ≤ X))) ∨
    (X = -1 ∧ Z = 0 ∧ (Y = 18 ∨ Y = 19)))

end CD

section Chain

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.ScheduleIdx

/-- The turning points of the chain templates by kind number (`P, F, M, HE, Q, TC, W, HS, X` are
`0 … 8`): the corners of `Tile.Construction.Chain.Chain.chainTurns`. -/
def chainCorners : ℕ → List Tile.Construction.Chain.Chain.Cell
  | 0 => [(-1, 2, 0), (-1, 2, 5), (0, 2, 5), (0, 8, 5), (-1, 8, 5)]
  | 1 => [(31, 8, 4), (31, 9, 4), (30, 9, 4), (30, 9, 9), (30, 18, 9), (30, 18, 1), (32, 18, 1),
      (32, 18, -1), (30, 18, -1), (30, 8, -1), (30, 8, 5), (-1, 8, 5)]
  | 2 => [(31, 8, 4), (31, 9, 4), (30, 9, 4), (30, 9, 9), (30, 19, 9), (30, 19, 0), (31, 19, 0),
      (31, 19, -1), (30, 19, -1), (30, 8, -1), (30, 8, 5), (-1, 8, 5)]
  | 3 => [(-33, 8, 6), (-35, 8, 6), (-35, 8, 11), (-35, 24, 11), (-35, 24, 4), (-35, 25, 4),
      (-31, 25, 4), (-31, 25, -1), (-33, 25, -1), (-33, 18, -1), (-33, 18, -2), (-1, 18, -2),
      (-1, 19, -2), (0, 19, -2), (0, 19, -1)]
  | 4 => [(-32, 18, -1), (-32, 18, -2), (-1, 18, -2), (-1, 19, -2), (0, 19, -2), (0, 19, -1)]
  | 5 => [(31, 19, -1), (31, 20, -1), (31, 20, -2), (33, 20, -2), (33, 2, -2), (33, 2, -14),
      (31, 2, -14), (31, 2, -17), (32, 2, -17), (32, 17, -17), (32, 17, -13), (32, 18, -13),
      (31, 18, -13), (31, 16, -13), (31, 16, -17), (-2, 16, -17), (-2, 18, -17), (-2, 18, -16)]
  | 6 => [(30, 18, -15), (30, 19, -15), (30, 19, -14), (31, 19, -14), (31, 19, -16), (29, 19, -16),
      (29, 19, -17), (-2, 19, -17), (-2, 18, -17), (-2, 18, -16)]
  | 7 => [(-3, 18, -16), (-3, 17, -16), (-1, 17, -16), (-1, 17, -14), (-1, 18, -14)]
  | _ => [(-1, 18, -13)]

/-- The number of a chain piece kind. -/
def kindIdx : CKind → ℕ
  | .P => 0
  | .F => 1
  | .M => 2
  | .HE => 3
  | .Q => 4
  | .TC => 5
  | .W => 6
  | .HS => 7
  | .X => 8

end Chain

section Sched

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Reset

open Tile.Construction.Probe.ScheduleIdx

open Tile.Construction.Probe.Word (val rowWord probeWord)

open Tile.Construction.Probe.RowFrame (rowParity probeTail)

end Sched

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The lane shape of an own Q6/CHAIN/PROBE/reset site. -/
def IntakeLane (n : ℕ) (q : Position 3) : Prop :=
  (∃ e ∈ Tile.Construction.Probe.ScheduleIdx.chainIdx (Tile.Construction.Model.PayloadScale.r5C n)
      (Tile.Construction.Model.PayloadScale.r5M n),
      e.1 = (q 0, q 1, q 2)) ∨ q 2 ≤ -3 ∨
    ∃ g < 7, ∃ u ∈ Tile.Construction.Prefix.Q6serGen.qgeom g, ∃ j : ℕ, q 0 = u 0 + 32 * (j : ℤ) ∧
        q 1 = u 1 ∧ q 2 = u 2

section Roles

open Tile.Construction.Prefix.Q6serGen (QState qdelta qInitial qgeom qgeoOf sourceState)

end Roles

end

end Tile.Construction.Intake.OwnIntakeCd


