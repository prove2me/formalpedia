-- Prove2me | Definitions.hex_c9.hex_25.Def_TunnellMap_Examples41CanonicalRerun
-- name    : TunnellMap_Examples41CanonicalRerun
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T06:56:52.496614+00:00
-- url     : https://prove2.me/theorems/c925d8cd-5381-560e-ba71-c070039ffd6d
-- title:
--   Examples41 Canonical Rerun
-- statement:
--   Definitions and structural lemmas for Examples41 Canonical Rerun, from Aakash Gurung (GrgAakash/tunnell-two-to-one-map; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Two-to-one executable map between Tunnell representation sets development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/Examples41CanonicalRerun.lean

import Definitions.hex_d8.hex_f6.Def_TunnellMap_Examples41GeneratorRun
import Definitions.hex_ab.hex_42.Def_TunnellMap_InverseByRerun
set_option autoImplicit true
namespace TunnellMap
namespace Examples41
open OrderedGenerator BlockGen RecordDA
set_option maxRecDepth 100000
def tripleEqExec (u w : Triple) : Bool :=
  decide (u.x = w.x) && decide (u.y = w.y) && decide (u.z = w.z)
def bResidualEqExec (u w : BResidual 41) : Bool :=
  tripleEqExec (residualSourceLift u) (residualSourceLift w)
def optionBResidualEqExec : Option (BResidual 41) → BResidual 41 → Bool
  | none, _ => false
  | some u, w => bResidualEqExec u w
def reconstructFromHeld (held : Triple → Option (BResidual 41 × IncidentRecord))
    (y : AResidual 41) : Option (BResidual 41) :=
  (held (canonicalTargetLift (residualTargetLift y))).map fun p =>
    signActB (targetLiftSign (residualTargetLift y) * p.2.sign) p.1
def heldAfterFirstProposal : Triple → Option (BResidual 41 × IncidentRecord) :=
  match advance s2 frame41 GenState.initial with
  | none => (DARun.initial [s2]).held
  | some (r, _) => Function.update (DARun.initial [s2]).held r.target (some (s2, r))
def runCanonicalTests : IO Unit := do
  -- *Canonicalization.*  The canonical representative of an antipodal pair of
  -- target lifts is its lexicographically smaller point, and the sign recovers
  -- the given point from it.
  runCheck "canonical lift of t1"
    (tripleEqExec (canonicalTargetLift (residualTargetLift t1)) ⟨-4, -3, 0⟩)
  runCheck "canonical sign of t1"
    (decide (targetLiftSign (residualTargetLift t1) = 1))
  runCheck "canonical lift of -t1"
    (tripleEqExec (canonicalTargetLift (residualTargetLift (negAResidual t1)))
      ⟨-4, -3, 0⟩)
  runCheck "canonical sign of -t1"
    (decide (targetLiftSign (residualTargetLift (negAResidual t1)) = -1))
  -- The canonical representative is constant on each orbit, the signs of the
  -- two points of an orbit are opposite, and the decomposition
  -- `y = σ · canonical(orbit y)` holds at lift level.
  runCheck "canonicalization is orbit invariant"
    ([t1, t2, t3, t4].all fun t =>
      tripleEqExec (canonicalTargetLift (residualTargetLift t))
        (canonicalTargetLift (residualTargetLift (negAResidual t))))
  runCheck "opposite points have opposite signs"
    ([t1, t2, t3, t4].all fun t =>
      decide (targetLiftSign (residualTargetLift t) +
        targetLiftSign (residualTargetLift (negAResidual t)) = 0))
  runCheck "signed decomposition of target lifts"
    ([t1, t2, t3, t4].all fun t =>
      tripleEqExec
        (vsmul (targetLiftSign (residualTargetLift t))
          (canonicalTargetLift (residualTargetLift t)))
        (residualTargetLift t))
  -- *Sign reconstruction.*  The executable edge sign of a signed pair, and its
  -- behaviour under changing the sign of either point.
  runCheck "eta of (s2, t1)" (decide (etaPointExec s2 t1 = -1))
  runCheck "eta of (s2, -t1)" (decide (etaPointExec s2 (negAResidual t1) = 1))
  runCheck "eta of (-s2, t1)" (decide (etaPointExec (negBResidual s2) t1 = 1))
  runCheck "eta of (-s2, -t1)"
    (decide (etaPointExec (negBResidual s2) (negAResidual t1) = -1))
  -- The sign stored in each record generated for `s2` is the edge sign of the
  -- pair of signed points it connects.
  runCheck "record signs are edge signs"
    (decide (etaPointExec s2 t1 = genRecord1.sign) &&
      decide (etaPointExec s2 t4 = genRecord2.sign) &&
      decide (etaPointExec s2 t2 = genRecord3.sign) &&
      decide (etaPointExec s2 t3 = genRecord4.sign))
  -- *Inverse rerunning.*  The reconstruction step applied to the held table
  -- produced by consuming a freshly generated record returns the signed source
  -- point, and flips the sign with the target point.
  runCheck "reconstruction at t1 returns -s2"
    (optionBResidualEqExec (reconstructFromHeld heldAfterFirstProposal t1)
      (negBResidual s2))
  runCheck "reconstruction at -t1 returns s2"
    (optionBResidualEqExec
      (reconstructFromHeld heldAfterFirstProposal (negAResidual t1)) s2)
  -- The reconstructed point is the one whose edge sign with the target is `+1`,
  -- i.e. the pair actually emitted by the generator.
  runCheck "reconstructed pair is the emitted pair"
    (decide (etaPointExec (negBResidual s2) t1 = 1))
  -- Targets that hold no record are not reconstructed from.
  runCheck "no record held at t2"
    ((reconstructFromHeld heldAfterFirstProposal t2).isNone)
  IO.println ("canonical sign lift and inverse rerunning: all executable tests passed")
end Examples41
end TunnellMap


