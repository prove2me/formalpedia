-- Prove2me | Definitions.hex_a3.hex_a5.Def_TunnellMap_Examples41Deterministic
-- name    : TunnellMap_Examples41Deterministic
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T07:05:41.296146+00:00
-- url     : https://prove2.me/theorems/a3a5a43d-bc73-5bbc-9e15-f28906099ed5
-- title:
--   Examples41 Deterministic
-- statement:
--   Definitions and structural lemmas for Examples41 Deterministic, from Aakash Gurung (GrgAakash/tunnell-two-to-one-map; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Two-to-one executable map between Tunnell representation sets development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/Examples41Deterministic.lean

import Definitions.hex_c9.hex_25.Def_TunnellMap_Examples41CanonicalRerun
import Definitions.hex_4e.hex_6b.Def_TunnellMap_ComputableFullMap
set_option autoImplicit true
namespace TunnellMap
namespace Examples41
open RecordDA
set_option maxRecDepth 100000
theorem squarefree41 : Squarefree (41 : ℤ) :=
  (by norm_num : Prime (41 : ℤ)).squarefree
def frameExec41 : OrthogonalFrame (tau (residualSourceLift s2)) :=
  frameExec squarefree41 s2
def rosterExec41 : List (BResidual 41) := sourceRosterExec 41
def framesExec41 : FrameFamily 41 := framesExec squarefree41
def residualMapExec41 : BResidual 41 → AResidual 41 :=
  residualMapExec (by norm_num) squarefree41 t1
def inverseExec41 : AResidual 41 → BResidual 41 :=
  inverseByRerunExec squarefree41 s1
def aResidualEqExec (u w : AResidual 41) : Bool :=
  tripleEqExec (residualTargetLift u) (residualTargetLift w)
def bResidualListEqExec : List (BResidual 41) → List (BResidual 41) → Bool
  | [], [] => true
  | u :: us, w :: ws => bResidualEqExec u w && bResidualListEqExec us ws
  | _, _ => false
def isReducedPairExec (uv : Triple × Triple) : Bool :=
  decide (|2 * dot uv.1 uv.2| ≤ dot uv.1 uv.1) && decide (dot uv.1 uv.1 ≤ dot uv.2 uv.2)
def skewU : Triple := ⟨10, 0, 0⟩
def skewV : Triple := ⟨1, 1, 0⟩
def runDeterministicTests : IO Unit := do
  -- *Deterministic orthogonal frame.*  The extended-Euclidean construction on
  -- the source lift `τ(s₂) = (0,-5,-4)` returns the manuscript's frame.
  runCheck "frame e₁" (tripleEqExec frameExec41.e₁ ⟨1, 0, 0⟩)
  runCheck "frame e₂" (tripleEqExec frameExec41.e₂ ⟨0, -4, 5⟩)
  runCheck "frame z" (tripleEqExec frameExec41.z ⟨0, -1, 1⟩)
  -- The computed frame is the one used by the existing `n = 41` example.
  runCheck "frame agrees with frame41"
    (tripleEqExec frameExec41.e₁ frame41.e₁ &&
      tripleEqExec frameExec41.e₂ frame41.e₂)
  -- Its basis vectors really are orthogonal to the source lift, and their
  -- cross product is the source lift itself.
  runCheck "frame orthogonal"
    (decide (dot (tau (residualSourceLift s2)) frameExec41.e₁ = 0) &&
      decide (dot (tau (residualSourceLift s2)) frameExec41.e₂ = 0))
  runCheck "frame cross"
    (tripleEqExec (cross frameExec41.e₁ frameExec41.e₂)
      (tau (residualSourceLift s2)))
  -- *Lagrange–Gauss reduction.*  A skew basis of the plane `z = 0` is reduced
  -- to a short, sign-normalized basis of the same lattice.
  runCheck "reduction value"
    (tripleEqExec (lgReduce skewU skewV).1 ⟨1, 1, 0⟩ &&
      tripleEqExec (lgReduce skewU skewV).2 ⟨-5, 5, 0⟩)
  runCheck "reduction is reduced" (isReducedPairExec (lgReduce skewU skewV))
  runCheck "reduction preserves the lattice determinant"
    (tripleEqExec (cross (lgReduce skewU skewV).1 (lgReduce skewU skewV).2)
      (cross skewU skewV))
  -- The reduction of the already-reduced computed frame changes nothing.
  runCheck "frame already reduced"
    (isReducedPairExec (frameExec41.e₁, frameExec41.e₂))
  -- *Source-roster enumeration.*  Four canonical residual sources, in the
  -- manuscript's canonical order.
  runCheck "roster length" (decide (rosterExec41.length = 4))
  runCheck "roster contents" (bResidualListEqExec rosterExec41 [s1, s2, s3, s4])
  runCheck "roster is strictly increasing"
    (rosterExec41.zip rosterExec41.tail |>.all fun p =>
      tripleLexLtExec p.1.1.1 p.2.1.1)
  -- Every enumerated point is canonical in its antipodal orbit.
  runCheck "roster entries are canonical"
    (rosterExec41.all fun s => bResidualEqExec (canonicalBExec s) s)
  -- No antipode of an enumerated point is enumerated.
  runCheck "one representative per orbit"
    (rosterExec41.all fun s =>
      !(rosterExec41.any fun t => bResidualEqExec t (negBResidual s)))
  -- *Frame family.*  Every roster source carries an orthogonal reduced frame.
  runCheck "frame family orthogonal"
    (rosterExec41.all fun s =>
      decide (dot (tau (residualSourceLift s)) (framesExec41 s).e₁ = 0) &&
        decide (dot (tau (residualSourceLift s)) (framesExec41 s).e₂ = 0))
  runCheck "frame family cross"
    (rosterExec41.all fun s =>
      tripleEqExec (cross (framesExec41 s).e₁ (framesExec41 s).e₂)
        (tau (residualSourceLift s)))
  runCheck "frame family reduced"
    (rosterExec41.all fun s =>
      isReducedPairExec ((framesExec41 s).e₁, (framesExec41 s).e₂))
  -- *One forward residual computation.*  The whole pipeline — roster, frames,
  -- block generators, record-driven deferred acceptance, canonical sign lift —
  -- is run to compute the image of `s2`.
  runCheck "forward residual value"
    (tripleEqExec (residualMapExec41 s2).1.1 ⟨4, -3, 0⟩)
  -- The antipodal source gets the antipodal target: the sign lift is genuine.
  runCheck "forward residual sign"
    (aResidualEqExec (residualMapExec41 (negBResidual s2))
      (negAResidual (residualMapExec41 s2)))
  -- *One inverse residual computation*, by rerunning the same computation.
  runCheck "inverse residual value"
    (bResidualEqExec (inverseExec41 (residualMapExec41 s2)) s2)
  runCheck "inverse residual on the antipode"
    (bResidualEqExec (inverseExec41 (negAResidual (residualMapExec41 s2)))
      (negBResidual s2))
  -- The forward and inverse maps are mutually inverse on the whole roster.
  runCheck "round trip on the roster"
    (rosterExec41.all fun s =>
      bResidualEqExec (inverseExec41 (residualMapExec41 s)) s)
  IO.println ("deterministic frame, reduction, roster and pipeline: all executable tests passed")
end Examples41
end TunnellMap


