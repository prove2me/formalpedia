-- Prove2me | Definitions.hex_d8.hex_f6.Def_TunnellMap_Examples41GeneratorRun
-- name    : TunnellMap_Examples41GeneratorRun
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T06:48:15.03451+00:00
-- url     : https://prove2.me/theorems/d8f6913a-4505-5c08-9bd0-61c79c3db86a
-- title:
--   Examples41 Generator Run
-- statement:
--   Definitions and structural lemmas for Examples41 Generator Run, from Aakash Gurung (GrgAakash/tunnell-two-to-one-map; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Two-to-one executable map between Tunnell representation sets development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/Examples41GeneratorRun.lean

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_7a.hex_8d.Def_TunnellMap_Examples41Generator
import Definitions.hex_ce.hex_0b.Def_TunnellMap_RecordDeferredAcceptance
set_option autoImplicit true
namespace TunnellMap
namespace Examples41
open OrderedGenerator BlockGen RecordDA
set_option maxRecDepth 100000
def keyEqExec (k₁ k₂ : DirectionKey) : Bool :=
  !keyLtExec k₁ k₂ && !keyLtExec k₂ k₁
def recordEqExec (a b : IncidentRecord) : Bool :=
  keyEqExec a.key b.key && decide (a.target = b.target) && decide (a.sign = b.sign)
def recordListEqExec : List IncidentRecord → List IncidentRecord → Bool
  | [], [] => true
  | a :: as, b :: bs => recordEqExec a b && recordListEqExec as bs
  | _, _ => false
def genStateEqExec (st₁ st₂ : GenState) : Bool :=
  decide (st₁.nextBlock = st₂.nextBlock) && recordListEqExec st₁.pending st₂.pending
def emissionEqExec (o : Option (IncidentRecord × GenState))
    (r : IncidentRecord) (st : GenState) : Bool :=
  match o with
  | none => false
  | some (r', st') => recordEqExec r' r && genStateEqExec st' st
def runCheck (name : String) (b : Bool) : IO Unit :=
  unless b do throw (IO.userError ("executable generator test failed: " ++ name))
def genRecord1 : IncidentRecord := ⟨primitiveKey ⟨1, -1, 1⟩, ⟨-4, -3, 0⟩, -1⟩
def genRecord2 : IncidentRecord := ⟨primitiveKey ⟨1, 1, 1⟩, ⟨0, -3, 4⟩, -1⟩
def genRecord3 : IncidentRecord := ⟨primitiveKey ⟨1, -4, 1⟩, ⟨-4, 3, 0⟩, -1⟩
def genRecord4 : IncidentRecord := ⟨primitiveKey ⟨1, 4, 1⟩, ⟨0, -3, -4⟩, 1⟩
def betterRecord : IncidentRecord := ⟨primitiveKey ⟨1, 0, 0⟩, genRecord1.target, 1⟩
def daRun0 : DARun 41 := DARun.initial [s2]
def contestedRun : DARun 41 where
  sources := [s2]
  queue := [s2]
  gen := fun _ => GenState.initial
  held := fun t => if t = genRecord1.target then some (s2, betterRecord) else none
  assigned := fun _ => none
def runGeneratorTests : IO Unit := do
  -- *Block contents.*  The first four blocks of `s2` retain nothing at all.
  runCheck "block 1 empty" ((blockRecords s2 frame41 1).isEmpty)
  runCheck "block 2 empty" ((blockRecords s2 frame41 2).isEmpty)
  runCheck "block 3 empty" ((blockRecords s2 frame41 3).isEmpty)
  runCheck "block 4 empty" ((blockRecords s2 frame41 4).isEmpty)
  -- Block `h = 5` retains two records, sorted by projective key.
  runCheck "block 5 records"
    (recordListEqExec (blockRecords s2 frame41 5) [genRecord1, genRecord2])
  -- Block `h = 20` retains two records, sorted by projective key.
  runCheck "block 20 records"
    (recordListEqExec (blockRecords s2 frame41 20) [genRecord3, genRecord4])
  -- *Advancement and disposal.*  From the initial state the generator builds
  -- and discards the four empty blocks `h = 1,…,4`, builds block `h = 5`,
  -- emits its first record, and stores only the remainder of that single
  -- block, with the block cursor standing at `6`.
  runCheck "first advance"
    (emissionEqExec (advance s2 frame41 GenState.initial) genRecord1 ⟨6, [genRecord2]⟩)
  -- The next advance empties the stored block without moving the cursor.
  runCheck "second advance"
    (emissionEqExec (advance s2 frame41 ⟨6, [genRecord2]⟩) genRecord2 ⟨6, []⟩)
  -- Disposal of a run of empty blocks: with the stored block exhausted, the
  -- generator discards blocks `h = 6,…,19`, all of which are empty, and
  -- resumes emission at block `h = 20`.
  runCheck "skip empty blocks"
    (emissionEqExec (advance s2 frame41 ⟨6, []⟩) genRecord3 ⟨21, [genRecord4]⟩)
  -- After the last record the generator is exhausted.
  runCheck "exhaustion" ((advance s2 frame41 ⟨21, []⟩).isNone)
  -- *One-block storage.*  No state reached during the run ever stores more
  -- than the remainder of a single block, here at most one record.
  runCheck "one-block storage"
    (((advance s2 frame41 GenState.initial).map fun p => decide (p.2.pending.length ≤ 1)).getD false &&
      ((advance s2 frame41 ⟨6, []⟩).map fun p => decide (p.2.pending.length ≤ 1)).getD false)
  -- *The complete emitted trace* of `s2`: exactly the four records of the
  -- manuscript's preference row for `s2`.
  runCheck "full trace"
    (recordListEqExec (fullTrace s2 frame41) [genRecord1, genRecord2, genRecord3, genRecord4])
  -- The driver loop `drain` reproduces that trace.
  runCheck "drain"
    (recordListEqExec (drain s2 frame41 GenState.initial)
      [genRecord1, genRecord2, genRecord3, genRecord4])
  -- *Deferred-acceptance consumption.*  The record that the first
  -- deferred-acceptance step consumes, obtained by running the generator
  -- stored for `s2` in the initial control state.
  runCheck "DA consumes generated record"
    (emissionEqExec (advance s2 frame41 (daRun0.gen s2)) genRecord1 ⟨6, [genRecord2]⟩)
  -- The sign carried by that record is the manuscript's `η = -1`.
  runCheck "DA record sign" (decide (genRecord1.sign = -1))
  -- The generated proposal really does lose against `betterRecord`.
  runCheck "rejected proposal loses" (!keyLtExec genRecord1.key betterRecord.key)
  IO.println ("one-block generator and record-driven DA: all executable tests passed")
end Examples41
end TunnellMap


