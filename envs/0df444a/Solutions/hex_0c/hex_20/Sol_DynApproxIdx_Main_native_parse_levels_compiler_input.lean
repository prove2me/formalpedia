-- Prove2me | solution 1 for DynApproxIdx.Main.native_parse_levels_compiler_input
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T19:32:29.386957+00:00
-- url     : https://prove2.me/submissions/fecc8fbe-1c2d-4484-8139-723449c6f289

import Definitions.hex_ff.hex_73.Def_DynApproxIdx_Main_NativeParseLevelsCompilerInput

namespace DynApproxIdx.Main
open FixedScaleController DirectoryParseRepair NativeCompiledParseEdit NativeParseLevels
open NativeParseLevelsSoundAdvance NativeParseLevelsCompilerInput
open OrderedNameTable NativeMeasuredSplice

theorem solution_impl : NativeParseLevelsCompilerInput.Spec := by
  intro ops arenas D H top U rows xs dones decs names s j op a row x q bitBase i n width side rs old
    image hj hop ha hrow hx hold hcontrol hhigh hjobs hbit hcompiled
  subst op
  subst a
  subst row
  subst x
  subst old
  have level := image.1.levels j hj
  simp only [NativeParseLevels.arenaAt, NativeParseLevels.doneAt] at level
  rcases level with ⟨enough, topBound, limitU, heightBound, scratchBound, planes, companion,
    sideLt, sideLow, storedRow, placed, healthy, rootReady, lookupReady, faithful⟩
  have hcompiled' := hcompiled
  rw [hbit] at hcompiled'
  exact {
    control := hcontrol
    ordinal := hj
    directory := image.1.directory
    floor := image.1.sourceFloor
    heapSize := limitU
    modeCompanion := companion
    heightBudget := heightBound
    jobs := hjobs
    arena := enough
    capacity := hcompiled'.capacity
    bufferBeyond := hcompiled'.bufferBeyond
    sideBeyond := hcompiled'.sideBeyond
    bufFit := hcompiled'.bufFit
    bitFit := hcompiled'.bitFit
    rowsFit := hcompiled'.rowsFit
    count := hcompiled'.count
    cut := hcompiled'.cut
    remove := hcompiled'.remove
    text := hcompiled'.text
    height := hcompiled'.height
    sourceKind := hcompiled'.sourceKind
    sound := hcompiled'.sound
    tree := placed
    ready := healthy
    root := rootReady
    oldHigh := hhigh
    entries := hcompiled'.entries
    bits := hcompiled'.bits
    inputWords := hcompiled'.inputWords }

end DynApproxIdx.Main

theorem solution : DynApproxIdx.Main.NativeParseLevelsCompilerInput.Spec := DynApproxIdx.Main.solution_impl
