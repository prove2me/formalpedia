-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_scheduled_ready_after_old
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T09:00:52.480958+00:00
-- url     : https://prove2.me/submissions/d8496c43-d3f4-4931-8180-b77bcbec44a8

import Definitions.hex_a5.hex_82.Def_DynApproxIdx_Main_NativeGoodScheduledReadyAfterOld

open DynApproxIdx.Main
open NativeGoodScheduledReadyAfterOld NativeExecutePatchPair NativePatchWindowLoad
open SignatureArena RangeTree.RAM NativeNumericBatch OrderedNameTable NumericParsePass

theorem solution :
    NativeGoodScheduledReadyAfterOld.Spec := by
  intro bits σ B top e x y w side t L before
  intro hBuild
  intro words start root' L' g d hPublished hFrame
  let t' := (pack t (x.rows e side)).2
  rcases hBuild words start root' L' g d hPublished hFrame with
    ⟨hSource, hTop, hInput, hSpells, hLower, hUpper, hWidth, hSide, hCapacity, hSeparated⟩
  rcases hPublished with ⟨_, _, hModel, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  have hModel' : models t' L' := by
    simpa [t'] using hModel
  exact ⟨⟨hSource, hTop, hInput, hModel', hSpells, hLower, hUpper, hWidth, hSide⟩,
    hCapacity, hSeparated⟩

