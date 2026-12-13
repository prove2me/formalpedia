-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_scheduled_universal_ready_after_old
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T10:44:10.312666+00:00
-- url     : https://prove2.me/submissions/65efd99b-c83e-44f5-9ab4-f50f2c79b289

import Definitions.hex_6e.hex_43.Def_DynApproxIdx_Main_NativeGoodScheduledUniversalReadyAfterOld
import Theorems.hex_ac.hex_5c.Thm_DynApproxIdx_Main_native_good_scheduled_published_capacity
import Theorems.hex_03.hex_d3.Thm_DynApproxIdx_Main_native_good_scheduled_ready_after_old

open DynApproxIdx.Main
open NativeGoodScheduledUniversalReadyAfterOld NativeGoodScheduledPublishedCapacity
open NativeExecuteEditLayer NativeExecutePatchPair NativeGoodFallbackPatchBankWindow
open NativeGoodScheduledReadyAfterOld NativeNumericBatch OrderedNameTable NumericParsePass
open NativePatchWindowLoad NativePatchEmission NativeNumericFormation

theorem solution :
    NativeGoodScheduledUniversalReadyAfterOld.Spec := by
  intro bits b s power σ B top root H rawOld rawNew fallbackU e x y w side t L c
    words start root' L' g d p hs hbase hp hraw hH hpower hscale htop hready hpub hNext
    hOldText hNewSize hedge hPlan hPhysical
  have hCapacity := native_good_scheduled_published_capacity b s power σ B top root H
    rawOld rawNew fallbackU e x y w side t L c words start root' L' g d p
    hs hbase hp hraw hH hpower hscale htop hready hpub hNext hOldText hNewSize hedge
    (by
      intro j hj
      rcases hPlan j hj with ⟨he, hx, hy, hU, hphase, hbank, _⟩
      exact ⟨he, hx, hy, hU, hphase, hbank⟩)
  intro j hj
  have hReady := native_good_scheduled_ready_after_old σ B top (e j) (x j) (y j)
    (w j) (side j) (t j) (L j) (c j) ?_
  · exact hReady
  · intro words' start' root'' L'' g' d' hPublished hFrame
    rcases hPlan j hj with ⟨he, hx, hy, hU, hphase, hbank, hradix⟩
    have hCapacity' := hCapacity j hj words' start' root'' L'' g' d' hPublished
    have hPhys := hPhysical j hj words' start' root'' L'' g' d' hPublished
      (by simpa [hx] using hFrame)
    rcases hPhys with ⟨hSource, hTop, hInput, hSpells, hLower, hUpper, hWidth, hSide, hSeparated⟩
    have hSource' : 157 < (y j).source := by simpa [hy] using hSource
    have hInput' : NativePatchWindowLoad.Input (RangeTree.RAM.cap σ) B (top+words')
        (y j).limit (y j).middle (y j).source root'' .new (w j) (side j)
        (e j).mode (e j).lower (e j).upper (y j).ids
        (pack (t j) ((x j).rows (e j) (side j))).2 (SignatureArena.observe d') := by
      simpa [he, hy, hradix, NativeExecuteEditLayer.Plan.right,
        NativeEmitParentPatch.window] using hInput
    have hSpells' : spells L'' (y j).ids (y j).text := by simpa [hy] using hSpells
    have hLower' : edgeMatches L'' (e j).lower (e j).left := by simpa [he] using hLower
    have hUpper' : edgeMatches L'' (e j).upper (e j).right := by simpa [he] using hUpper
    have hSide' : (e j).mode = Pass.pairs → ∀ i a, L''[i]? = some a →
        (side j i = true ↔ a ∈ (e j).side) := by simpa [he] using hSide
    have hSeparated' : (x j).limit ≤ (y j).source ∨ (y j).limit ≤ start' := by
      simpa [hx, hy] using hSeparated
    exact ⟨hSource', hTop, hInput', hSpells', hLower', hUpper', hWidth, hSide',
      hCapacity', hSeparated'⟩

