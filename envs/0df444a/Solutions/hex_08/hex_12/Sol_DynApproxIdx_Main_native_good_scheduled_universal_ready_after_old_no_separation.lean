-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_scheduled_universal_ready_after_old_no_separation
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T11:35:03.692136+00:00
-- url     : https://prove2.me/submissions/59dc027a-bbac-4937-b809-99df9a8d2d1c

import Definitions.hex_6e.hex_44.Def_DynApproxIdx_Main_NativeGoodScheduledUniversalReadyAfterOldNoSeparation
import Theorems.hex_0c.hex_a0.Thm_DynApproxIdx_Main_native_good_scheduled_universal_ready_after_old
import Theorems.hex_c2.hex_b1.Thm_DynApproxIdx_Main_native_good_scheduled_window_separation

open DynApproxIdx.Main
open NativeGoodScheduledUniversalReadyAfterOldNoSeparation NativeGoodScheduledUniversalReadyAfterOld
open NativeGoodScheduledWindowSeparation NativeExecuteEditLayer NativeExecutePatchPair
open NativeGoodFallbackPatchBankWindow FixedScaleController NativeRunBoundaries NativeEnterRejectedMode
open NativeNumericBatch OrderedNameTable NumericParsePass NativePatchWindowLoad
open NativePatchEmission NativeNumericFormation

theorem solution :
    NativeGoodScheduledUniversalReadyAfterOldNoSeparation.Spec := by
  intro bits b s power σ B top root H rawOld rawNew fallbackU e x y w side t L c
    words start root' L' g d p hs hbase hp hraw hH hpower hscale htop hready hpub hNext
    hOldText hNewSize hedge hPlan hPhysical
  have hPlan' : ∀ j, j < H → e j = (p j).edges ∧ x j = (p j).left ∧ y j = (p j).right ∧
      (p j).current.U = arenaSize b power s ∧ (p j).current.pass = j ∧
      (p j).bank = NativeGoodFallbackPatchBankWindow.bank (arenaSize b power s) fallbackU j ∧
      (p j).radix = B := by
    intro j hj
    rcases hPlan j hj with ⟨he, hx, hy, hU, hphase, hbank, hradix, _, _⟩
    exact ⟨he, hx, hy, hU, hphase, hbank, hradix⟩
  have hSep := native_good_scheduled_window_separation b s power fallbackU H p
    hs hp hpower hscale hH (by
      intro j hj
      rcases hPlan j hj with ⟨_, _, _, hU, hphase, hbank, _, hmiddle, hlower⟩
      exact ⟨hU, hphase, hbank, hmiddle, hlower⟩)
  have hPhysical' : ∀ j, j < H → ∀ words' start' root'' L'' g' d',
      Published σ B top words' start' root'' (e j) (x j) .old
        (w j) (side j) (t j) (L j) L'' g' d' →
      WindowFrame .old top words' start' ((p j).left.limit) (c j) d' →
      157 < (p j).right.source ∧ 157 < top+words' ∧
      NativePatchWindowLoad.Input (RangeTree.RAM.cap σ) (p j).radix (top+words') (p j).right.limit
        (p j).newMiddle (p j).right.source root'' .new (w j) (side j) (p j).edges.mode
        (p j).edges.lower (p j).edges.upper (p j).after
        (pack (t j) ((x j).rows (e j) (side j))).2 (SignatureArena.observe d') ∧
      spells L'' (p j).right.ids (p j).right.text ∧
      edgeMatches L'' (p j).edges.lower (p j).edges.left ∧
      edgeMatches L'' (p j).edges.upper (p j).edges.right ∧
      (∀ i a, L''[i]? = some a → w j i = a.spell.length) ∧
      ((p j).edges.mode = Pass.pairs → ∀ i a, L''[i]? = some a →
        (side j i = true ↔ a ∈ (p j).edges.side)) ∧
      ((p j).left.limit ≤ (p j).right.source ∨ (p j).right.limit ≤ start') := by
    intro j hj words' start' root'' L'' g' d' hPublished hFrame
    rcases hPhysical j hj words' start' root'' L'' g' d' hPublished hFrame with
      ⟨hSource, hTop, hInput, hSpells, hLower, hUpper, hWidth, hSide⟩
    exact ⟨hSource, hTop, hInput, hSpells, hLower, hUpper, hWidth, hSide, Or.inl (hSep j hj)⟩
  exact native_good_scheduled_universal_ready_after_old b s power σ B top root H rawOld rawNew
    fallbackU e x y w side t L c words start root' L' g d p
    hs hbase hp hraw hH hpower hscale htop hready hpub hNext hOldText hNewSize hedge hPlan' hPhysical'

