-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_empty_first_execution_image
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T19:05:17.458028+00:00
-- url     : https://prove2.me/submissions/7d896602-1d61-4ee6-9463-1bfedbc59453

import Definitions.hex_f9.hex_19.Def_DynApproxIdx_Main_NativeGoodEmptyFirstExecutionImage
import Theorems.hex_0b.hex_3c.Thm_DynApproxIdx_Main_native_good_parse_image_dual_fringe_frame
import Theorems.hex_9b.hex_42.Thm_DynApproxIdx_Main_native_good_empty_first_edit_parse_image
import Theorems.hex_c5.hex_8c.Thm_DynApproxIdx_Main_native_good_empty_canonical_window
import Theorems.hex_67.hex_4c.Thm_DynApproxIdx_Main_native_good_distinct_patch_windows
import Theorems.hex_fc.hex_6f.Thm_DynApproxIdx_Main_native_good_distinct_pointer_install
import Theorems.hex_22.hex_bd.Thm_DynApproxIdx_Main_native_good_parse_image_header_update_frame
import Theorems.hex_b3.hex_cf.Thm_DynApproxIdx_Main_native_good_parse_image_pointer_frame
import Theorems.hex_8d.hex_d0.Thm_DynApproxIdx_Main_native_good_empty_context_edges
import Theorems.hex_9b.hex_2e.Thm_DynApproxIdx_Main_native_good_canonical_prepared_patch_execution
import Theorems.hex_e0.hex_d7.Thm_DynApproxIdx_Main_native_good_canonical_prepared_empty_context_input

open DynApproxIdx.Main
open NativeGoodEmptyFirstExecutionImage NativeGoodEmptyFirstExecution NativeGoodEmptyFirstEditParseImage
open NativeGoodEmptyCanonicalWindow NativeGoodCanonicalEditStartPrepared
open NativeParseLevelsNoLetter NativeParseLevels NativeParseLevelsInit
open NativeGoodTextImage NativeStartEditDirectory NativeGoodDistinctPatchWindows
open NativeGoodDistinctPointerInstall NativeGoodParseImagePointerFrame NativeGoodParseImageHeaderUpdateFrame
open NativeGoodEmptyContextEdges NativeGoodCanonicalPreparedPatchExecution
open NativeGoodCanonicalPreparedEmptyContextInput
open NativeGoodCanonicalPreparedPatchInput NativeGoodCanonicalPreparedEmptyContextInput
open NativeNumericFormation NativeMeasuredSplice DirectoryParseRepair MeasuredSpliceCompanion
open NativePatchRelay NativeLetterIngress NativeEditFringes DualPatchFringes NativeRunBoundaries
open NativeGoodEmptyLiveSeed NativeEnterRejectedMode
open FixedScaleController (PassRow header rowAddress)
open OrderedNameTable SignatureArena PreparedParseContexts RangeTree.RAM

theorem solution : NativeGoodEmptyFirstExecutionImage.Spec := by
  intro w sc M X E N C D H parseU ops arenas coins m textImage
  intro R B jobs parseTop rows xs dones decs names parseNames initial high fallbackU inv top i e s0 raw final words L'
  intro image hx hParseU hArenas hTop hFallback hInv hH ingress prepared
  intro hD hHmem hFBmem hsum hzero hmid hR hsep hUFit a hiFit holdFit hnewFit hArenaRoom hArenaEq
  have imageFinal := native_good_empty_first_edit_parse_image R B jobs parseU H ops arenas
    D parseTop rows xs dones decs names initial high fallbackU inv top i e s0 raw final words L'
    image hParseU hArenas hTop hFallback hInv hH ingress prepared
  have windowMid := native_good_empty_canonical_window w sc M X E N C D H parseU ops arenas
    coins m textImage R B top (NativeEnterRejectedMode.width fallbackU)
    (NativeEnterRejectedMode.middle fallbackU) (NativeEnterRejectedMode.middle fallbackU)
    (NativeEnterRejectedMode.descriptor fallbackU) inv i e s0 raw final words L' prepared parseNames
  let mid := NativeEnterRejectedMode.middle fallbackU
  rcases native_good_distinct_patch_windows R B top (NativeEnterRejectedMode.width fallbackU)
      mid (NativeEnterRejectedMode.descriptor fallbackU) inv i parseU none [] e [] s0 raw final
      words L' hmid hR hsep hsum hzero prepared with
    ⟨bo, bn, hloc, hOldBand, hNewBand, hOldAway, hNewAway,
      hOldWords, hNewWords, hDisjoint⟩
  rcases windowMid with ⟨texts, name', stable, canonical, named, _, _⟩
  let char := ParseSymbol.letter (NativeLetterIngress.editLetter e [] i)
  have hnamed : name' char = raw.mem 56 := named
  have oldWords : wordsAt final.mem bo
      (source (spelling L') (fun _ => false)
        (List.map name' (List.replicate e.oldLength char))) := by
    simpa [NativeStartEditDirectory.before, hnamed] using hOldWords
  have newWords : wordsAt final.mem bn
      (source (spelling L') (fun _ => false)
        (List.map name' (List.replicate e.newLength char))) := by
    simpa [NativeStartEditDirectory.after, hnamed] using hNewWords
  have windowFinal : NativeGoodCanonicalEditStartPrepared.WindowResult ops [] [] parseNames e i bo bn raw final L' :=
    ⟨texts, name', stable, canonical, hnamed, oldWords, newWords⟩
  have hbo160 : 160 ≤ bo - 3 := by
    rcases hloc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      dsimp [DualPatchFringes.scratch] at hsep ⊢ <;> omega
  have hbn160 : 160 ≤ bn - 3 := by
    rcases hloc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      dsimp [DualPatchFringes.scratch] at hsep ⊢ <;> omega
  have hboR : bo < R := by rcases hloc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hbnR : bn < R := by rcases hloc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  let dH := final.put (header + 7) parseU
  have hHeaderAddr : header + 7 < R := by norm_num [header]; omega
  have hHeaderRun : BEval R (.store (.lit (header + 7)) (.lit parseU)) final 1 dH := by
    change BEval R (.store (.lit (header + 7)) (.lit parseU)) final 1
      (final.put (header + 7) parseU)
    exact .store
      (by simpa [Expr.small, header] using hHeaderAddr)
      (.inr (by norm_num [Expr.eval, header])) hUFit
  have headerFrame (c : ℕ) (hc : c ≠ header + 7) : dH.mem c = final.mem c := by
    change Function.update final.mem (header + 7) parseU c = final.mem c
    rw [Function.update_of_ne hc]
  have headerFrame (c : ℕ) (hc : c ≠ header + 7) : dH.mem c = final.mem c := by
    change Function.update final.mem (header + 7) parseU c = final.mem c
    rw [Function.update_of_ne hc]
  have imageH := native_good_parse_image_header_update_frame ops arenas D H parseTop parseU
    rows xs dones decs names final parseU imageFinal hParseU high
  have oldWordsH : wordsAt dH.mem bo
      (source (spelling L') (fun _ => false)
        (List.map name' (List.replicate e.oldLength char))) := by
    intro k hk
    rw [headerFrame (bo + k) (by norm_num [header]; omega)]
    exact oldWords k hk
  have newWordsH : wordsAt dH.mem bn
      (source (spelling L') (fun _ => false)
        (List.map name' (List.replicate e.newLength char))) := by
    intro k hk
    rw [headerFrame (bn + k) (by norm_num [header]; omega)]
    exact newWords k hk
  have windowH : NativeGoodCanonicalEditStartPrepared.WindowResult ops [] [] parseNames e i bo bn raw dH L' :=
    ⟨texts, name', stable, canonical, hnamed, oldWordsH, newWordsH⟩
  have oldWordsH : wordsAt dH.mem bo
      (source (spelling L') (fun _ => false)
        (List.map name' (List.replicate e.oldLength char))) := by
    intro k hk
    rw [headerFrame (bo + k) (by norm_num [header]; omega)]
    exact oldWords k hk
  have newWordsH : wordsAt dH.mem bn
      (source (spelling L') (fun _ => false)
        (List.map name' (List.replicate e.newLength char))) := by
    intro k hk
    rw [headerFrame (bn + k) (by norm_num [header]; omega)]
    exact newWords k hk
  have windowH : NativeGoodCanonicalEditStartPrepared.WindowResult ops [] [] parseNames e i bo bn raw dH L' :=
    ⟨texts, name', stable, canonical, hnamed, oldWordsH, newWordsH⟩
  obtain ⟨dP, pointerRun, oldPtr, newPtr, windowP, pointerFrame⟩ :=
    native_good_distinct_pointer_install R ops [] [] parseNames e i bo bn raw dH L'
      windowH hbo160 hbn160 hboR hbnR
  have imageP := native_good_parse_image_pointer_frame ops arenas D H parseTop parseU
    rows xs dones decs names dH dP imageH hParseU high pointerFrame
  let row := rows 0
  let done := doneAt ops dones 0
  have hl : 0 < H := hH
  rcases imageP.1.1.levels 0 hl with
    ⟨enough, cap, lim, height, extent, gap, plane, upper, bottom,
      stored, dictionary, tree, ready, measured, faithful⟩
  have ptrFrameAt (c : ℕ) (hOld : c ≠ DualPatchFringes.oldMiddle)
      (hNew : c ≠ DualPatchFringes.newMiddle) : dP.mem c = dH.mem c :=
    pointerFrame c hOld hNew
  have memFrame (c : ℕ) (hOld : c ≠ DualPatchFringes.oldMiddle)
      (hNew : c ≠ DualPatchFringes.newMiddle) (hHeader : c ≠ header + 7) :
      dP.mem c = final.mem c := (ptrFrameAt c hOld hNew).trans (headerFrame c hHeader)
  have hD' : dP.mem (header + 4) = D := by
    rw [memFrame _ (by norm_num [DualPatchFringes.oldMiddle, header])
      (by norm_num [DualPatchFringes.newMiddle, header]) (by norm_num [header])]
    exact hD
  have hH' : dP.mem (header + 5) = H := by
    rw [memFrame _ (by norm_num [DualPatchFringes.oldMiddle, header])
      (by norm_num [DualPatchFringes.newMiddle, header]) (by norm_num [header])]
    exact hHmem
  have hU' : dP.mem (header + 7) = parseU := by
    rw [ptrFrameAt _ (by norm_num [DualPatchFringes.oldMiddle, header])
      (by norm_num [DualPatchFringes.newMiddle, header])]
    simp [dH, NatState.put, header]
  have control : windowData parseU row D 0 H i e.oldLength e.newLength bo bn dP.mem := by
    refine ⟨hD', hH', hU', ?_, ?_, ?_, ?_, oldPtr, newPtr, ?_⟩
    · rw [memFrame _ (by norm_num [DualPatchFringes.oldMiddle, DirectoryParseRepair.passCell])
        (by norm_num [DualPatchFringes.newMiddle, DirectoryParseRepair.passCell])
        (by norm_num [header, DirectoryParseRepair.passCell])]
      exact prepared.controls.1
    · rw [memFrame _ (by norm_num [DualPatchFringes.oldMiddle, DirectoryParseRepair.cutCell])
        (by norm_num [DualPatchFringes.newMiddle, DirectoryParseRepair.cutCell])
        (by norm_num [header, DirectoryParseRepair.cutCell])]
      exact prepared.controls.2.1
    · rw [memFrame _ (by norm_num [DualPatchFringes.oldMiddle, DirectoryParseRepair.removeCell])
        (by norm_num [DualPatchFringes.newMiddle, DirectoryParseRepair.removeCell])
        (by norm_num [header, DirectoryParseRepair.removeCell])]
      exact prepared.controls.2.2.1
    · rw [memFrame _ (by norm_num [DualPatchFringes.oldMiddle, DirectoryParseRepair.lengthCell])
        (by norm_num [DualPatchFringes.newMiddle, DirectoryParseRepair.lengthCell])
        (by norm_num [header, DirectoryParseRepair.lengthCell])]
      exact prepared.controls.2.2.2.2
    · simpa [row, done] using stored
  let before := List.replicate e.oldLength (raw.mem 56)
  let after := List.replicate e.newLength (raw.mem 56)
  let emptyLayout : NativeGoodCanonicalPreparedEmptyContextInput.Layout
      (ops 0) a D 0 H parseTop parseU row none done (decs 0) (names 0)
      i bo bn before after (spelling L') (fun _ => false) dP := {
    control := by simpa [before, after] using control
    arena := enough
    ordinal := hl
    directory := imageP.1.1.directory
    sourceFloor := imageP.1.1.sourceFloor
    sourceCapacity := cap
    heapLimit := lim
    height := height
    plane := plane
    levelFit := by simpa [a] using hiFit
    oldFit := by simpa [before] using holdFit
    newFit := by simpa [after] using hnewFit
    extent := extent
    planeGap := gap
    upperBits := upper
    bottomBits := bottom
    dictionary := by simpa [a, row, done, hx] using dictionary
    tree := by simpa [a, row, done, hx] using tree
    ready := by simpa [a, row, done, hx] using ready
    measured := by simpa [a, row, done, hx] using measured
    faithful := by simpa [hx] using faithful
    oldWindow := by
      rcases hloc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [before, NativeStartEditDirectory.before] at * <;>
        unfold DualPatchFringes.Band <;> simp only [List.length_replicate] <;> omega
    newWindow := by
      rcases hloc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [after, NativeStartEditDirectory.after] at * <;>
        unfold DualPatchFringes.Band <;> simp only [List.length_replicate] <;> omega
    oldBeyond := hOldAway
    newBeyond := hNewAway
    disjoint := by
      intro z hz
      exact hDisjoint z (by simpa [before, NativeStartEditDirectory.before] using hz)
  }
  let xs0 := NativeEditFringes.sequence (decs 0) (DualPatchFringes.form (none : Table))
  let left0 := NativeEditFringes.left (ops 0) (names 0) (xs0.take i)
  let right0 := NativeEditFringes.right (ops 0) (names 0) (xs0.drop (i + before.length))
  have edges := native_good_empty_context_edges a.R (widths parseU) (sideBase parseU H row)
    bo bn before.length after.length (decs 0) (names 0) (ops 0) dP
    (spelling L') (fun _ => false)
  have edges' : edgeCells a.R (widths parseU) (sideBase parseU H row) bo before.length
        (spelling L') (fun _ => false) dP left0 right0 ∧
      edgeCells a.R (widths parseU) (sideBase parseU H row) bn after.length
      (spelling L') (fun _ => false) dP left0 right0 := by
    simpa [xs0, left0, right0, NativeEditFringes.sequence, DualPatchFringes.form,
      NativeEditFringes.left, NativeEditFringes.right, NativeEditFringes.wire,
      MeasuredParseEndpoints.descriptor, MeasuredParseEndpoints.info] using edges
  have scratchIds : ∀ id, id ∈ one left0 ++ one right0 →
      widths parseU + id < DualPatchFringes.scratch parseU := by
    intro id hid
    have impossible : False := by
      simpa [xs0, left0, right0, NativeEditFringes.sequence, DualPatchFringes.form,
        NativeEditFringes.left, NativeEditFringes.right, NativeEditFringes.wire,
        MeasuredParseEndpoints.descriptor, MeasuredParseEndpoints.info,
        NativeRunBoundaries.one] using hid
    exact impossible.elim
  let layout : NativeGoodCanonicalPreparedPatchInput.Layout (ops 0) a D 0 H parseTop parseU
      row none done (decs 0) (names 0) i bo bn before after (spelling L') (fun _ => false) dP := {
    control := emptyLayout.control
    arena := emptyLayout.arena
    ordinal := emptyLayout.ordinal
    directory := emptyLayout.directory
    sourceFloor := emptyLayout.sourceFloor
    sourceCapacity := emptyLayout.sourceCapacity
    heapLimit := emptyLayout.heapLimit
    height := emptyLayout.height
    plane := emptyLayout.plane
    levelFit := emptyLayout.levelFit
    oldFit := emptyLayout.oldFit
    newFit := emptyLayout.newFit
    extent := emptyLayout.extent
    planeGap := emptyLayout.planeGap
    upperBits := emptyLayout.upperBits
    bottomBits := emptyLayout.bottomBits
    dictionary := emptyLayout.dictionary
    tree := emptyLayout.tree
    ready := emptyLayout.ready
    measured := emptyLayout.measured
    faithful := emptyLayout.faithful
    oldWindow := emptyLayout.oldWindow
    newWindow := emptyLayout.newWindow
    oldBeyond := emptyLayout.oldBeyond
    newBeyond := emptyLayout.newBeyond
    disjoint := emptyLayout.disjoint
    controls := ⟨edges'.1, edges'.2, scratchIds⟩
  }
  obtain ⟨k, dOut, bound, fringeRun, fringeOut⟩ :=
    native_good_canonical_prepared_patch_execution R ops [] [] parseNames e i bo bn raw dH dP L'
      windowP pointerRun oldPtr newPtr (ops 0) a D 0 H parseTop parseU row none done
      (decs 0) (names 0) before after hArenaEq rfl rfl layout
  have fringeRun' : BEval a.R (DualPatchFringes.program (NativeParseInfo.kind (ops 0))) dP k dOut := by
    rw [hArenaEq]
    exact fringeRun
  have topLeU : parseTop ≤ parseU := by rw [← lim]; exact cap
  have imageOut := native_good_parse_image_dual_fringe_frame R B jobs ops arenas D H parseTop parseU
    rows xs dones decs names dP dOut imageP high hArenas hParseU topLeU (ops 0) i bo bn none
    (decs 0) (names 0) before after (spelling L') (fun _ => false) hOldAway hNewAway fringeOut
  have outputWitness : NativeGoodEmptyFirstExecutionImage.OutputWitness (ops 0) parseU i bo bn
      none (decs 0) (names 0) before after (spelling L') (fun _ => false) dP dOut := ⟨fringeOut⟩
  exact ⟨bo, bn, dH, dP, dOut, k, hloc, hHeaderRun, pointerRun, windowP,
    bound, fringeRun', ⟨outputWitness, imageOut⟩⟩

