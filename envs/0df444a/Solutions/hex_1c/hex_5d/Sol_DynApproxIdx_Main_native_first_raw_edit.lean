-- Prove2me | solution 1 for DynApproxIdx.Main.native_first_raw_edit
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-14T14:45:10.600513+00:00
-- url     : https://prove2.me/submissions/8970424e-3b6e-47df-96b1-e817a871ec5b

import Definitions.hex_88.hex_73.Def_DynApproxIdx_Main_NativeFirstRawEdit

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
namespace RawSeedProof
open DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodEmptyLiveSeed

private theorem emptyImage : DynApproxIdx.Main.NativeGoodEmptyLiveSeed.Spec := by
  intro R U inv B top s hU hinv hscratch htop hB hroom hR hinvR hdir hlen hhigh hflag
  constructor
  · simpa [seed, RangeTree.RAM.NatState.put, NativeRejectedHardQuery.flagCell,
      FixedScaleController.header] using hflag
  · refine {
      scale := ⟨hU, hinv, hscratch⟩
      arena := ⟨htop, hB, by simpa using hroom⟩
      config := ?_
      flag := ?_
      cursor := ?_
      dict := ?_
      model := ?_
      tree := ?_
      sound := ?_
      text := ?_
      inverse := ?_
      widths := ?_
      raw := ?_ }
    · intro i hi
      change i < 8 at hi
      interval_cases i <;>
        simp [seed, RangeTree.RAM.NatState.put, NativeEnterRejectedMode.config,
          NativeEnterRejectedMode.pattern, NativeEnterRejectedMode.snapshot,
          NativeEnterRejectedMode.scratch, NativeEnterRejectedMode.width,
          NativeEnterRejectedMode.middle, NativeEnterRejectedMode.descriptor,
          NativeRejectedHardQuery.flagCell, FixedScaleController.header,
          FixedScaleController.directory, NativeFallbackEditFrame.base]
    · simp [seed, RangeTree.RAM.NatState.put, NativeRejectedHardQuery.flagCell,
        FixedScaleController.header]
    · refine ⟨?_, ?_, ?_, ?_⟩
      · simp [seed, RangeTree.RAM.NatState.put, NativeRejectedHardQuery.flagCell,
          FixedScaleController.header]
      · simp [seed, RangeTree.RAM.NatState.put, NativeRejectedHardQuery.flagCell,
          FixedScaleController.header]
      · simpa [seed, RangeTree.RAM.NatState.put, NativeRejectedHardQuery.flagCell,
          FixedScaleController.header] using hlen
      · simpa [seed, RangeTree.RAM.NatState.put, NativeRejectedHardQuery.flagCell,
          FixedScaleController.header] using hhigh
    · simp [seed, RangeTree.RAM.NatState.put, NativeLetterIngress.rootAt,
        NativeLetterIngress.highAt, NativeRejectedHardQuery.flagCell,
        FixedScaleController.header]
    · simp [NumericParsePass.models, OrderedNameTable.valid, OrderedNameTable.count,
        OrderedNameTable.sorted, OrderedNameTable.Names, MeasuredSequence.Sound,
        MeasuredSequence.flatten]
    · constructor
      · simpa [seed, RangeTree.RAM.NatState.put, NativeLetterIngress.rootAt,
          NativeLetterIngress.highAt, FixedScaleController.directory,
          NativeRejectedHardQuery.flagCell, FixedScaleController.header] using hdir
      · simp [NativeLetterIngress.highAt]
    · constructor
      · simp [MeasuredSequence.Sound]
      · simp [SignatureArena.optCount]
    · simp [NumericParsePass.spells, NativeLetterIngress.entries]
    · simp [NativeLetterIngress.inverseAt]
    · simp [NativePatchRelay.widthPlane]
    · constructor
      · simp
      · constructor
        · have hsmall : 1 < R := by omega
          simpa using hsmall
        · simpa using hinvR


end RawSeedProof

open DynApproxIdx.Main
open RangeTree.RAM NativeFirstRawEdit
open FixedScaleController (header directory)
open NativeFallbackWindowCapacity (arena inverse initialTop Room)
open NativeEnterRejectedMode (pattern snapshot scratch width middle descriptor)
private def applyRawStores : List (ℕ × ℕ) → NatState → NatState
  | [], s => s
  | (a,v)::ws, s => applyRawStores ws (s.put a v)

open NativeRejectedHardQuery (flagCell)

private def values (s : ℕ) (entries : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ) :=
  entries.map fun (a,c,b) => (a,c*s^2+b)

private theorem storesRun (R s : ℕ) (hHeader : header+1 < R) (hScale : s < R)
    (entries : List (ℕ × ℕ × ℕ)) (z : NatState) (hs : z.mem (header+1) = s)
    (hEntries : ∀ a c b, (a,c,b) ∈ entries →
      a ≠ header+1 ∧ a < R ∧ 128 ≤ a ∧ c < R ∧ b < R) :
    BEval R (stores entries) z entries.length (applyRawStores (values s entries) z) := by
  induction entries generalizing z with
  | nil => exact Executes.skip z
  | cons p ps ih =>
    obtain ⟨a,c,b⟩ := p
    obtain ⟨ha, haR, haHeap, hc, hb⟩ := hEntries a c b (by simp)
    let t := z.put a (c*s^2+b)
    have heval : (word c b).eval z.mem = c*s^2+b := by
      simp [word, scale, Expr.eval, Op.nat, hs, pow_two]
    have hLoad : scale.small R z.mem := by
      exact ⟨hHeader, Or.inr (by change 128 ≤ header+1; decide), hs ▸ hScale⟩
    have exprSmall : (word c b).small R z.mem := by
      exact ⟨⟨hc, hLoad, hLoad⟩, hb⟩
    have fst : BEval R (.store (.lit a) (word c b)) z 1 t := by
      rw [show t = z.put a ((word c b).eval z.mem) by rw [heval]]
      exact Executes.store haR (Or.inr haHeap) exprSmall
    have ht : t.mem (header+1) = s := by
      simp [t, NatState.put, Function.update_of_ne (Ne.symm ha), hs]
    have tail := ih t ht fun a c b h => hEntries a c b (by simp [h])
    simpa [stores, cmds, values, applyRawStores, t, Nat.add_comm] using Executes.seq fst tail

private theorem applyRawStoresFrame (xs : List (ℕ × ℕ)) (z : NatState) :
    (∀ j, j ∉ xs.map Prod.fst → (applyRawStores xs z).mem j = z.mem j) ∧
    (applyRawStores xs z).input = z.input ∧ (applyRawStores xs z).output = z.output := by
  induction xs generalizing z with
  | nil => simp [applyRawStores]
  | cons p xs ih =>
    obtain ⟨a,b⟩ := p
    have step := ih (z.put a b)
    refine ⟨?_, step.2.1, step.2.2⟩
    intro j hj
    have ⟨hne, away⟩ : j ≠ a ∧ j ∉ xs.map Prod.fst := by simpa using hj
    change (applyRawStores xs (z.put a b)).mem j = z.mem j
    rw [step.1 j away]
    simp [NatState.put, Function.update_of_ne hne]

private theorem seedValueEq (s : ℕ) (z : NatState) (hRoot : z.mem directory = 0) :
    applyRawStores (values s layout) z = NativeFirstRawEdit.seed s z := by
  have p : pattern (arena s) (inverse s) = (71*16384)*s^2 := by
    unfold pattern inverse arena
    ring
  have b : snapshot (arena s) (inverse s) = (72*16384)*s^2 := by
    unfold snapshot inverse arena
    ring
  have t : scratch (arena s) (inverse s) = (73*16384)*s^2 := by
    unfold scratch inverse arena
    ring
  have rootAfterArena : (z.put (header+7) (arena s)).mem directory = 0 := by
    simpa [NatState.put, header, directory] using hRoot
  simp only [NativeFirstRawEdit.seed, NativeGoodEmptyLiveSeed.seed, values, layout,
    List.map_cons, List.map_nil, applyRawStores, p, b, t, rootAfterArena]
  norm_num [header, width, middle, descriptor, inverse, arena, initialTop, ← Nat.mul_assoc]

private theorem layoutConstantsFit {s sc M N : ℕ} (room : Room s sc M N) :
    73*16384+28 < cap sc := by
  have hArena : 16384 ≤ arena s := by
    have hs : 0 < s := lt_of_lt_of_le (by decide : 0 < 2) room.scale
    unfold arena
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos hs)
  have hs : 73 * arena s + 28 < cap sc := by
    calc
      73 * arena s + 28 = scratch (arena s) (inverse s) + 28 := by unfold scratch inverse; ring
      _ < cap sc := room.scratchEnd
  exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left 73 hArena) 28) hs

private theorem layoutEntriesFit {R : ℕ} (hR : 73*16384+28 < R) :
    ∀ a c b, (a,c,b) ∈ layout → a ≠ header+1 ∧ a < R ∧ 128 ≤ a ∧ c < R ∧ b < R := by
  intro a c b h
  simp only [layout, List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h <;>
    obtain ⟨rfl,rfl,rfl⟩ := h <;> unfold header <;> omega

private theorem setupTrace {s R : ℕ} (z : NatState) (hs : z.mem (header+1) = s) (hsFit : s < R)
    (hR : 73*16384+28 < R) (hRoot : z.mem directory = 0) :
    BEval R setup z 12 (NativeFirstRawEdit.seed s z) := by
  have trace : BEval R setup z 12 (applyRawStores (values s layout) z) :=
    storesRun R s (by unfold header; omega) hsFit layout z hs (layoutEntriesFit hR)
  exact Eq.mp (congrArg (fun t : NatState => BEval R setup z 12 t) (seedValueEq s z hRoot)) trace

private theorem testReady {R : ℕ} (z : NatState)
    (hAddr : header+9 < R) (hRoot : z.mem (header+9) < R) :
    (Expr.load (.lit (header+9))).small R z.mem ∧ (1 : Expr).small R z.mem := by
  have hLow : 128 ≤ header+9 := by decide
  have hOne : 1 < R := lt_trans (by decide : 1 < header+9) hAddr
  exact ⟨⟨hAddr, Or.inr hLow, hRoot⟩, hOne⟩

private theorem firstTrace {s R : ℕ} (z : NatState) (hs : z.mem (header+1) = s) (hsFit : s < R)
    (hR : 73*16384+28 < R) (hRoot : z.mem directory = 0) (hDict : z.mem (header+9) = 0) :
    BEval R program z 13 (NativeFirstRawEdit.seed s z) := by
  have hAddr : header+9 < R := by unfold header; omega
  have hSmall : z.mem (header+9) < R := by rw [hDict]; omega
  have hTest : (Expr.load (.lit (header+9))).eval z.mem < (1 : Expr).eval z.mem := by
    change z.mem (header+9) < 1
    exact hDict ▸ Nat.zero_lt_one
  exact Executes.yes (testReady z hAddr hSmall) hTest (setupTrace z hs hsFit hR hRoot)

private theorem firstLive {s sc M N : ℕ} (z : NatState) (room : Room s sc M N)
    (hRoot : z.mem directory = 0) (hLength : z.mem (header+3) = 0) (hFlag : z.mem flagCell = 0) :
    NativeGoodEditIngress.GoodLive (cap sc) (arena s) (inverse s) 3 (initialTop s) none [] none []
      (NativeFirstRawEdit.seed s z) := by
  have hR := layoutConstantsFit room
  have hInv : inverse s+2 < cap sc := by
    have h := room.scratchEnd
    unfold scratch at h
    omega
  exact RawSeedProof.emptyImage (cap sc) (arena s) (inverse s) 3 (initialTop s)
    (z.put (header+7) (arena s)) room.size room.descriptorEnd room.scratchEnd room.cursor
    le_rfl (by have := room.size; omega) (by omega) hInv
    (by simpa [NatState.put, directory, header] using hRoot)
    (by simpa [NatState.put, header] using hLength)
    (by simp [NatState.put])
    (by simpa [NatState.put, flagCell, header] using hFlag)

private theorem firstFrame {s : ℕ} (z : NatState) (hRoot : z.mem directory = 0) :
    (∀ j, j ∉ layout.map Prod.fst → (NativeFirstRawEdit.seed s z).mem j = z.mem j) ∧
    (NativeFirstRawEdit.seed s z).input = z.input ∧ (NativeFirstRawEdit.seed s z).output = z.output := by
  have frame := applyRawStoresFrame (values s layout) z
  have same : NativeFirstRawEdit.seed s z = applyRawStores (values s layout) z :=
    (seedValueEq s z hRoot).symm
  refine ⟨?_, (congrArg NatState.input same).trans frame.2.1,
    (congrArg NatState.output same).trans frame.2.2⟩
  intro j hj
  have away : j ∉ (values s layout).map Prod.fst := by
    simpa [values, List.map_map, Function.comp_def] using hj
  exact (congrArg (fun t : NatState => t.mem j) same).trans (frame.1 j away)

private theorem laterTrace (R : ℕ) (z : NatState) (hAddress : header+9 < R)
    (hLive : 0 < z.mem (header+9)) (hFit : z.mem (header+9) < R) : BEval R program z 1 z := by
  have hTest : (1 : Expr).eval z.mem ≤ (Expr.load (.lit (header+9))).eval z.mem := by
    change 1 ≤ z.mem (header+9)
    omega
  exact Executes.no (testReady z hAddress hFit) hTest (Executes.skip z)

private theorem commandRoom : program.room := by
  norm_num [program, setup, stores, layout, cmds, Cmd.room, word, scale, Expr.need]

private theorem firstEditProof : NativeFirstRawEdit.Spec := by
  refine ⟨?_, laterTrace, commandRoom⟩
  intro s sc M N z room hs hsFit hDict hRoot hLength hFlag
  exact ⟨firstTrace z hs hsFit (layoutConstantsFit room) hRoot hDict,
    firstLive z room hRoot hLength hFlag, firstFrame z hRoot⟩

theorem solution : NativeFirstRawEdit.Spec := firstEditProof
