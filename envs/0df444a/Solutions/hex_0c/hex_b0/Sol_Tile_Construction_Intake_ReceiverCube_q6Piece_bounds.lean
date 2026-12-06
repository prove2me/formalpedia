-- Prove2me | solution 1 for Tile.Construction.Intake.ReceiverCube.q6Piece_bounds
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T10:42:40.06681+00:00
-- url     : https://prove2.me/submissions/144f347d-f097-4865-a178-8bb78d0ac68a

import Definitions.hex_df.hex_56.Def_Tile_Construction_Prefix_ReaderChainMaterial
import Definitions.hex_df.hex_da.Def_Tile_Construction_Prefix_Source
import Definitions.hex_46.hex_8b.Def_Tile_Construction_Native_RegionShallow

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Prefix.ReaderWord
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReaderWord

open Tile.Construction.Prefix.Q6serGen

theorem qrun_append (s : QState) (u v : List Bool) :
    qrun s (u ++ v) = ((qrun s u).1 ++ (qrun (qrun s u).2 v).1, (qrun (qrun s u).2 v).2) := by
  induction u generalizing s with
  | nil => rfl
  | cons b u ih =>
      simp only [List.cons_append, qrun, ih, List.cons_append]

/-- In counter `i`, one digit pair `(β, α)` is written `(β, β)`. -/
theorem pair_table : ∀ i, i < 16 → 1 ≤ i → ∀ β α : Bool,
    qrun (qB i) (bitSym β ++ bitSym α) = (bitSym β ++ bitSym β, qB i) := by
  decide +kernel

theorem pair_step (i : Nat) (hi : 1 ≤ i) (hi' : i ≤ 15) (β α : Bool) :
    qrun (qB i) (bitSym β ++ bitSym α) = (bitSym β ++ bitSym β, qB i) :=
  pair_table i (by omega) hi β α

/-- A separator after counter `i < 15` is copied unmarked and opens counter `i + 1`. -/
theorem sep_table : ∀ i, i < 15 → 1 ≤ i → ∀ m : Bool,
    qrun (qB i) (sepSym m) = (sepSym false, qB (i + 1)) := by
  decide +kernel

theorem sep_step (i : Nat) (hi : 1 ≤ i) (hi' : i < 15) (m : Bool) :
    qrun (qB i) (sepSym m) = (sepSym false, qB (i + 1)) :=
  sep_table i hi' hi m

/-- The first separator (read in the `MARK` state) is copied unmarked. -/
theorem mark_step : ∀ m : Bool, qrun qMark (sepSym m) = (sepSym false, qB 1) := by
  decide +kernel

/-- The unmarked separator after counter `15` closes the block. -/
theorem last_step : qrun (qB 15) (sepSym false) = (sepSym false, qBody) := by
  decide +kernel

/-- **One counter is restored**: from the state of counter `i`, any list of
digit pairs is written with every working digit equal to its pristine digit,
and the driver stays in counter `i`. -/
theorem counter_restore (i : Nat) (hi : 1 ≤ i) (hi' : i ≤ 15) :
    ∀ c : List (Bool × Bool), qrun (qB i) (pairsIn c) = (pairsOut c, qB i) := by
  intro c
  induction c with
  | nil => rfl
  | cons p c ih =>
      have hin : pairsIn (p :: c) = (bitSym p.1 ++ bitSym p.2) ++ pairsIn c := by
        simp [pairsIn]
      have hout : pairsOut (p :: c) = (bitSym p.1 ++ bitSym p.1) ++ pairsOut c := by
        simp [pairsOut]
      rw [hin, hout, qrun_append, pair_step i hi hi' p.1 p.2]
      simp only [ih]

/-- Counters `i+1 .. i+k` (each a marked or unmarked separator and a counter),
read from the state of counter `i`, are written restored and unmarked. -/
theorem fields_restore :
    ∀ (fs : List (Bool × List (Bool × Bool))) (i : Nat), 1 ≤ i → i + fs.length ≤ 15 →
      qrun (qB i) (fieldsIn fs) = (fieldsOut fs, qB (i + fs.length)) := by
  intro fs
  induction fs with
  | nil => intro i _ _; rfl
  | cons f fs ih =>
      intro i hi hlen
      simp only [List.length_cons] at hlen
      have hin : fieldsIn (f :: fs) = sepSym f.1 ++ (pairsIn f.2 ++ fieldsIn fs) := by
        simp [fieldsIn]
      have hout : fieldsOut (f :: fs) = sepSym false ++ (pairsOut f.2 ++ fieldsOut fs) := by
        simp [fieldsOut]
      rw [hin, hout, qrun_append, sep_step i hi (by omega) f.1]
      simp only
      rw [qrun_append, counter_restore (i + 1) (by omega) (by omega) f.2]
      simp only
      rw [ih (i + 1) (by omega) (by omega)]
      simp only [List.length_cons]
      refine Prod.ext rfl ?_
      simp only
      congr 1
      omega

/-- **The counter block is restored (`a := b`, marks cleared).**  For every
first counter `c₁` with separator mark `m`, and every fourteen further counters
`fs` (each with its own separator mark), the Q6SER driver entering the block in
the `MARK` state writes the block with every separator unmarked and every
working digit equal to its pristine digit, and leaves it in the `BODY` state.
Widths and digits are arbitrary. -/
theorem counterBlock_restore (m : Bool) (c : List (Bool × Bool))
    (fs : List (Bool × List (Bool × Bool))) (hfs : fs.length = 14) :
    qrun qMark (sepSym m ++ pairsIn c ++ fieldsIn fs ++ sepSym false) =
      (sepSym false ++ pairsOut c ++ fieldsOut fs ++ sepSym false, qBody) := by
  rw [qrun_append, qrun_append, qrun_append, mark_step m]
  simp only
  rw [counter_restore 1 le_rfl (by omega) c]
  simp only
  rw [fields_restore fs 1 le_rfl (by omega), hfs]
  simp only
  rw [last_step]

end Tile.Construction.Prefix.ReaderWord



end

-- source: Tile.Construction.Prefix.ReaderTriggerWord
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReaderTriggerWord

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.ReaderWord

/-- State-only form of `qrun_append`, used to compose symbol and block facts
without imposing any claim about the driver's rewritten output. -/
theorem qrun_append_state (s : QState) (u v : List Bool) :
    (qrun s (u ++ v)).2 = (qrun (qrun s u).2 v).2 := by
  simp only [qrun_append]

/-- The header reaches MARK for either choice of each direction bit. -/
theorem header_state : ∀ d0 d1 : Bool, (qrun qInitial (header d0 d1)).2 = qMark := by
  decide +kernel

/-- Every allowed BODY symbol returns to BODY.  The cases are finite checks
against the emitted Q6SER transition table. -/
theorem bodySymbol_state (s : BodySymbol) :
    (qrun qBody (bodySymbolBits s)).2 = qBody := by
  cases s with
  | boundary mark dagger => cases mark <;> cases dagger <;> decide +kernel
  | segment bit => cases bit <;> decide +kernel
  | direction bit => cases bit <;> decide +kernel
  | flag a b c d => cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

/-- Reading the tail-opening unmarked separator leaves BODY for the probe
digit state; its third input bit is the station used by the trigger theorem. -/
theorem body_separator_state :
    (qrun qBody (sepSym false)).2 = QState.q_P_15_0_p := by
  decide +kernel

/-- A single probe digit preserves the probe digit state, for either bit. -/
theorem probe_bit_state : ∀ b : Bool,
    (qrun QState.q_P_15_0_p (bitSym b)).2 = QState.q_P_15_0_p := by
  decide +kernel

/-- The separator closing the probe digits moves to the end-symbol state. -/
theorem probe_separator_state :
    (qrun QState.q_P_15_0_p (sepSym false)).2 = QState.q_E_15_0_p := by
  decide +kernel

/-- The end symbol reaches the emitted driver's DONE state. -/
theorem end_state :
    (qrun QState.q_E_15_0_p endSym).2 = QState.q_DONE_15_0_p := by
  decide +kernel

/-- Arbitrary finite BODY lists preserve BODY, by concatenating the
single-symbol state facts. -/
theorem bodyBits_state (body : List BodySymbol) :
    (qrun qBody (bodyBits body)).2 = qBody := by
  induction body with
  | nil => rfl
  | cons s body ih =>
      change (qrun qBody (bodySymbolBits s ++ bodyBits body)).2 = qBody
      rw [qrun_append_state, bodySymbol_state, ih]

/-- The fifteen-counter block reaches BODY, inheriting arbitrary widths,
marks and digit values from the existing restoration theorem. -/
theorem counterBlock_state (m : Bool) (c : List (Bool × Bool))
    (fs : List (Bool × List (Bool × Bool))) (hfs : fs.length = 14) :
    (qrun qMark (counterBlock m c fs)).2 = qBody := by
  exact congrArg Prod.snd (counterBlock_restore m c fs hfs)

/-- Every delivered prefix reaches BODY immediately before its tail-opening
separator.  Exactly fifteen counters are required; their widths and contents,
the two direction bits and all BODY symbols are arbitrary. -/
theorem prefix_state (d0 d1 m : Bool) (c : List (Bool × Bool))
    (fs : List (Bool × List (Bool × Bool))) (hfs : fs.length = 14)
    (body : List BodySymbol) :
    (qrun qInitial (wordPrefix d0 d1 m c fs body)).2 = qBody := by
  unfold wordPrefix
  rw [qrun_append_state, qrun_append_state, header_state,
    counterBlock_state m c fs hfs, bodyBits_state]

/-- Arbitrary probe digit lists preserve the probe digit state. -/
theorem probeBits_state (ds : List Bool) :
    (qrun QState.q_P_15_0_p (probeBits ds)).2 = QState.q_P_15_0_p := by
  induction ds with
  | nil => rfl
  | cons b ds ih =>
      change (qrun QState.q_P_15_0_p (bitSym b ++ probeBits ds)).2 = QState.q_P_15_0_p
      rw [qrun_append_state, probe_bit_state, ih]

/-- Probe digits followed by their separator and end symbol reach DONE. -/
theorem probeTail_state (ds : List Bool) :
    (qrun QState.q_P_15_0_p (probeTail ds)).2 = QState.q_DONE_15_0_p := by
  unfold probeTail
  rw [qrun_append_state, qrun_append_state, probeBits_state,
    probe_separator_state, end_state]

/-- Split the delivered input immediately before its tail-opening separator.
This associates the row producer's leading-bit format with the prefix theorem. -/
theorem deliveredWord_split (d0 d1 m : Bool) (c : List (Bool × Bool))
    (fs : List (Bool × List (Bool × Bool))) (body : List BodySymbol)
    (ds : List Bool) :
    deliveredWord d0 d1 m c fs body ds =
      wordPrefix d0 d1 m c fs body ++ sepSym false ++ probeTail ds := by
  simp [deliveredWord, deliveredTail, wordPrefix, header, List.append_assoc]

/-- Every delivered word in the stated grammar completes the real Q6SER
driver.  This supplies the row-completion premise to the physical producer
without restricting any counter width, digit value, BODY list or probe list. -/
theorem deliveredWord_done (d0 d1 m : Bool) (c : List (Bool × Bool))
    (fs : List (Bool × List (Bool × Bool))) (hfs : fs.length = 14)
    (body : List BodySymbol) (ds : List Bool) :
    qdone (qrun qInitial (deliveredWord d0 d1 m c fs body ds)).2 = true := by
  rw [deliveredWord_split, qrun_append_state, qrun_append_state,
    prefix_state d0 d1 m c fs hfs body, body_separator_state, probeTail_state]
  rfl

end Tile.Construction.Prefix.ReaderTriggerWord



end

-- source: Tile.Construction.Prefix.SourceStateClass
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StationTemplateAgreement

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.Transition

theorem sourceState_stationClass (q : QState) (b : Bool) :
    stationClass (sourceState q) b = qcls q b := by
  cases q <;> cases b <;> rfl

theorem symbolStep_written (words : Finset Word) (options : List Word)
    (p : Prefix words) (b : Bool) (output : Word → Word)
    (cont : Prefix words → State) (finish : Word → State) :
    (symbolStep words options p b output cont finish).1 =
      match (options.filter fun w => p.1 ++ [b] <+: w).head? with
      | none => b
      | some w => (output w).getD p.1.length b := by
  unfold symbolStep
  cases h : (options.filter fun w => p.1 ++ [b] <+: w).head? with
  | none => simp [h]
  | some w => simp [h]; split_ifs <;> rfl

theorem step_body_written (p : Prefix bodyWords) (b : Bool) :
    (step (.body p) b).1 =
      match (bodyOptions.filter fun w => p.1 ++ [b] <+: w).head? with
      | none => b
      | some w => (bodyOutput w).getD p.1.length b := by
  exact symbolStep_written bodyWords bodyOptions p b bodyOutput State.body
    (fun w => if w == separatorWord false then .probe emptyProbe else .body emptyBody)

theorem step_written_eq (s : State) (b : Bool) :
    (step s b).1 = sourceWritten s b := by
  cases s with
  | head => cases b <;> rfl
  | bad => cases b <;> rfl
  | done => cases b <;> rfl
  | d0 p => exact symbolStep_written directionWords directionOptions p b id _ _
  | d1 p => exact symbolStep_written directionWords directionOptions p b id _ _
  | mark p => exact (symbolStep_written separatorWords separatorOptions p b
      (fun _ => separatorWord false) _ _)
  | a i saved p => exact (symbolStep_written bitWords bitOptions p b
      (fun _ => bitWord saved) _ _)
  | b i p => exact (symbolStep_written (counterWords i) (counterOptions i) p b
      (fun w => if isBit w then w else separatorWord false) _ _)
  | body p => exact step_body_written p b
  | probe p => exact (symbolStep_written bitOrZeroSeparator
      bitOrZeroSeparatorOptions p b id _ _)
  | ending p => exact symbolStep_written endWords [endWord] p b id _ _

theorem sourceState_writtenBit (q : QState) (b : Bool) :
    (step (sourceState q) b).1 = (qdelta q b).1 := by
  rw [step_written_eq]
  cases q <;> cases b <;> decide +kernel

end Tile.Construction.Prefix.StationTemplateAgreement



end

-- source: Tile.Construction.Passes.Driver
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Driver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace Driver

variable (D : Driver d Label)

set_option linter.unusedSectionVars false

@[simp] theorem stations_nil (s : D.State) : D.stations s [] = [] := rfl

@[simp] theorem stations_cons (s : D.State) (b : Bool) (w : List Bool) :
    D.stations s (b :: w) = (s, b, w) :: D.stations (D.step s b) w := rfl

theorem stations_length_lt (s : D.State) (w : List Bool) :
    ∀ t ∈ D.stations s w, t.2.2.length < w.length := by
  induction w generalizing s with
  | nil => simp
  | cons b w ih =>
      intro t ht
      rw [stations_cons, List.mem_cons] at ht
      rcases ht with rfl | ht
      · simp
      · have := ih (D.step s b) t ht
        simp only [List.length_cons]
        omega

end Driver

end Tile.Construction.Passes.Driver



end

-- source: Tile.Construction.Passes.Lift.StationGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.SemanticGeometry

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Store Tile.Construction.Prefix.NativeReturn

open Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Tail Tile.Construction.Prefix.Guide Tile.Construction.Prefix.Backwrite

open Tile.Construction.Prefix.Station

/-- A station's cells are the reader prefix of its read bit followed by its suffix. -/
theorem positions_eq (b w tail trigger : Bool) :
    positions b w tail trigger = Tile.Checker.ReaderStock.readerPrefix b ++
        suffix b w tail trigger := by
  cases b <;>
  first
  | (simp only [positions, suffix, Tile.Checker.ReaderStock.readerPrefix, readerPos, branchY,
      List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_assoc,
      Bool.false_eq_true, ↓reduceIte]; done)
  | rfl
  | (simp [positions, suffix, Tile.Checker.ReaderStock.readerPrefix, readerPos, branchY]; done)

theorem rawStore_positions (s : State) (b : Bool) :
    (rawStorePiece true s b).map Prod.fst = rawStore b (step s b).1 := by
  simp [rawStorePiece, rawStore, oddTerminal, storeX, List.map_append,
    List.map_map, Function.comp_def]

theorem store_positions (s : State) (b : Bool) :
    (shiftedStorePiece true s b).map Prod.fst = store b (step s b).1 := by
  rw [store, ← rawStore_positions s b]
  simp only [shiftedStorePiece, List.map_flatMap, List.flatMap_map]
  congr 1
  funext m
  simp only [storeX, Bool.true_eq, ↓reduceIte]
  split_ifs <;> simp only [List.map_cons, List.map_nil, storeBridge, storeX,
    Bool.true_eq, ↓reduceIte]

theorem return_positions (s : State) (b : Bool) :
    (shiftedReturnPiece true s b).map Prod.fst = returning (step s b).1 := by
  simp only [shiftedReturnPiece, returning, List.map_flatMap]
  congr 1
  funext i
  split_ifs <;> simp only [List.map_cons, List.map_nil, returnBridge,
    Bool.true_eq, ↓reduceIte]

/-- Exact source erasure, including the inserted north-shift bridges and
the full BACKWRITE order. There is no geometric or stock premise. -/
theorem station_positions (s : State) (b : Bool) :
    (stationPiece true s b).map Prod.fst =
      positions b (step s b).1 (hasTail s) (isTrigger s b) := by
  cases ht : hasTail s <;> cases hi : isTrigger s b <;>
    simp only [stationPiece, nativePiece, ht, hi, Bool.false_eq_true,
      Bool.true_eq, ↓reduceIte, List.map_append, List.map_map, Function.comp_def,
      List.map_cons, List.map_nil, List.append_nil, positions,
      store_positions, return_positions, readerPiece, doublePiece,
      markerPiece, backwritePiece, patchedGuidePiece, guidePiece,
      shiftedLoTail, oddLoTail, double, marker, backwrite, guide,
      List.map_map, Function.comp_def, List.map_cons, List.map_nil,
      Bool.true_eq, ↓reduceIte]

end Tile.Construction.Passes.Lift.SemanticGeometry



end

-- source: Tile.Construction.Passes.Lift.SemanticGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.SemanticGeometry

open Tile.Geometry

/-- Source ordinary station geometry, for all read/write pairs. -/
theorem ordinary_geometry (b w : Bool) :
    positions b w false false = Tile.Construction.Prefix.Q6serGen.qgeom
      (if b then if w then 1 else 2 else if w then 3 else 0) := by
  cases b <;> cases w <;> first | exact positions_eq _ _ _ _ | (rw [positions_eq]; rfl)

/-- Copying tail station geometry includes the double store and marker. -/
theorem tail_geometry (b : Bool) :
    positions b b true false = Tile.Construction.Prefix.Q6serGen.qgeom (if b then 6 else 5) := by
  cases b <;> first | exact positions_eq _ _ _ _ | (rw [positions_eq]; rfl)

/-- The single trigger geometry inserts the source BACKWRITE polyline. -/
theorem trigger_geometry :
    positions false false false true = Tile.Construction.Prefix.Q6serGen.qgeom 4 := by
  first | exact positions_eq _ _ _ _ | (rw [positions_eq]; rfl)

end Tile.Construction.Passes.Lift.SemanticGeometry



end

-- source: Tile.Construction.Prefix.StationTemplateAgreement
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StationTemplateAgreement

noncomputable section

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.ReaderSchedule

open Tile.Construction.Prefix.Transition

theorem qgeoOf_eq_geometryClass (q : QState) (b : Bool) :
    qgeoOf q b = geometryClass q b := by
  cases q <;> cases b <;> rfl

end

end Tile.Construction.Prefix.StationTemplateAgreement



end

-- source: Tile.Construction.Prefix.StationHandoffTransition
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StationHandoffTransition

open Q6serGen Tile.Construction.Prefix.Transition

/-- The typed source adapter commutes with the next-state component of the
numeric generator. The kernel checks each finite control branch once, over the constructor
indices of the generated states (`QState.ofNat`, `QState.ofNat_ctorIdx`); the elaborator never
reduces a branch. -/
theorem sourceState_next (q : QState) (b : Bool) :
    (step (sourceState q) b).2 = sourceState (qdelta q b).2 := by
  have key : ∀ n, n < 447 → ∀ b : Bool,
      (step (sourceState (QState.ofNat n)) b).2 = sourceState (qdelta (QState.ofNat n) b).2 := by
    decide +kernel
  have hlt : q.ctorIdx < 447 := by cases q <;> decide
  have h := key q.ctorIdx hlt b
  rw [QState.ofNat_ctorIdx] at h
  exact h

end Tile.Construction.Prefix.StationHandoffTransition



end

-- source: Tile.Construction.Prefix.ReaderTriggerRead
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReaderTriggerRead

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.PrefixReader Tile.Construction.Prefix.ReaderWord

open Tile.Construction.Prefix.ReaderTriggerWord Tile.Construction.Prefix.ReaderBackwriteProducer

/-- A station reached after reading a prefix is also a station of the complete
word, with exactly the same remaining suffix. Induction advances the entry state
through the prefix using the actual Q6SER transition table. -/
theorem station_after_prefix (pre rest : List Bool) (s : QState)
    (t : QState × Bool × List Bool)
    (ht : t ∈ q6serDriver.stations (qrun s pre).2 rest) :
    t ∈ q6serDriver.stations s (pre ++ rest) := by
  induction pre generalizing s with
  | nil => exact ht
  | cons b pre ih =>
      exact List.mem_cons_of_mem _ (ih (qdelta s b).2 ht)

/-- The third bit of an unmarked separator read in BODY is the trigger bit.
The suffix is the separator's remaining `100`, followed by the untouched tail. -/
theorem tail_separator_trigger (rest : List Bool) :
    ((.q_BODY_15_0_p00 : QState), false, [true, false, false] ++ rest) ∈
      q6serDriver.stations qBody (sepSym false ++ rest) := by
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

/-- Every delivered word in the ABI reads the BACKWRITE trigger, with the
explicit suffix `triggerSuffix ds`. The only shape constraint is that the first
counter is followed by fourteen further counters; widths and digits are free. -/
theorem delivered_trigger_read (d0 d1 m : Bool) (c : List (Bool × Bool))
    (fs : List (Bool × List (Bool × Bool))) (hfs : fs.length = 14)
    (body : List BodySymbol) (ds : List Bool) :
    ((.q_BODY_15_0_p00 : QState), false, triggerSuffix ds) ∈
      q6serDriver.stations qInitial (deliveredWord d0 d1 m c fs body ds) := by
  rw [deliveredWord_split, List.append_assoc]
  apply station_after_prefix
  rw [prefix_state d0 d1 m c fs hfs body]
  exact tail_separator_trigger (probeTail ds)

end Tile.Construction.Prefix.ReaderTriggerRead



end

-- source: Tile.Construction.Prefix.ReaderChainMaterial
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReaderChainMaterial

noncomputable section

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.PrefixReader (q6serDriver localMoves localMoves_fst order_parts)

open Tile.Construction.Chain.Chain

open Tile.Construction.Prefix.ReaderWord (qrun bitSym sepSym)

open Tile.Construction.Prefix.ReaderTriggerWord

open Tile.Construction.Prefix.ReaderTriggerRead (delivered_trigger_read)

open Tile.Construction.Prefix.ReaderBackwriteProducer (backwriteCell)

open Tile.Construction.Prefix.ReaderRetFrame

open Tile.Construction.Probe.RowFrame (rowOffset rowDriver rowParity)

open Tile.Construction.Probe.Word (probeWord rowWord)

open Tile.Construction.Probe.RowReset (posCell pgCells)

section Stations

variable {d : ℕ} {L : Type*} [DecidableEq L] (D : Driver d L)

/-- Two stations of a row with the same unread length are equal. -/
theorem stations_unique (s : D.State) (w : List Bool) (t t' : D.State × Bool × List Bool)
    (ht : t ∈ D.stations s w) (ht' : t' ∈ D.stations s w)
    (hlen : t.2.2.length = t'.2.2.length) : t = t' := by
  induction w generalizing s with
  | nil => simp at ht
  | cons b w ih =>
      rw [Tile.Construction.Passes.Driver.Driver.stations_cons, List.mem_cons] at ht ht'
      rcases ht with rfl | ht <;> rcases ht' with rfl | ht'
      · rfl
      · have := D.stations_length_lt _ _ _ ht'
        simp only at hlen
        omega
      · have := D.stations_length_lt _ _ _ ht
        simp only at hlen
        omega
      · exact ih _ ht ht'

/-- A station with a shorter unread suffix is read after `t`. -/
theorem stations_later (s : D.State) (w : List Bool) (t t' : D.State × Bool × List Bool)
    (ht : t ∈ D.stations s w) (ht' : t' ∈ D.stations s w)
    (hlt : t'.2.2.length < t.2.2.length) : t' ∈ D.stations (D.step t.1 t.2.1) t.2.2 := by
  induction w generalizing s with
  | nil => simp at ht
  | cons b w ih =>
      rw [Tile.Construction.Passes.Driver.Driver.stations_cons, List.mem_cons] at ht ht'
      rcases ht with rfl | ht
      · rcases ht' with rfl | ht'
        · simp at hlt
        · exact ht'
      · rcases ht' with rfl | ht'
        · have := D.stations_length_lt _ _ _ ht
          simp only at hlt
          omega
        · exact ih _ ht ht'

end Stations

theorem qtailB_all (s : QState) : ∀ b, qtailB s b = true := by
  cases s <;> intro b <;> cases b <;> decide

theorem qtail_fact (s : QState) (b : Bool) (hp : qpost s = true) (hbad : s ≠ .q_BAD) :
    qcls s b = 1 ∧ (qdelta s b).1 = b ∧ qgeoOf s b = if b then 6 else 5 := by
  have h := qtailB_all s b
  simp only [qtailB, hp, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at h
  rcases h with h | h
  · exact absurd h hbad
  · exact ⟨h.1.1, h.1.2, h.2⟩

set_option backward.isDefEq.respectTransparency false in
/-- `qpost` persists along a row. -/
theorem qpost_stations (s : QState) (w : List Bool) (t : q6serDriver.State × Bool × List Bool)
    (hs : qpost s = true) (ht : t ∈ q6serDriver.stations s w) : qpost t.1 = true := by
  induction w generalizing s with
  | nil => simp at ht
  | cons b w ih =>
      rw [Tile.Construction.Passes.Driver.Driver.stations_cons, List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact hs
      · exact ih (qdelta s b).2 ((order_parts s b).1 hs) ht

set_option backward.isDefEq.respectTransparency false in
/-- The final state of a row is the final state of the run from any station. -/
theorem qrun_station (s : QState) (w : List Bool) (t : q6serDriver.State × Bool × List Bool)
    (ht : t ∈ q6serDriver.stations s w) :
    (qrun s w).2 = (qrun t.1 (t.2.1 :: t.2.2)).2 := by
  induction w generalizing s with
  | nil => simp at ht
  | cons b w ih =>
      rw [Tile.Construction.Passes.Driver.Driver.stations_cons, List.mem_cons] at ht
      rcases ht with rfl | ht
      · rfl
      · exact ih (qdelta s b).2 ht

/-- `BAD` is absorbing. -/
theorem qrun_bad (w : List Bool) : (qrun .q_BAD w).2 = .q_BAD := by
  induction w with
  | nil => rfl
  | cons b w ih =>
      change (qrun (qdelta .q_BAD b).2 w).2 = _
      cases b <;> exact ih

/-- A row whose run ends in a `DONE` state never enters `BAD`. -/
theorem stations_not_bad (s : QState) (w : List Bool) (t : q6serDriver.State × Bool × List Bool)
    (hdone : qdone (qrun s w).2 = true) (ht : t ∈ q6serDriver.stations s w) :
    t.1 ≠ QState.q_BAD := by
  intro hbad
  rw [qrun_station s w t ht, hbad, qrun_bad] at hdone
  exact absurd hdone (by decide)

section Delivered

variable (d0 d1 mark : Bool) (c : List (Bool × Bool))
  (fs : List (Bool × List (Bool × Bool))) (body : List BodySymbol) (ds : List Bool)

/-- **Station classification.** On the delivered grammar, the station with
the trigger suffix is the trigger; every earlier station is ordinary (class
0); every later station is a copying tail station in a non-`BAD` state. -/
theorem station_class (hfs : fs.length = 14) (t : q6serDriver.State × Bool × List Bool)
    (ht : t ∈ q6serDriver.stations qInitial (deliveredWord d0 d1 mark c fs body ds)) :
    (t.2.2.length = (triggerSuffix ds).length → t = trig ds) ∧
    (t.2.2.length < (triggerSuffix ds).length →
      qpost t.1 = true ∧ t.1 ≠ QState.q_BAD) ∧
    ((triggerSuffix ds).length < t.2.2.length → qcls t.1 t.2.1 = 0) := by
  have htr := delivered_trigger_read d0 d1 mark c fs hfs body ds
  refine ⟨fun h => stations_unique q6serDriver _ _ t _ ht htr h, ?_, ?_⟩
  · intro hlt
    have hlater := stations_later q6serDriver _ _ _ t htr ht hlt
    have hpost : qpost (qdelta .q_BODY_15_0_p00 false).2 = true := by decide
    refine ⟨qpost_stations _ _ t hpost hlater, ?_⟩
    exact stations_not_bad _ _ t (deliveredWord_done d0 d1 mark c fs hfs body ds) ht
  · intro hlt
    by_contra hcls
    have hlater := stations_later q6serDriver _ _ t _ ht htr hlt
    have hp := qpost_stations _ _ _ ((order_parts t.1 t.2.1).2.1 hcls) hlater
    change qpost QState.q_BODY_15_0_p00 = true at hp
    exact absurd hp (by decide)

end Delivered

section Coverage

variable (S : System 3 Label) (C M : ℕ) (d0 d1 mark : Bool) (c : List (Bool × Bool))
  (fs : List (Bool × List (Bool × Bool))) (body : List BodySymbol) (ds : List Bool)

end Coverage

end

end Tile.Construction.Prefix.ReaderChainMaterial



end

-- source: Tile.Construction.Model.ServiceSeam
section

set_option autoImplicit false

namespace Tile.Construction.Model.ServiceSeam

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Driver

open Tile.Construction.Passes.Tdn.TDNPieceGenerated

open Tile.Construction.Passes.Tdn.KTables

open Tile.Construction.Passes.Tdn.KPass

open Tile.Construction.Passes.Tdn.KSep

open Tile.Construction.Passes.Tdn.Chain

open Tile.Construction.Chain.Chain (cp)

open Tile.Construction.Probe.RowReset (posCell)

open Tile.Construction.Model.ServiceInstallLayout

open Tile.ATAM.R5Service (Edge)

/-- **Odd Q6SER**: a station's geometry is one of the seven and reads its bit. -/
theorem geo_odd (s : Tile.Construction.Prefix.Q6serGen.QState) : ∀ b,
    Tile.Construction.Prefix.Q6serGen.qgeoOf s b < 7 ∧
        geoBit (Tile.Construction.Prefix.Q6serGen.qgeoOf s b) = b := by
  cases s <;> intro b <;> cases b <;> decide

end Tile.Construction.Model.ServiceSeam



end

-- source: Tile.Construction.Native.RegionShallow
section

set_option autoImplicit false

namespace Tile.Construction.Native.RegionShallow

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.ATAM.R5Service (Macro Side Edge Tile3 SpatialOwner Model)

open Tile.Construction.Model.ServiceInstallLayout (destination)

open Tile.Construction.Passes.Tdn.KSep (Kind kinds kCells slotOK)

open Tile.Construction.Passes.Tdn.KPass (cAt consumerBase slot)

open Tile.Construction.Model.ServiceSeam (recvCell recvCell_injective guardCells qGeo geo_odd isGuard)

open Tile.Construction.Prefix.Q6serGen (CKind chainTmpl)

section Boxes

open Tile.Construction.Probe.Word (val probeWord rowWord)

theorem qGeoBoxOK_true : qGeoBoxOK = true := by decide +kernel

end Boxes

end Tile.Construction.Native.RegionShallow



end

-- source: Tile.Construction.Passes.Lift.SemanticDeliveredGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.SemanticDeliveredGeometry

noncomputable section

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Q6serGen Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.StationTemplateAgreement

open Tile.Construction.Passes.Lift.SemanticGeometry

open Tile.Construction.Prefix.ReaderTriggerWord Tile.Construction.Prefix.ReaderChainMaterial

open Tile.Construction.Prefix.PrefixReader (q6serDriver)

theorem controls_zero (q : QState) (b : Bool) (hc : qcls q b = 0) :
    hasTail (sourceState q) = false ∧ isTrigger (sourceState q) b = false := by
  have h := (sourceState_stationClass q b).trans hc
  cases ht : hasTail (sourceState q) <;>
    cases hi : isTrigger (sourceState q) b <;>
    simp [stationClass, ht, hi] at h ⊢

theorem controls_one (q : QState) (b : Bool) (hc : qcls q b = 1) :
    hasTail (sourceState q) = true ∧ isTrigger (sourceState q) b = false := by
  have h := (sourceState_stationClass q b).trans hc
  cases ht : hasTail (sourceState q) <;>
    cases hi : isTrigger (sourceState q) b <;>
    simp [stationClass, ht, hi] at h ⊢

theorem ordinary_positions (q : QState) (b : Bool) (hc : qcls q b = 0) :
    (stationPiece true (sourceState q) b).map Prod.fst = qgeom (qgeoOf q b) := by
  obtain ⟨ht, hi⟩ := controls_zero q b hc
  rw [station_positions, ht, hi, sourceState_writtenBit, ordinary_geometry,
    qgeoOf_eq_geometryClass]
  simp only [geometryClass, hc, OfNat.zero_ne_ofNat, Nat.zero_ne_one, ↓reduceIte]

theorem tail_positions (q : QState) (b : Bool)
    (hp : qpost q = true) (hb : q ≠ .q_BAD) :
    (stationPiece true (sourceState q) b).map Prod.fst = qgeom (qgeoOf q b) := by
  obtain ⟨hc, hw, hg⟩ := qtail_fact q b hp hb
  obtain ⟨ht, hi⟩ := controls_one q b hc
  rw [station_positions, ht, hi, sourceState_writtenBit, hw, tail_geometry, hg]

/-- Every station visited on a delivered word has exactly the old ordered
coordinate list. The proof uses the word grammar and seven source geometric
templates; it does not inspect generated tile IDs or decoded String faces. -/
theorem delivered_station_positions
    (d0 d1 mark : Bool) (c : List (Bool × Bool))
    (fs : List (Bool × List (Bool × Bool))) (body : List BodySymbol)
    (ds : List Bool) (hfs : fs.length = 14)
    (t : q6serDriver.State × Bool × List Bool)
    (ht : t ∈ q6serDriver.stations qInitial
      (deliveredWord d0 d1 mark c fs body ds)) :
    (stationPiece true (sourceState t.1) t.2.1).map Prod.fst =
      qgeom (qgeoOf t.1 t.2.1) := by
  obtain ⟨heq, hlt, hgt⟩ := station_class d0 d1 mark c fs body ds hfs t ht
  rcases lt_trichotomy t.2.2.length (triggerSuffix ds).length with h | h | h
  · obtain ⟨hp, hb⟩ := hlt h
    exact tail_positions t.1 t.2.1 hp hb
  · rw [heq h, station_positions]
    have ht0 : hasTail (sourceState .q_BODY_15_0_p00) = false := by decide +kernel
    have hi0 : isTrigger (sourceState .q_BODY_15_0_p00) false = true := by decide +kernel
    rw [sourceState_writtenBit, ht0, hi0]
    change positions false false false true = qgeom 4
    exact trigger_geometry
  · exact ordinary_positions t.1 t.2.1 (hgt h)

end

end Tile.Construction.Passes.Lift.SemanticDeliveredGeometry



end

-- source: Tile.Construction.Intake.ReceiverCube
section

set_option autoImplicit false

namespace Tile.Construction.Intake.ReceiverCube

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

section Ret

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.RetNativeJ

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

open Tile.Construction.Model.ServiceInstallLayout (incoming opp gX gY rotSide)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Chain.RetentionCommit (at_)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

end Ret

section Q6

open Tile.Construction.Prefix.Q6serGen (QState qdelta qInitial qgeom qgeoOf sourceState)

/-- The typed Q6 run tracks the generated Q6SER state through `sourceState`
(`Tile.Construction.Prefix.StationHandoffTransition.sourceState_next`, one step at a time). -/
theorem q6Run_sourceState : ∀ (q : QState) (w : List Bool),
    (q6Run (sourceState q) w).2 = sourceState (w.foldl (fun s b => (qdelta s b).2) q)
  | _, [] => rfl
  | q, b :: w => by
    show (q6Run (Tile.Construction.Prefix.Transition.step (sourceState q) b).2 w).2 = _
    rw [Tile.Construction.Prefix.StationHandoffTransition.sourceState_next]
    exact q6Run_sourceState _ w

theorem sourceState_qInitial : sourceState qInitial = Tile.Construction.Prefix.State.State.head :=
    rfl

/-- Column `j` of a word is a station of the driver, with the state reached
after the first `j` bits. -/
theorem mem_stations_get {L : Type} (D : Tile.Construction.Passes.Driver.Driver 3 L) :
    ∀ (s : D.State) (w : List Bool) (j : ℕ) (h : j < w.length),
      (List.foldl D.step s (w.take j), w.get ⟨j,h⟩, w.drop (j+1)) ∈ D.stations s w
  | _, [], _, h => absurd h (Nat.not_lt_zero _)
  | s, b :: w, 0, _ => by
    show _ ∈ (s, b, w) :: D.stations (D.step s b) w
    exact List.mem_cons_self
  | s, b :: w, j+1, h => by
    show _ ∈ (s, b, w) :: D.stations (D.step s b) w
    exact List.mem_cons_of_mem _ (mem_stations_get D (D.step s b) w j (by simpa using h))

/-- Every cell of a typed odd Q6 station piece on a delivered word lies in the
box `[-98,31]×[-1,25]×[-18,7]`: its coordinate list is the generated geometry
(`delivered_station_positions`), which `qGeoBoxOK_true` bounds. -/
theorem q6Piece_bounds_proof {d0 d1 mark : Bool} {c : List (Bool × Bool)}
    {fs : List (Bool × List (Bool × Bool))}
        {body : List Tile.Construction.Prefix.ReaderTriggerWord.BodySymbol}
    {ds : List Bool} (word : List Bool)
    (hword : word = Tile.Construction.Prefix.ReaderTriggerWord.deliveredWord d0 d1 mark c fs body
        ds)
    (hfs : fs.length = 14) (j : ℕ) (hj : j < word.length)
    {m : Position 3 × TileType 3 (GluePort String)}
    (hm : m ∈ q6SourcePiece true (q6StateBefore word j) (word.get ⟨j,hj⟩)) :
    (-98 ≤ m.1 0 ∧ m.1 0 ≤ 31) ∧ (-1 ≤ m.1 1 ∧ m.1 1 ≤ 25) ∧ (-18 ≤ m.1 2 ∧ m.1 2 ≤ 7) := by
  subst hword
  have hst := mem_stations_get Tile.Construction.Prefix.PrefixReader.q6serDriver qInitial _ j hj
  have hpos := Tile.Construction.Passes.Lift.SemanticDeliveredGeometry.delivered_station_positions
    d0 d1 mark c fs body ds hfs _ hst
  dsimp only at hpos
  have hstate : q6StateBefore (Tile.Construction.Prefix.ReaderTriggerWord.deliveredWord d0 d1 mark c
      fs body ds) j =
      sourceState (List.foldl Tile.Construction.Prefix.PrefixReader.q6serDriver.step qInitial
        ((Tile.Construction.Prefix.ReaderTriggerWord.deliveredWord d0 d1 mark c fs body ds).take
            j)) := by
    unfold q6StateBefore
    rw [← sourceState_qInitial]
    exact q6Run_sourceState _ _
  rw [hstate] at hm
  unfold q6SourcePiece at hm
  rw [if_pos rfl] at hm
  obtain ⟨qt,hqt,rfl⟩ := List.mem_map.mp hm
  have hmem : qt.1 ∈ (Tile.Construction.Prefix.Station.stationPiece true
      (sourceState (List.foldl Tile.Construction.Prefix.PrefixReader.q6serDriver.step qInitial
        ((Tile.Construction.Prefix.ReaderTriggerWord.deliveredWord d0 d1 mark c fs body ds).take
            j)))
      ((Tile.Construction.Prefix.ReaderTriggerWord.deliveredWord d0 d1 mark c fs body ds).get
          ⟨j,hj⟩)).map Prod.fst :=
    List.mem_map_of_mem hqt
  have hmem2 : qt.1 ∈
      qgeom (qgeoOf (List.foldl Tile.Construction.Prefix.PrefixReader.q6serDriver.step qInitial
        ((Tile.Construction.Prefix.ReaderTriggerWord.deliveredWord d0 d1 mark c fs body ds).take j))
        ((Tile.Construction.Prefix.ReaderTriggerWord.deliveredWord d0 d1 mark c fs body ds).get
            ⟨j,hj⟩)) :=
    (congrArg (fun l => qt.1 ∈ l) hpos).mp hmem
  have hg := (Tile.Construction.Model.ServiceSeam.geo_odd
      (List.foldl Tile.Construction.Prefix.PrefixReader.q6serDriver.step qInitial
    ((Tile.Construction.Prefix.ReaderTriggerWord.deliveredWord d0 d1 mark c fs body ds).take j))
    ((Tile.Construction.Prefix.ReaderTriggerWord.deliveredWord d0 d1 mark c fs body ds).get
        ⟨j,hj⟩)).1
  have hbox := Tile.Construction.Native.RegionShallow.qGeoBoxOK_true
  simp only [Tile.Construction.Native.RegionShallow.qGeoBoxOK, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at hbox
  have hcell : Tile.Construction.Probe.RowReset.posCell qt.1 ∈
      Tile.Construction.Model.ServiceSeam.qGeo true
      (qgeoOf (List.foldl Tile.Construction.Prefix.PrefixReader.q6serDriver.step qInitial
        ((Tile.Construction.Prefix.ReaderTriggerWord.deliveredWord d0 d1 mark c fs body ds).take j))
        ((Tile.Construction.Prefix.ReaderTriggerWord.deliveredWord d0 d1 mark c fs body ds).get
            ⟨j,hj⟩)) := by
    unfold Tile.Construction.Model.ServiceSeam.qGeo
    rw [if_pos rfl]
    exact List.mem_map_of_mem hmem2
  obtain ⟨b0,b1,b2,b3,b4,b5⟩ := hbox _ hg _ hcell
  exact ⟨⟨b0,b1⟩,⟨b2,b3⟩,⟨b4,b5⟩⟩

end Q6

end

end Tile.Construction.Intake.ReceiverCube



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Intake in
open Tile.Construction.Intake.ReceiverCube in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Blocks in
open Tile.Simulation in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Return.RetNativeJ in
open Tile.Construction.Return.Generated in
open Tile.Construction.Return.WinnerReturnForced in
open Tile.Construction.Model.ServiceInstallLayout (incoming opp gX gY rotSide) in
open Tile.Construction.Chain.RetentionHome (Lz hz) in
open Tile.Construction.Chain.RetentionCommit (at_) in
open Tile.Construction.Prefix.ReaderRetFrame (retBase) in
open Tile.Construction.Prefix.Q6serGen (QState qdelta qInitial qgeom qgeoOf sourceState) in
theorem solution :
    ∀ {d0 d1 mark : Bool} {c : List (Bool × Bool)}
    {fs : List (Bool × List (Bool × Bool))}
        {body : List Tile.Construction.Prefix.ReaderTriggerWord.BodySymbol}
    {ds : List Bool} (word : List Bool)
    (hword : word = Tile.Construction.Prefix.ReaderTriggerWord.deliveredWord d0 d1 mark c fs body
        ds)
    (hfs : fs.length = 14) (j : ℕ) (hj : j < word.length)
    {m : Position 3 × TileType 3 (GluePort String)}
    (hm : m ∈ q6SourcePiece true (q6StateBefore word j) (word.get ⟨j,hj⟩)),
    (-98 ≤ m.1 0 ∧ m.1 0 ≤ 31) ∧ (-1 ≤ m.1 1 ∧ m.1 1 ≤ 25) ∧ (-18 ≤ m.1 2 ∧ m.1 2 ≤ 7) :=
  @Tile.Construction.Intake.ReceiverCube.q6Piece_bounds_proof
end
