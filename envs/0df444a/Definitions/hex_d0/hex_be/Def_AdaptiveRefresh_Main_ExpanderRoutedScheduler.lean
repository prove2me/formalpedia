-- Prove2me | Definitions.hex_d0.hex_be.Def_AdaptiveRefresh_Main_ExpanderRoutedScheduler
-- name    : AdaptiveRefresh_Main_ExpanderRoutedScheduler
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-12T23:44:52.781364+00:00
-- url     : https://prove2.me/theorems/d0be88e3-a557-509d-b8ba-6f20f728876f
-- title:
--   Routed scheduler for the additive child program
-- statement:
--   The compiler places each child instruction in a block that isolates its registers, stores its writes for replay, and passes deletion messages at a child yield. A scheduler records the public frames and routes each random read to the tape of its active slot.
-- source:
--   https://arxiv.org/pdf/2612.15095#page=7

import Definitions.hex_92.hex_dd.Def_AdaptiveRefresh_Main_ExpanderCapacityBits
import Definitions.hex_4a.hex_8b.Def_AdaptiveRefresh_Main_ExpanderPhaseExecution
import Definitions.hex_6c.hex_02.Def_AdaptiveRefresh_Main_RAMExecutionBounds

set_option autoImplicit false

open MeasureTheory Filter VehicleRoutingSurvey.Routing
open scoped ENNReal BigOperators Topology

namespace AdaptiveRefresh.Main
abbrev exactEntryPrefix := RAMImplementation.exactEntryPrefix
abbrev exactStorageOnlineProgram := RAMImplementation.exactStorageOnlineProgram
abbrev exactStorageYieldAddress := RAMImplementation.exactStorageYieldAddress
abbrev sampledRefreshProgram := RAMImplementation.sampledRefreshProgram
noncomputable abbrev sampledTransferBounds := RAMImplementation.sampledTransferBounds
end AdaptiveRefresh.Main

namespace AdaptiveRefresh.Main.Reduction

/-- Move an instruction block by adding the base address to its branch
targets. The natural and real register addresses are unchanged. -/
def relocateBranch (base : ℕ) : ArithmeticInstruction → ArithmeticInstruction
  | .natBranch x y a b => .natBranch x y (base + a) (base + b)
  | .realBranch x y a b => .realBranch x y (base + a) (base + b)
  | .jump t => .jump (base + t)
  | instruction => instruction

/-- Convert a core block into the middle of an online program. -/
def embedCoreBlock (leading : OnlineProgram) (block : List ArithmeticInstruction)
    (trailing : OnlineProgram) : OnlineProgram :=
  leading ++ block.map (fun ins => .core (relocateBranch leading.length ins)) ++ trailing

def contextAddressCode : List ArithmeticInstruction :=
  [.natConst 5 0, .natConst 6 1, .natAdd 4 0 5, .natAdd 3 2 5,
   .natBranch 3 5 8 5, .natAdd 4 4 4, .natSub 3 3 6, .jump 4,
   .natAdd 4 4 1]

def contextAccess (realBank store : Bool) : ArithmeticInstruction :=
  match realBank, store with
  | false, false => .natLoad 7 4
  | false, true => .natStore 4 7
  | true, false => .realLoad 7 4
  | true, true => .realStore 4 7

/-- Register 7 carries the value to store or receives the loaded value. -/
def contextMemoryCode (realBank store : Bool) : List ArithmeticInstruction :=
  contextAddressCode ++ [contextAccess realBank store]

/-- Registers below 64 are reserved for the wrapper. Register 16 contains
the base of the child memory, which occupies the unbounded upper region. -/
def childReg (r : ℕ) := 64 + r

/-- The address is computed before the access, including when the source
address and destination refer to the same child register. -/
def childMemoryCode (realField store : Bool) (address value : ℕ) : List ArithmeticInstruction :=
  [.natAdd 31 16 (childReg address),
   match realField, store with
   | false, false => .natLoad (childReg value) 31
   | false, true => .natStore 31 (childReg value)
   | true, false => .realLoad (childReg value) 31
   | true, true => .realStore 31 (childReg value)]

/-- A bounded input read returns zero outside the virtual array as required
by the online machine. The two paths join at instruction address start+5. -/
def virtualReadCode (realField : Bool) (start base len dst address : ℕ) : List ArithmeticInstruction :=
  [.natBranch len (childReg address) (start+4) (start+1),
   .natAdd 31 base (childReg address),
   if realField then .realLoad (childReg dst) 31 else .natLoad (childReg dst) 31,
   .jump (start+5),
   if realField then .realConst (childReg dst) 0 else .natConst (childReg dst) 0]

/-- Hooks use local branch offsets. The store hook receives the original
child address in its child register. The yield hook runs after delivery. -/
structure WrapperHooks where
  afterStore : Bool → ℕ → OnlineProgram
  afterYield : OnlineProgram

def rebase (base : ℕ) : OnlineInstruction → OnlineInstruction
  | .core (.natBranch x y a b) => .core (.natBranch x y (base+a) (base+b))
  | .core (.realBranch x y a b) => .core (.realBranch x y (base+a) (base+b))
  | .core (.jump t) => .core (.jump (base+t))
  | op => op

def compileChildOp (hooks : WrapperHooks) (entry : ℕ → ℕ) (start : ℕ) :
    OnlineInstruction → OnlineProgram
  | .core (.natConst d v) => [.core (.natConst (childReg d) v)]
  | .core (.natAdd d x y) => [.core (.natAdd (childReg d) (childReg x) (childReg y))]
  | .core (.natSub d x y) => [.core (.natSub (childReg d) (childReg x) (childReg y))]
  | .core (.realConst d v) => [.core (.realConst (childReg d) v)]
  | .core (.realAdd d x y) => [.core (.realAdd (childReg d) (childReg x) (childReg y))]
  | .core (.realSub d x y) => [.core (.realSub (childReg d) (childReg x) (childReg y))]
  | .core (.realMul d x y) => [.core (.realMul (childReg d) (childReg x) (childReg y))]
  | .core (.realDiv d x y) => [.core (.realDiv (childReg d) (childReg x) (childReg y))]
  | .core (.natBranch x y a b) => [.core (.natBranch (childReg x) (childReg y) (entry a) (entry b))]
  | .core (.realBranch x y a b) => [.core (.realBranch (childReg x) (childReg y) (entry a) (entry b))]
  | .core (.jump t) => [.core (.jump (entry t))]
  | .core .halt => [.core .halt]
  | .core (.natLoad d a) => (childMemoryCode false false a d).map .core
  | .core (.realLoad d a) => (childMemoryCode true false a d).map .core
  | .core (.natStore a v) => (childMemoryCode false true a v).map .core ++
      (hooks.afterStore false a).map (rebase (start+2))
  | .core (.realStore a v) => (childMemoryCode true true a v).map .core ++
      (hooks.afterStore true a).map (rebase (start+2))
  | .inputNat d a => (virtualReadCode false start 17 21 d a).map .core
  | .inputReal d a => (virtualReadCode true start 18 22 d a).map .core
  | .updateNat d a => (virtualReadCode false start 19 23 d a).map .core
  | .updateReal d a => (virtualReadCode true start 20 24 d a).map .core
  | .uniform d => [.uniform (childReg d)]
  | .yield => .yield :: hooks.afterYield.map (rebase (start+1))

def writtenRegister : ArithmeticInstruction → Option (Bool × ℕ)
  | .natConst d _ | .natAdd d _ _ | .natSub d _ _ | .natLoad d _ => some (false,d)
  | .realConst d _ | .realAdd d _ _ | .realSub d _ _ | .realMul d _ _ |
    .realDiv d _ _ | .realLoad d _ => some (true,d)
  | _ => none

/-- In each child context, even virtual addresses hold saved registers
and odd virtual addresses hold the child's ordinary memory. -/
def savedRegisterCell (reg : ℕ) : ℕ := 2 * reg

/-- Translate the address in an active child register to the address
input of the context memory kernel. Register 56 holds the base offset. -/
def childDataAddressCode (reg : ℕ) : List ArithmeticInstruction :=
  [.natConst 5 1, .natAdd 0 (childReg reg) (childReg reg),
   .natAdd 0 0 5, .natAdd 0 0 56]

def registerLoadPrelude (reg : ℕ) : List ArithmeticInstruction :=
  [.natConst 0 (savedRegisterCell reg), .natAdd 0 0 56]

def registerLoadTail (realBank : Bool) (reg : ℕ) : List ArithmeticInstruction :=
  if realBank then [.realConst 5 0, .realAdd (childReg reg) 7 5]
  else [.natConst 5 0, .natAdd (childReg reg) 7 5]

/-- Reload one saved child register from the selected context. Register
56 holds the physical offset, and registers 1 and 2 select the context. -/
def registerLoadCode (realBank : Bool) (reg : ℕ) : List ArithmeticInstruction :=
  registerLoadPrelude reg ++ (contextMemoryCode realBank false).map (relocateBranch 2) ++
    registerLoadTail realBank reg

def restoreChildRegistersCode : ℕ → List (Bool × ℕ) → List ArithmeticInstruction
  | _, [] => []
  | pc, (realBank, reg) :: rest =>
    (registerLoadCode realBank reg).map (relocateBranch pc) ++
      restoreChildRegistersCode (pc + 14) rest

/-- Extend a visible finite sequence of draws to a tape for deterministic replay. -/
def replayTape (hist : History) : ℕ → ℝ := fun i => hist.2.2[i]?.getD 0

def replayHit (isMatch : History → ℕ → Prop) (h : History) (k : ℕ) : Prop :=
  isMatch h k ∨ k = 0 ∧ ¬ ∃ j, isMatch h j

theorem replayHit_exists (isMatch : History → ℕ → Prop) (h : History) :
    ∃ k, replayHit isMatch h k := by
  by_cases hit : ∃ j, isMatch h j
  · obtain ⟨j, hj⟩ := hit
    exact ⟨j, Or.inl hj⟩
  · exact ⟨0, Or.inr ⟨rfl, hit⟩⟩

noncomputable def replayIndex (isMatch : History → ℕ → Prop) (h : History) : ℕ := by
  classical
  exact Nat.find (replayHit_exists isMatch h)

/-- Count the yields visible to the child at a strategy call. The natural
transcript includes a two-field header, three fields per edge, and the
valid update between consecutive headers. -/
def countRecordedYields : ℕ → List ℕ → ℕ
  | 0, _ => 0
  | _+1, [] | _+1, [_] => 0
  | fuel+1, _ :: len :: fields =>
    match fields.drop (3*len) with
    | 0 :: _ :: _ :: _ :: rest => 1 + countRecordedYields fuel rest
    | 1 :: _ :: rest => 1 + countRecordedYields fuel rest
    | _ => 1

def childYieldCount (h : History) : ℕ := countRecordedYields h.1.length h.1

section

variable {Slot State : Type*} [DecidableEq Slot]

def dataPrelude (realBank store : Bool) (address value : ℕ) :=
  childDataAddressCode address ++
    (if store then [if realBank then .realConst 5 0 else .natConst 5 0,
                    if realBank then .realAdd 7 (childReg value) 5 else .natAdd 7 (childReg value) 5] else [])

def dataTail (realBank store : Bool) (value : ℕ) : List ArithmeticInstruction :=
  if store then [] else registerLoadTail realBank value

def childContextMemoryCode (realBank store : Bool) (address value : ℕ) :=
  let pre := dataPrelude realBank store address value
  pre ++ (contextMemoryCode realBank store).map (relocateBranch pre.length) ++ dataTail realBank store value

/-- The log encodes the memory bank in the low bit of the stored value.
The cursor walks consecutive entries in the coordinator's log table. -/
def appendStoreLogCode (realBank : Bool) (address : ℕ) : List ArithmeticInstruction :=
  [.natAdd 42 (childReg address) (childReg address),.natConst 43 (if realBank then 1 else 0),
   .natAdd 42 42 43,.natStore 40 42,.natAdd 40 40 41]

def resetStoreLogCode : List ArithmeticInstruction :=
  [.natConst 8 0,.natAdd 40 38 8]

def logPointerSetup : List ArithmeticInstruction :=
  [.natSub 41 4 1,.natAdd 41 41 41,.natAdd 41 41 41,.natAdd 41 41 41,
   .natConst 0 5,.natAdd 0 56 0]

/-- Initialize the shared log base, cursor and stride once before
starting the decomposer. No memory is initialized eagerly. -/
def storeLogArenaCode : List ArithmeticInstruction :=
  [.natConst 0 1] ++ contextAddressCode.map (relocateBranch 1) ++ logPointerSetup ++
    contextAddressCode.map (relocateBranch 16) ++ [.natSub 38 4 1] ++ resetStoreLogCode

/-- A local child yield saves its return PC and transfers to the scheduler.
Only the scheduler's own yield exposes an output to the outer strategy. -/
def childPauseCode (returnPC coordinator : ℕ) : OnlineProgram :=
  [.core (.natConst 54 returnPC), .core (.jump coordinator)]

/-- The arithmetic RAM has literal branch targets. This finite dispatch
table jumps to the saved continuation without a computed-jump instruction. -/
def resumeDispatchCode : ℕ → List ℕ → List ArithmeticInstruction
  | _, [] => [.halt]
  | pc, target :: rest =>
    [.natConst 55 target, .natBranch 54 55 (pc + 2) (pc + 3),
      .natBranch 55 54 target (pc + 3)] ++ resumeDispatchCode (pc + 3) rest

def plainHooks : WrapperHooks := ⟨fun _ _ => [], []⟩

def contextAccessBlock (offset : ℕ) (bank store : Bool) (addr value : ℕ) : OnlineProgram :=
  (childContextMemoryCode bank store addr value).map (fun op => .core (relocateBranch offset op)) ++
    (if store then (appendStoreLogCode bank addr).map .core else [])

/-- The coordinator receives control at each child yield. Arithmetic,
input reads and random draws reuse the single-child compiler. -/
def schedulerChildOp (entry : ℕ → ℕ) (coordinator pc : ℕ) : OnlineInstruction → OnlineProgram
  | .yield => childPauseCode (entry (pc+1)) coordinator
  | .core (.natLoad d a) => contextAccessBlock (entry pc) false false a d
  | .core (.realLoad d a) => contextAccessBlock (entry pc) true false a d
  | .core (.natStore a v) => contextAccessBlock (entry pc) false true a v
  | .core (.realStore a v) => contextAccessBlock (entry pc) true true a v
  | op => compileChildOp plainHooks entry (entry pc) op

def width (op : OnlineInstruction) := (schedulerChildOp (fun _ => 0) 0 0 op).length

def schedulerChildEntry (start : ℕ) (P : OnlineProgram) (pc : ℕ) :=
  start + ((P.take pc).map width).sum

def blocks (entry : ℕ → ℕ) (coord pc : ℕ) (ops : OnlineProgram) :=
  (ops.mapIdx fun i op => schedulerChildOp entry coord (pc+i) op).flatten

/-- A branch outside the child program lands on its own halt sentinel,
including when another context's code immediately follows it. -/
def compiledSchedulerChild (leading : OnlineProgram) (coord : ℕ) (P suffix : OnlineProgram) :=
  leading ++ blocks (schedulerChildEntry leading.length P) coord 0 P ++ [.core .halt] ++ suffix

/-- The conceptual execution gives each live context a separate stream.
The scheduler only chooses which head to consume from its current state. -/
def routedTapeStep (select : State → Slot) (advance : State → ℝ → State)
    (tapes : Slot → ℕ → ℝ) (s : State × (Slot → ℕ)) : State × (Slot → ℕ) :=
  let j := select s.1
  (advance s.1 (tapes j (s.2 j)), Function.update s.2 j (s.2 j + 1))

/-- Read an update from a finite replay of the scheduler. Once agreement
at reachable histories is shown, the same definition extends to a
measurable strategy on the entire space of child histories. -/
noncomputable def routedChildStrategy (isMatch : History → ℕ → Prop)
    (reply : ℕ → History → EncodedUpdate) : Strategy :=
  fun h => reply (replayIndex isMatch h) h

/-- Count the actual draws of each activation while replaying its
history. Deterministic RAM instructions do not advance any counter. -/
noncomputable def routedReadStep {State Slot : Type*} [DecidableEq Slot]
    (draw : Set State) (select : State → Slot) (advance : State → ℝ → State)
    (tapes : Slot → ℕ → ℝ) (s : State × (Slot → ℕ)) : State × (Slot → ℕ) := by
  classical
  exact if s.1 ∈ draw then routedTapeStep select advance tapes s else (advance s.1 0,s.2)

noncomputable def replayedChildState (draw : Set State) (select : State → Slot)
    (advance : State → ℝ → State) (tapes : Slot → ℕ → ℝ) (start : State × (Slot → ℕ))
    (slot : Slot) (h : History) (i : ℕ) : State × (Slot → ℕ) :=
  (routedReadStep draw select advance (Function.update tapes slot (replayTape h)))^[i] start

/-- Read the first matching delivery using the child's visible draws
and the fixed tapes of all other contexts. The match checks that the
replay has only used draws visible at this child history. -/
noncomputable def replayedChildResponse (draw arrivals : Set State) (select : State → Slot)
    (advance : State → ℝ → State) (tapes : Slot → ℕ → ℝ) (start : State × (Slot → ℕ))
    (slot : Slot) (available : History → ℕ) (ordinal : State → ℕ) (payload : State → EncodedUpdate) : Strategy := by
  classical
  let replay := replayedChildState draw select advance tapes start slot
  let matchDelivery := fun h i =>
    let seen := replay h i
    seen.1 ∈ arrivals ∧ ordinal seen.1 = childYieldCount h ∧ seen.2 slot ≤ available h
  exact routedChildStrategy matchDelivery
    (fun i h => if matchDelivery h i then payload (replay h i).1 else ([],[]))

def schedulerDrawStates (P : OnlineProgram) : Set InteractionState :=
  {s | s.done = false ∧ s.machine.halted = false ∧ ∃ r, P[s.machine.pc]? = some (.uniform r)}

/-- Coordinator instructions that make no draw leave the tape untouched.
Both execution models therefore use the same transition law even when
deterministic instructions occur between draws. -/
noncomputable def optionalSchedulerDraw {State Tape : Type*} (draw : Set State)
    (advance : State → ℝ → State) (pop : State → Tape → ℝ × Tape) (p : State × Tape) :
    State × Tape := by
  classical
  exact if p.1 ∈ draw then (advance p.1 (pop p.1 p.2).1,(pop p.1 p.2).2)
    else (advance p.1 0,p.2)

abbrev FrameObservation := Graph × Graph × ℕ

def observedFrame (s : InteractionState) (i : ℕ) : FrameObservation :=
  (s.outputs[i]?.map fun o => (o.G,o.H,o.work)).getD ([],[],0)

def schedulerActiveSlot (slots : ℕ) (s : InteractionState) : Fin (slots+1) :=
  if h : s.machine.nr 1 < slots+1 then ⟨s.machine.nr 1,h⟩ else 0

/-- Inspect the delivery arrays at a resume point. At a state with no
pending delivery, the empty message terminates the standalone child. -/
def schedulerEncodedMessage (s : InteractionState) : EncodedUpdate :=
  let m := s.machine
  if m.nr 23 = 2 then
    (List.ofFn (fun i : Fin 2 => m.nm (m.nr 19+i.val)),[])
  else if m.nr 23 = 4 then
    (List.ofFn (fun i : Fin 4 => m.nm (m.nr 19+i.val)),[m.rm (m.nr 20)])
  else ([],[])

abbrev SchedulerMonitor (slots : ℕ) := InteractionState × (Fin (slots+1) → ℕ)

def schedulerPauseEvent (decomposition piece : ℕ) : Set InteractionState :=
  {s | s.machine.pc = decomposition ∨ s.machine.pc = piece}

def schedulerDeliveryEvents (slots resume : ℕ) (slot : Fin (slots+1)) : Set (SchedulerMonitor slots) :=
  {p | p.1.done = false ∧ p.1.machine.halted = false ∧
    p.1.machine.pc = resume ∧ schedulerActiveSlot slots p.1 = slot}

noncomputable def monitorScheduler (slots decomposition piece : ℕ) (advance : InteractionState → ℝ → InteractionState)
    (p : SchedulerMonitor slots) (draw : ℝ) : SchedulerMonitor slots := by
  classical
  let slot := schedulerActiveSlot slots p.1
  let next := if p.1 ∈ schedulerPauseEvent decomposition piece then
    Function.update p.2 slot (p.2 slot+1) else p.2
  exact (advance p.1 draw,next)

end

/-- Inputs are the label count in 10, the edge count in 11, the capacity
in 14, the accuracy in real 14, and the allocation cursor in 58. -/
def allocateChildInputCode : List ArithmeticInstruction :=
  [.natConst 8 0,.natConst 9 1,.natAdd 17 58 8,.natAdd 18 58 8,
   .natStore 17 10,.realStore 18 14,.natAdd 13 17 9,.natStore 13 14,
   .natAdd 13 13 9,.natStore 13 11,.natAdd 22 11 9,.natAdd 21 22 22,.natAdd 21 21 22,
   .natAdd 19 17 21,.natAdd 20 19 8,.natConst 23 0,.natConst 24 0,
   .natConst 13 4,.natAdd 58 19 13,.natAdd 58 58 10]

/-- Append a decoded edge to the initial input of a decremental child.
The caller supplies its weight in real register 14 (one for a piece birth).
Registers 25 and 26 are the destination cursors. -/
def appendChildEdgeCode : List ArithmeticInstruction :=
  [.natConst 8 1,.natStore 25 13,.natAdd 25 25 8,.natStore 25 14,
   .natAdd 25 25 8,.natStore 25 15,.natAdd 25 25 8,.realStore 26 14,.natAdd 26 26 8]

/-- Copy either a parent-label array or the consecutive edge fields from
the decomposer's interleaved storage. Register 29 supplies the source stride. -/
def copyBirthFieldsCode : List ArithmeticInstruction :=
  [.natConst 8 0,.natConst 9 1,.natBranch 30 8 9 3,
   .natLoad 13 28,.natStore 25 13,.natAdd 28 28 29,.natAdd 25 25 9,
   .natSub 30 30 9,.jump 2]

/-- Copy the natural fields of the root input to the decomposition
buffer. The same loop takes a four-field or two-field delivered update. -/
def copyDecomposerNatCode (base : ℕ) (update : Bool) : OnlineProgram :=
  [.core (.natBranch 11 8 (base+7) (base+1)),
   (if update then .updateNat 13 10 else .inputNat 13 10),
   .core (.natStore 12 13),.core (.natAdd 10 10 9),.core (.natAdd 12 12 9),
   .core (.natSub 11 11 9),.core (.jump base)]

def decomposerDimensions : OnlineProgram :=
  [.core (.natConst 8 0),.inputNat 10 8,.core (.natConst 9 1),.inputNat 14 9,
   .core (.natConst 8 2),.inputNat 11 8,.core (.realConst 8 0),
   .core (.realAdd 14 6 8),.core (.realStore 57 7)]

def writeUnitWeights (base : ℕ) : OnlineProgram :=
  [.core (.natBranch 11 8 (base+5) (base+1)),.core (.realStore 12 13),
   .core (.natAdd 12 12 9),.core (.natSub 11 11 9),.core (.jump base)]

/-- Initialize the decomposer at its own accuracy using the outer
unweighted graph. Save the additive accuracy for later births. -/
def decomposerInputSetup (base : ℕ) : OnlineProgram :=
  let init := decomposerDimensions ++ allocateChildInputCode.map .core
  let naturalSetup : OnlineProgram :=
    [.core (.natConst 10 3),.core (.natAdd 12 17 10),.core (.natSub 11 21 10)]
  let copy := copyDecomposerNatCode (base+init.length+naturalSetup.length) false
  let realSetup : OnlineProgram :=
    [.core (.natAdd 12 18 9),.core (.natSub 11 22 9),.core (.realConst 13 1)]
  (init ++ naturalSetup ++ copy ++ realSetup) ++
    writeUnitWeights (base+init.length+naturalSetup.length+copy.length+realSetup.length)

def destination : OnlineInstruction → Option (Bool × ℕ)
  | .core op => writtenRegister op
  | .inputNat dst _ | .updateNat dst _ => some (false,dst)
  | .inputReal dst _ | .updateReal dst _ | .uniform dst => some (true,dst)
  | .yield => none

/-- Register saves are proportional to the fixed programs, even if
a used register has a very large literal address. -/
def switchRegisters (decomposer child : OnlineProgram) : List (Bool × ℕ) :=
  ((decomposer ++ child).filterMap destination).eraseDups

/-- A piece receives a coefficient through real register 2000. Its
scratch zero can be parked with it even though neither program writes it. -/
def switchRegistersWithStrength (decomposer child : OnlineProgram) : List (Bool × ℕ) :=
  ((true,2000) :: (true,2001) :: switchRegisters decomposer child).eraseDups

/-- Deliver the cached edge identifier to a suspended decremental child. -/
def childDeletionCode : List ArithmeticInstruction :=
  [.natConst 8 1,.natStore 19 8,.natAdd 9 19 8,.natStore 9 15,
   .natConst 23 2,.natConst 24 0]

/-- Replace only the two literal copies of the sampling coefficient.
The dedicated real register contains the coefficient before the child runs. -/
def configurableAdditiveProgram (coefficient zero : ℕ) : OnlineProgram :=
  ((sampledRefreshProgram 0).set 126 (.core (.realAdd 61 coefficient zero))).set 316
    (.core (.realAdd 144 coefficient zero))

/-- The outer capacity's bit length is already in real register 2.
The arithmetic RAM computes the sampling coefficient without rounding. -/
def samplingStrengthCode (K : ℕ) : List ArithmeticInstruction :=
  [.realConst 60 ((10000*K : ℕ) : ℚ),.realMul 61 2 2,.realMul 62 60 61,.realConst 63 0]

/-- Recover a small-divisor quotient by testing one bit at a time.
Registers 31 and 32 start with the numerator and a bound on the
number of quotient bits. Register 33 starts at zero. -/
def schedulerQuotientCode (three : Bool) : List ArithmeticInstruction :=
  [.natBranch 32 8 14 1,.natSub 32 32 9,.natAdd 33 33 33,.natAdd 10 33 9,.natAdd 11 10 10,
   .natAdd 11 11 (if three then 10 else 8),.natAdd 12 32 8,
   .natBranch 12 8 11 8,.natAdd 11 11 11,.natSub 12 12 9,.jump 7,
   .natBranch 11 31 12 13,.natAdd 33 10 8,.jump 0]

def coreAt (start : ℕ) (code : List ArithmeticInstruction) : OnlineProgram :=
  code.map (fun op => .core (relocateBranch start op))

def schedulerBootCode (base K decomposerEntry : ℕ) : OnlineProgram :=
  let strength := (samplingStrengthCode K).map .core
  let setupLog := coreAt (base+strength.length) storeLogArenaCode
  strength ++ setupLog ++ decomposerInputSetup (base+strength.length+setupLog.length) ++
    [.core (.jump decomposerEntry)]

abbrev BucketTape := ℕ → ℝ

def separateActivationTape {k : ℕ} (j : Fin (k + 1)) :
    (Fin (k + 1) → BucketTape) ≃ᵐ BucketTape × (Fin k → BucketTape) :=
  MeasurableEquiv.piFinSuccAbove (fun _ => BucketTape) j

def shiftBucketTape (stream : BucketTape) : BucketTape :=
  fun i => stream (i + 1)

/-- Take the next draw from slot j and retain every unread stream. -/
def popActivationTape {k : ℕ} (j : Fin (k + 1))
    (tapes : Fin (k + 1) → BucketTape) : ℝ × (Fin (k + 1) → BucketTape) :=
  let parts := separateActivationTape j tapes
  (parts.1 0, (separateActivationTape j).symm (shiftBucketTape parts.1, parts.2))

/-- The unweighted birth input is determined by the natural buffer. -/
def schedulerBirthWords (s : InteractionState) : List ℕ :=
  List.ofFn (fun i : Fin (s.machine.nr 21) => s.machine.nm (s.machine.nr 17+i.val))

def unitEdgeWords : List ℕ → Graph
  | id::u::v::more => ⟨id,u,v,1⟩ :: unitEdgeWords more
  | _ => []

def schedulerBirthGraph (words : List ℕ) : Graph := unitEdgeWords (words.drop 3)

noncomputable def sampledBirthSuccess (K globalM : ℕ) (confidence η : ℝ)
    (words : List ℕ) (S : Strategy) (ω : BucketTape) : Prop :=
  let G := schedulerBirthGraph words
  let n := words.headD 0
  let bits := capacityBits (max 2 globalM)
  let strength := K*bits^2
  let B := sampledTransferBounds strength ((bits : ℝ)*confidence)
  Successful (sampledRefreshProgram strength) B n G.length 0 G.length η G true S
    (fun live output => opNorm (laplacian n output - laplacian n live) ≤ η * initialMaxDegree n G) ω

end AdaptiveRefresh.Main.Reduction


