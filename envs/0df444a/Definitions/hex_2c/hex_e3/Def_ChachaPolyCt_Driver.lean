-- Prove2me | Definitions.hex_2c.hex_e3.Def_ChachaPolyCt_Driver
-- name    : ChachaPolyCt_Driver
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-13T15:27:04.524613+00:00
-- url     : https://prove2.me/theorems/2ce35ecc-9c80-5d48-9bb7-2c9d8a233d43
-- title:
--   One token of the driver's loop as a constant-time run (DrvOk)
-- statement:
--   The driver's `main` runs `for (i = 1; i < argc; i++) if (!step(argv[i])) return 2;` with `step` inlined, so a token is the code from the loop head (`loopHead`, `0x1001758`) to the next loop head, to `main`'s epilogue (`mainEpilogue`), or to the end of the process (`TokStop`).
--   - **Public parameter.** `DrvArgs`: the representation indices, the command line (`argv`, the pointers `argp`, the strings `args`), the index `i`, the context table (address, capacity, slots `SlotPub`: pointer, made by `new`, AEAD, tag length, cleared), the standard-input position, the token's verdict `v`, `main`'s `sp` and `stackLo`.
--   - **The driver's state.** `DrvMem`: the representations, the live blocks exactly the queue's, the table's and the contexts' (`DrvBlocks`), the table entries (`SlotEntryAt`), `argv` (`ArgvAt`; its array and strings below $2^{48}$), standard input read up to the position and standard output writable, `ExitView` (the exit path's data: empty `.fini_array`, no open `FILE`s, `stdin`/`stdout` unused, `stderr` unbuffered with its lock disabled, `libc.need_locks` zero), the shared environment (`EnvOk`), `main`'s frame, the stack and `argv` in `others` (off the image) with the frame and stack apart from `argv`, with `main`'s `sp` 16-byte aligned and its frame below $2^{48}$. `DrvAt` adds the loop's registers (`x24 = i`, `x25 = argv`, `x26` = `"new:"`, `x20 = 10`, `x21 = 2^40`, `x22 = 0x199999999999999a`, `x29 = sp + 0xa0`), `argc` in `main`'s frame and `1 ≤ i < argc`.
--   - **Interpreter.** `DrvRep` ties a machine state to an interpreter state `St` of the script language (bundle `ChachaPolyCt_Script`): the same position, and each slot free in both or its object representing the interpreter's context (`SlotRep`). `tokStep`, `tokVerdict`: the interpreter's step and verdict on the token.
--   - **`TokPre`.** `DrvAt`, credits for `drvReqs` (the token's requests `tokReqs` and the table's growth) and the queue's first use, and an interpreter state the machine represents whose verdict is `v`.
--   - **Secrets.** `drvSec`: the context objects, the stack below `sp`, the caller-saved registers (with `x0` public at the epilogue), the SIMD/FP registers except the low halves of `v8`–`v15`, the flags. After the process ends, every memory byte (`drvSecOut`).
--   - **`TokPost`.** While running: memory changed only in `DrvFp`, the operating system only in the standard streams, the trace, the break and the budget (`DrvFrame`); `PSTATE.DIT` unchanged; the table's capacity unchanged or grown as `tableGrowReqs` asks (doubled, or 4 from none); physical, mapping and byte credits conserved up to the blocks kept (`drvUsedPhys`, `drvUsedCount`, `drvUsedBytes`); `DrvMem` at the next parameter; and at the loop head `i + 1`, `DrvAt`, and every represented interpreter state steps on the token to one the new state represents.
--   - **`DrvOk prog HInv EInv CInv`** is `CtRun` from `loopHead` with these; milestone M17 ([`drvOk_of_families_v3`](https://prove2.me/theorems/a2350266-fb32-5d5f-a2cf-399e3ac03967)) states it, with standard input's position bounded (`DrvOk_v2`, bundle `ChachaPolyCt_Driver_v2`), under every `KernelOk` kernel for all representations meeting `HeapOk_v2` (bundle `ChachaPolyCt_Heap_v2`), `ErrOk`, `OsslOk` and `CtxOk`.
-- source:
--   the mission's driver, driver/script.c (https://github.com/dbenbenn/chacha20-poly1305-boringssl-ct-public/tree/26e61206), main's loop over the script tokens

import Definitions.hex_f1.hex_3a.Def_ChachaPolyCt_Ctx
import Definitions.hex_8e.hex_b0.Def_ChachaPolyCt_Budget

/-!
# One token of the driver's loop (milestone M17)

The driver's `main` (`driver/script.c`) runs `for (i = 1; i < argc; i++) if (!step(argv[i]))
return 2;`. The compiler inlined `step` and most of its helpers into `main`, so one token is not a
function call: it is the code from the loop head (`0x1001758`, `ldr x27, [x25, x24, lsl #3]`, which
loads `argv[i]`) back to the loop head with `i + 1`, or to `main`'s epilogue (`0x100294c`, reached
after the last token and when a token is malformed or names an unusable slot), or to the end of the
process (`exit(2)` on short standard input).

`DrvOk prog HInv EInv CInv` states that this run is constant time (`CtRun`) over the allocator,
error-queue and context representations: from a loop-head state where the driver's data are public
(argument strings, the slot table, the heap's live blocks and the error queue) and the only secrets
are the contexts' objects, the stack below `sp` and the caller-saved registers, the token runs to its
stop with constant-time equivalent traces, and the next loop-head state is again of that form.
Milestone M17 (statement `drvOk_of_families`) states it for every representation meeting the families'
contracts:
`∀ k, KernelOk k → ∀ HInv EInv CInv, HeapOk _ HInv → ErrOk _ HInv EInv → OsslOk _ HInv →
CtxOk _ HInv EInv CInv → DrvOk _ HInv EInv CInv` with `_ = kernelProgram k`.

The script language's interpreter (`stepTok`, `Def_ChachaPolyCt_Script`) ties the machine state to
the token's meaning. Each run has its own interpreter state (`St`: the contexts with their keys, and
how much standard input has been read). The precondition asks for one that the machine state
represents (`DrvRep`) and whose verdict for this token is the public `v`; the postcondition says
that every interpreter state the entry represents steps (`stepTok`) to one the next loop head
represents. The goal's proof chains the tokens with the public list of verdicts (`verdicts`).

Registers at the loop head (read off `main`'s disassembly and checked at every loop head of the
battery, `checks/driver/`): `x24 = i`, `x25 = argv`, `x26` = the address of the string `"new:"`,
`x20 = 10`, `x21 = 2^40` (`MAXLEN`), `x22 = 0x199999999999999a` (the overflow bound `num` uses),
`x29 = sp + 0xa0`, and `argc` in `main`'s frame at `x29 - 0x28`.

Allocator credits. The token may spend what its requests cost: `drvReqs` (the requests of the token
as `Def_ChachaPolyCt_Budget` lists them, `tokReqs`, plus the context table's growth when a `new`,
`init` or `initd` finds no free slot) and the error queue's first use while it owns no blocks.
Physical, mapping and byte credits are conserved up to the blocks left allocated (`drvUsedPhys`,
`drvUsedCount`, `drvUsedBytes`: the error queue's, the table, one per context).
-/

namespace ChachaPolyCt

open Arm64

/-! ## Addresses (`nm` and disassembly of `driver/script.elf`) -/

/-- `main`'s loop head: `ldr x27, [x25, x24, lsl #3]` loads `argv[i]`. -/
def loopHead : BitVec 64 := 0x1001758#64

/-- `main`'s epilogue, entered with the return value in `w0`. -/
def mainEpilogue : BitVec 64 := 0x100294c#64

/-- The driver's globals `slots` (the table), `nslots` and `cap` (8 bytes each, consecutive). -/
def slotsAddr : BitVec 64 := 0x1011008#64
def nslotsAddr : BitVec 64 := 0x1011010#64
def capAddr : BitVec 64 := 0x1011018#64

/-- The driver's globals. -/
def DrvGlobals (a : BitVec 64) : Prop :=
  InRange slotsAddr 24 a

/-- The string `"new:"` in `.rodata` (`x26` at the loop head). -/
def newStrAddr : BitVec 64 := 0x100030c#64

/-- `main`'s frame: `0x100` bytes from `sp`; the registers it saved are in its top `0x60`. -/
def mainFrameSize : Nat := 0x100
def mainLocalsSize : Nat := 0xa0

/-- Stack bytes below `sp` a token may use, with its calls (ours; measured at most
`checks/driver/` reports). -/
def drvStackNeed : Nat := 65536

/-! ## The driver's public state -/

/-- A slot of the context table, its public parts: the `EVP_AEAD_CTX` (the user pointer of its
`OPENSSL_malloc` block), whether `EVP_AEAD_CTX_new` made it, the AEAD, the tag length, and
whether `EVP_AEAD_CTX_zero` cleared it. -/
structure SlotPub where
  q : BitVec 64
  heap : Bool
  aead : Aead
  tagLen : Nat
  zeroed : Bool

/-- The public parameter of a token: the allocator's and the error queue's representation indices,
the command line (`argv` and the pointers `argp` to the strings `args`, both from `argv[1]`), the
token's index `i` (`argv[i]` points to `args[i - 1]`), the context table (address, capacity, slots), how
much standard input has been read, the token's verdict (if it authenticates), `main`'s stack
pointer and the lowest stack address the token may use. -/
structure DrvArgs where
  L : Live
  R : Nat
  b : Nat
  n : Nat
  t : Nat
  O : Live
  Q : List (BitVec 32)
  argv : BitVec 64
  argp : List (BitVec 64)
  args : List Bytes
  i : Nat
  tab : BitVec 64
  cap : Nat
  slots : List (Option SlotPub)
  pos : Nat
  v : Option Bool
  sp : BitVec 64
  stackLo : BitVec 64

/-- The token `argv[i]`. -/
def DrvArgs.tok (p : DrvArgs) : Bytes := (p.args[p.i - 1]?).getD []

/-- The C string of an argument: its bytes up to the first zero byte, and the terminator. -/
def cstr (b : Bytes) : Bytes := b.takeWhile (· ≠ 0#8) ++ [0#8]

/-- The lowest free slot, or the end of the table (`script.c`'s `do_new`). -/
def lowestFreePub (slots : List (Option SlotPub)) : Nat :=
  (slots.findIdx? (·.isNone)).getD slots.length

/-! ## Memory of the driver -/

/-- The bytes of the `argv` array (`argv[0]` to `argv[argc - 1]`) and of the argument strings. -/
def ArgvMem (p : DrvArgs) (a : BitVec 64) : Prop :=
  InRange p.argv (8 * (p.args.length + 1)) a ∨
  ∃ (j : Nat) (h : j < p.argp.length), InRange (p.argp[j]'h) (cstr (p.args.getD j [])).length a

/-- The `argv` array holds the pointers `argp` from `argv[1]`, and each points to its argument's C
string; all readable. -/
def ArgvAt (s : State) (p : DrvArgs) : Prop :=
  p.argp.length = p.args.length ∧
  (∀ (j : Nat) (h : j < p.argp.length),
    readLe s.mem (p.argv + BitVec.ofNat 64 (8 * (j + 1))) 8 = (p.argp[j]'h).toNat ∧
    readBytes s.mem (p.argp[j]'h) (cstr (p.args.getD j [])).length = cstr (p.args.getD j [])) ∧
  (∀ a, ArgvMem p a → IsReadable s.mem a)

/-- Entry `j` of the table at `tab` (16 bytes: the context pointer, `heap`, `live`) holds the slot
`x`: a free slot has `live = 0` (`FREE`), a slot holding a context has its pointer, `heap`, and
`live = 1` (`LIVE`) or `2` (`ZEROED`). -/
def SlotEntryAt (m : Memory) (tab : BitVec 64) (j : Nat) : Option SlotPub → Prop
  | none => m.read8 (tab + BitVec.ofNat 64 (16 * j + 9)) = 0#8
  | some x =>
    readLe m (tab + BitVec.ofNat 64 (16 * j)) 8 = x.q.toNat ∧
    m.read8 (tab + BitVec.ofNat 64 (16 * j + 8)) = (if x.heap then 1#8 else 0#8) ∧
    m.read8 (tab + BitVec.ofNat 64 (16 * j + 9)) = (if x.zeroed then 2#8 else 1#8)

/-- The contexts of the table. -/
def DrvArgs.ctxs (p : DrvArgs) : List SlotPub := p.slots.filterMap id

/-- The allocator block of a context (its `OPENSSL_malloc` block of 576 bytes). -/
def ctxBlock (x : SlotPub) : BitVec 64 × Nat := (x.q - 8#64, ctxSize + 8)

/-- The table's allocator block (`realloc` of `16 * cap` bytes), if it has been allocated. -/
def DrvArgs.tableBlock (p : DrvArgs) : Option (BitVec 64 × Nat) :=
  if p.cap = 0 then none else some (p.tab, 16 * p.cap)

/-- The live blocks are exactly the error queue's, the table's and the contexts', each once, and
no two slots hold one context. -/
def DrvBlocks (p : DrvArgs) : Prop :=
  p.L.Nodup ∧ (p.ctxs.map SlotPub.q).Nodup ∧
  (∀ e ∈ p.O, e ∈ p.L) ∧
  (∀ e ∈ p.tableBlock, e ∈ p.L ∧ e ∉ p.O) ∧
  (∀ x ∈ p.ctxs, ctxBlock x ∈ p.L ∧ ctxBlock x ∉ p.O) ∧
  ∀ e ∈ p.L, e ∈ p.O ∨ p.tableBlock = some e ∨ ∃ x ∈ p.ctxs, e = ctxBlock x

/-- `main`'s frame. -/
def MainFrame (p : DrvArgs) (a : BitVec 64) : Prop :=
  InRange p.sp mainFrameSize a

/-- `main`'s locals (below the registers it saved). -/
def MainLocals (p : DrvArgs) (a : BitVec 64) : Prop :=
  InRange p.sp mainLocalsSize a

/-- The stack a token may use below `sp`. -/
def DrvScratch (p : DrvArgs) (a : BitVec 64) : Prop :=
  stackBelow p.stackLo p.sp a

/-! ## The exit path's data (milestone M5's `exit`; also read by `exit` calls inside a token) -/

def finiBoundsAddr : BitVec 64 := 0x100fe68#64
def oflHeadAddr : BitVec 64 := 0x10115c8#64
def stdinUsedAddr : BitVec 64 := 0x10115c0#64
def stdoutUsedAddr : BitVec 64 := 0x10115b8#64
def stderrUsedAddr : BitVec 64 := 0x1010f60#64
def stderrFileAddr : BitVec 64 := 0x1010e78#64

def oflLockAddr : BitVec 64 := 0x10115d0#64

/-- The exit path's static data, which other code owns: the GOT words holding
`__fini_array_start` and `_end`, `ofl_head`, `ofl_lock`, `__stdin_used`, `__stdout_used`,
`__stderr_used`, and the `FILE` `__stderr_FILE` (232 bytes). -/
def ExitStatics (a : BitVec 64) : Prop :=
  InRange finiBoundsAddr 16 a ∨ InRange oflHeadAddr 8 a ∨ InRange oflLockAddr 4 a ∨
  InRange stdinUsedAddr 8 a ∨ InRange stdoutUsedAddr 8 a ∨ InRange stderrUsedAddr 8 a ∨
  InRange stderrFileAddr 0xe8 a

/-- The bytes the exit path reads: its static data and `libc.need_locks` (the allocator's). -/
def ExitBytes (a : BitVec 64) : Prop :=
  ExitStatics a ∨ InRange (libcAddr + 3#64) 1 a

/-- The exit path's view: those bytes readable and `ofl_lock` writable; the `.fini_array` empty
(its bounds equal); no open `FILE` list and its lock free (so `__ofl_lock` returns at once,
whatever `need_locks` is); `libc.need_locks` zero (the process is single-threaded); `stdin` and
`stdout` never used; `stderr` the static `FILE`, its lock disabled (negative), nothing buffered
(`rpos = rend`, `wpos = wbase`). -/
def ExitView (s : State) : Prop :=
  (∀ a, ExitBytes a → IsReadable s.mem a) ∧ (∀ a, InRange oflLockAddr 4 a → IsRw s.mem a) ∧
  readLe s.mem finiBoundsAddr 8 = readLe s.mem (finiBoundsAddr + 8#64) 8 ∧
  readLe s.mem oflHeadAddr 8 = 0 ∧ readLe s.mem oflLockAddr 4 = 0 ∧
  s.mem.read8 (libcAddr + 3#64) = 0#8 ∧
  readLe s.mem stdinUsedAddr 8 = 0 ∧
  readLe s.mem stdoutUsedAddr 8 = 0 ∧ readLe s.mem stderrUsedAddr 8 = stderrFileAddr.toNat ∧
  2 ^ 31 ≤ readLe s.mem (stderrFileAddr + 0x8c#64) 4 ∧
  readLe s.mem (stderrFileAddr + 0x8#64) 8 = readLe s.mem (stderrFileAddr + 0x10#64) 8 ∧
  readLe s.mem (stderrFileAddr + 0x28#64) 8 = readLe s.mem (stderrFileAddr + 0x38#64) 8

/-- `A` and `B` share no address. -/
def RegionsDisjoint (A B : BitVec 64 → Prop) : Prop :=
  ∀ a, A a → ¬ B a

/-- The driver's state in memory and the operating system, as at a loop head and at `main`'s
epilogue: the representations, the live blocks, the context prefixes, the globals and the table,
`argv`, standard input read up to `pos` and standard output writable, the exit path's data as
`exit` needs it, the shared environment (`EnvOk`), `main`'s frame and the stack below `sp` (read-write)
and `argv` in `others` (so off the executable's image, and apart from the allocator), the frame and
stack apart from `argv`, the stack 16-byte aligned, with `main`'s frame below `2^48` (Linux user
space), and `argv`'s array and strings below `2^48`. The driver's globals are a fixed range of the
image (writable by `EnvOk`). -/
def DrvMem (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (env : HeapEnv) (p : DrvArgs) (s : State) : Prop :=
  s.status = .Running ∧ s.sp = p.sp ∧
  -- the representations and the blocks
  HInv env p.L p.R p.b p.n p.t s ∧ EInv env p.O p.Q s ∧ DrvBlocks p ∧
  (∀ x ∈ p.ctxs, readLe s.mem (x.q - 8#64) 8 = ctxSize) ∧
  OsslHooksOff s ∧ EnvOk s ∧
  -- the globals and the table
  readLe s.mem slotsAddr 8 = p.tab.toNat ∧ readLe s.mem nslotsAddr 8 = p.slots.length ∧
  readLe s.mem capAddr 8 = p.cap ∧ p.slots.length ≤ p.cap ∧ (p.cap = 0 → p.tab = 0#64) ∧
  (∀ (j : Nat) (h : j < p.slots.length), SlotEntryAt s.mem p.tab j (p.slots[j]'h)) ∧
  -- the command line, below `2^48`
  ArgvAt s p ∧ p.argv.toNat + 8 * (p.args.length + 1) ≤ 2 ^ 48 ∧
  (∀ (j : Nat) (h : j < p.argp.length),
    (p.argp[j]'h).toNat + (cstr (p.args.getD j [])).length ≤ 2 ^ 48) ∧
  -- standard input and output
  (∃ e, s.os.fs.fds 0#64 = some e ∧ e.kind = .stdio ∧ e.accMode.canRead = true ∧
    e.offset = p.pos) ∧
  (∃ e, s.os.fs.fds 1#64 = some e ∧ e.kind = .stdio ∧ e.accMode.canWrite = true) ∧
  -- the regions
  (∀ a, MainFrame p a ∨ DrvScratch p a → env.others a ∧ IsRw s.mem a) ∧
  (∀ a, ArgvMem p a → env.others a) ∧
  RegionsDisjoint (fun a => MainFrame p a ∨ DrvScratch p a) (ArgvMem p) ∧
  -- the exit path's data, read by `exit`
  ExitView s ∧
  p.sp.toNat % 16 = 0 ∧
  p.stackLo.toNat + drvStackNeed ≤ p.sp.toNat ∧ p.sp.toNat + mainFrameSize ≤ 2 ^ 48

/-- The driver at the loop head: `DrvMem`, the loop's registers, `argc` in `main`'s frame, and a
token left to run (`1 ≤ i ≤ argc - 1`). -/
def DrvAt (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (env : HeapEnv) (p : DrvArgs) (s : State) : Prop :=
  DrvMem HInv EInv env p s ∧ s.dit = true ∧
  s.regs.read 20 = 10#64 ∧ s.regs.read 21 = BitVec.ofNat 64 maxLen ∧
  s.regs.read 22 = 0x199999999999999a#64 ∧ s.regs.read 24 = BitVec.ofNat 64 p.i ∧
  s.regs.read 25 = p.argv ∧ s.regs.read 26 = newStrAddr ∧ s.regs.read 29 = p.sp + 0xa0#64 ∧
  readLe s.mem (p.sp + 0x78#64) 8 = p.args.length + 1 ∧
  1 ≤ p.i ∧ p.i ≤ p.args.length

/-! ## The interpreter state the machine represents -/

/-- A slot of the table represents a slot of the interpreter: both free, or the context object
represents the interpreter's context, with the slot's public parts. -/
def SlotRep (CInv : HeapEnv → BitVec 64 → Ctx → State → Prop) (env : HeapEnv) (s : State) :
    Option SlotPub → Option Ctx → Prop
  | none, none => True
  | some x, some c => CInv env x.q c s ∧ c.aead = x.aead ∧ c.tagLen = x.tagLen ∧ c.zeroed = x.zeroed
  | _, _ => False

/-- The machine state `s` represents the interpreter state `st`: the same standard-input position,
and slot by slot. -/
def DrvRep (CInv : HeapEnv → BitVec 64 → Ctx → State → Prop) (env : HeapEnv) (p : DrvArgs)
    (s : State) (st : St) : Prop :=
  st.pos = p.pos ∧ st.slots.length = p.slots.length ∧
  ∀ x ∈ p.slots.zip st.slots, SlotRep CInv env s x.1 x.2

/-- The interpreter's step on the token `t`: `none` if it does not parse or the driver stops. -/
def tokStep (stdin : Bytes) (st : St) (t : Bytes) : Option (St × Option Bool) :=
  (parseTok t).bind (stepTok stdin st)

/-- The verdict of the token `t` (if it authenticates and the driver does not stop). -/
def tokVerdict (stdin : Bytes) (st : St) (t : Bytes) : Option Bool :=
  (tokStep stdin st t).bind (·.2)

/-! ## Credits -/

/-- The context table's growth when the token makes a context and finds no free slot: a `realloc`
to twice the capacity (4 slots from none). -/
def tableGrowReqs (p : DrvArgs) : List Req :=
  if isMake p.tok ∧ lowestFreePub p.slots = p.slots.length ∧ p.slots.length = p.cap then
    [⟨16 * (if p.cap = 0 then 4 else 2 * p.cap), p.cap ≠ 0⟩]
  else []

/-- Every allocator request the token may make (other than the error queue's first use). -/
def drvReqs (p : DrvArgs) : List Req :=
  tableGrowReqs p ++ tokReqs p.tok

/-- `c` while the error queue owns no blocks (its first use may come in this token). -/
def errIfFirst (p : DrvArgs) (c : Nat) : Nat :=
  if p.O = [] then c else 0

/-- The credits the token may need. -/
def drvNeedPhys (p : DrvArgs) : Nat :=
  errIfFirst p errFirstPhys + ((drvReqs p).map fun r => mallocPhysCost r.size).sum
def drvNeedCount (p : DrvArgs) : Nat :=
  errIfFirst p errFirstCount + reqsCount (drvReqs p)
def drvNeedBytes (p : DrvArgs) : Nat :=
  errIfFirst p errFirstBytes + reqsBytes (drvReqs p)

/-- Physical, mapping and byte credits held by the blocks the driver keeps: the error queue's (its
first use), the table's, and one per context. -/
def drvUsedPhys (p : DrvArgs) : Nat :=
  (if p.O = [] then 0 else errFirstPhys) + (p.tableBlock.map fun e => mallocPhysCost e.2).getD 0 +
    p.ctxs.length * mallocPhysCost (ctxSize + 8)
def drvUsedCount (p : DrvArgs) : Nat :=
  (if p.O = [] then 0 else errFirstCount) + (p.tableBlock.map fun e => mapCountCost e.2).getD 0 +
    p.ctxs.length * mapCountCost (ctxSize + 8)
def drvUsedBytes (p : DrvArgs) : Nat :=
  (if p.O = [] then 0 else errFirstBytes) + (p.tableBlock.map fun e => mapByteCost e.2).getD 0 +
    p.ctxs.length * mapByteCost (ctxSize + 8)

/-! ## The contract -/

/-- Where a token stops: back at the loop head with the next index and `main`'s stack pointer, at
`main`'s epilogue, or the end of the process. -/
def TokStop (s₀ s : State) : Prop :=
  (s.status = .Running ∧ s.sp = s₀.sp ∧
    ((s.pc = loopHead ∧ s.regs.read 24 = s₀.regs.read 24 + 1#64) ∨ s.pc = mainEpilogue)) ∨
  Terminated s

/-- The precondition of a token: the driver at the loop head, credits for the token's requests,
and an interpreter state the machine represents whose verdict for this token is `v`. -/
def TokPre (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (CInv : HeapEnv → BitVec 64 → Ctx → State → Prop)
    (env : HeapEnv) (p : DrvArgs) (s : State) : Prop :=
  DrvAt HInv EInv env p s ∧
  drvNeedPhys p ≤ p.b ∧ drvNeedCount p ≤ p.n ∧ drvNeedBytes p ≤ p.t ∧ 400 ≤ p.R ∧
  (∀ r ∈ drvReqs p, r.size ≤ p.R) ∧
  ∃ st, DrvRep CInv env p s st ∧ tokVerdict s.os.fs.stdin st p.tok = p.v

/-- The secret places between tokens: the caller-saved general registers `x0`–`x18` (at the
epilogue `x0`, the return value, is public), the SIMD/FP registers except the low halves of
`v8`–`v15` (which `main` preserves for its caller), the flags, the context objects and the stack
below `sp`. -/
def drvSec (p : DrvArgs) (atExit : Bool) : Secrets where
  regs i := i.toNat ≤ 18 ∧ ¬ (atExit = true ∧ i = 0#5)
  vlo i := ¬ (8 ≤ i.toNat ∧ i.toNat ≤ 15)
  vhi _ := True
  flags := True
  mem a := (∃ x ∈ p.ctxs, CtxObj x.q a) ∨ DrvScratch p a

/-- The secret places at a token's stop: `drvSec` while the process runs (with `x0` public at the
epilogue); every memory byte once it has ended (on short standard input the driver exits with
secret bytes already read into its buffers). -/
def drvSecOut (p' : DrvArgs) (s : State) : Secrets :=
  if s.status = .Running then drvSec p' (decide (s.pc = mainEpilogue))
  else { drvSec p' false with mem := fun _ => True }

/-- What a token may change in memory: the allocator's memory (off the image, everything outside
`others`: free memory and the live blocks; in the image, `HeapStatic`), the stack below `sp`,
`main`'s locals, the driver's globals, the error queue's statics and `errno`. -/
def DrvFp (env : HeapEnv) (p : DrvArgs) (a : BitVec 64) : Prop :=
  (¬ env.others a ∧ ¬ InImage a) ∨ HeapStatic a ∨ DrvScratch p a ∨ MainLocals p a ∨
  DrvGlobals a ∨ ErrStatic a ∨ InErrno a

/-- A running token changes memory only in `DrvFp`, and of the operating system only the standard
streams' descriptors, the output trace, the program break and the physical budget. -/
def DrvFrame (env : HeapEnv) (p : DrvArgs) (s₀ s : State) : Prop :=
  MemFrame (DrvFp env p) s₀ s ∧ s.tpidrEl0 = s₀.tpidrEl0 ∧
  s.os.brkStart = s₀.os.brkStart ∧ s.os.fs.entries = s₀.os.fs.entries ∧
  s.os.fs.stdin = s₀.os.fs.stdin ∧ (∀ fd, fd ≠ 0#64 → fd ≠ 1#64 → s.os.fs.fds fd = s₀.os.fs.fds fd) ∧
  s.os.sigActions = s₀.os.sigActions ∧ s.os.sigAltStack = s₀.os.sigAltStack ∧
  s.os.sigMask = s₀.os.sigMask ∧ s.os.sigPending = s₀.os.sigPending

/-- The postcondition of a token, with the next public parameter `p'` (shared by the two runs).
If the process still runs: memory changed only in the driver's footprint, the command line, stack
and largest request unchanged, `PSTATE.DIT` unchanged, the context table's capacity unchanged or
grown as `tableGrowReqs` asks (doubled, or 4 from none), physical, mapping and byte credits
conserved up to the blocks kept, and the driver's state `DrvMem` at `p'`. At the loop head
(the next token): the driver at the loop head with index `i + 1`, and every interpreter state the
entry represented steps on the token to one the stop state represents. -/
def TokPost (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (CInv : HeapEnv → BitVec 64 → Ctx → State → Prop)
    (env : HeapEnv) (p p' : DrvArgs) (s₀ s : State) : Prop :=
  s.status = .Running →
    DrvFrame env p s₀ s ∧
    p'.argv = p.argv ∧ p'.argp = p.argp ∧ p'.args = p.args ∧ p'.sp = p.sp ∧
    p'.stackLo = p.stackLo ∧ p'.R = p.R ∧ s.dit = s₀.dit ∧
    (p'.cap = p.cap ∨ (tableGrowReqs p ≠ [] ∧ p'.cap = if p.cap = 0 then 4 else 2 * p.cap)) ∧
    p.b + drvUsedPhys p ≤ p'.b + drvUsedPhys p' ∧
    p.n + drvUsedCount p ≤ p'.n + drvUsedCount p' ∧ p.t + drvUsedBytes p ≤ p'.t + drvUsedBytes p' ∧
    DrvMem HInv EInv env p' s ∧
    (s.pc = loopHead →
      p'.i = p.i + 1 ∧ DrvAt HInv EInv env p' s ∧
      ∀ st, DrvRep CInv env p s₀ st →
        ∃ st' v, tokStep s₀.os.fs.stdin st p.tok = some (st', v) ∧ DrvRep CInv env p' s st')

/-- The driver's token contract over the representations `HInv`, `EInv`, `CInv`. -/
def DrvOk (prog : Program)
    (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (CInv : HeapEnv → BitVec 64 → Ctx → State → Prop) : Prop :=
  ∀ env, CtRun prog loopHead TokStop (P := DrvArgs) (W := DrvArgs)
    (TokPre HInv EInv CInv env) (fun p => drvSec p false)
    (fun _ p' _ s => drvSecOut p' s)
    (TokPost HInv EInv CInv env)

end ChachaPolyCt


