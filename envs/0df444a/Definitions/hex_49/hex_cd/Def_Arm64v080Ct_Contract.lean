-- Prove2me | Definitions.hex_49.hex_cd.Def_Arm64v080Ct_Contract
-- name    : Arm64v080Ct_Contract
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-13T15:22:12.284307+00:00
-- url     : https://prove2.me/theorems/49cd0402-7f95-5dd6-879f-d7fb05027f84
-- title:
--   Relational constant-time contracts for calls in a whole AArch64 program (Arm64Ct.CtRun, CtCallOut)
-- statement:
--   Generic vocabulary for constant-time milestones about single calls inside a whole program on upstream's trusted arm64-semantics v0.80.0 model, towards its whole-program statement `Arm64.Process.ElfConstantTime`. It is built only on upstream's trusted definitions (`Arm64.State`, `Arm64.Step`, `Arm64.stepEffects`, `Arm64.ctTraceEquiv`, `Arm64.StepReachesTrace`) and names no particular executable: a mission instantiates `CtCallOut` with its loaded-image predicate, its environment, its return sites and its top-level code. Upstream's untrusted `ProofLib` contract `CtFnSpecAt` was the template; it is not used, since its definitional closure includes upstream's separation logic. First used by the mission on BoringSSL's ChaCha20-Poly1305 API (bundle `ChachaPolyCt_Calls`).
--   - **Secret places.** `Secrets`: the general registers, the low and the high 64 bits of each SIMD/FP register (AAPCS64 preserves only the low halves of `v8`–`v15`), the flags, and memory bytes. `Secrets.afterCall S pubRet M`: where a call may leave secrets by AAPCS64, namely `S`, the memory `M`, the caller-saved registers `x0`–`x18` outside `pubRet`, the SIMD/FP registers except the low halves of `v8`–`v15`, and the flags.
--   - **Low equivalence.** `LowEq S s₁ s₂`: the two states agree outside the contents of `S`; the stack pointer, program counter, every memory permission and VM metadata, `TPIDR_EL0`, `FPSR`, `PSTATE.DIT`, the store-exclusive schedule and the status always agree. Of the operating system (`OsLowEq`), standard input agrees in length only and the output trace with written byte values erased (`eraseEvent`); everything else agrees.
--   - **Runs.** `CallStop s₀ s`: running at the return address `x30` of `s₀` with its stack pointer, or the process has ended (`Terminated`). `RunTo prog stop s s' tr`: a run to the first state satisfying `stop`, with the effects its steps emit.
--   - **The contract.** `CtRun Loaded prog entry stop Pre secIn secOut Post`: for every public parameter `p` and two running entry states at `entry`, both satisfying `Loaded` (the program's image loaded), neither already at its stop, both meeting `Pre p` and agreeing outside `secIn p`: every run of the first reaches its stop (demonic reachability: no fault, halt, stuck state, out-of-memory or divergence); and any two runs to their first stops have constant-time equivalent traces (`ctTraceEquiv`: no `.varTime` event, equal projections), keep `Loaded`, and for one public output `w` agree outside `secOut p w s₁ s₁'` and both satisfy `Post p w`. `CtCallOut Loaded Env Kept retSites Outer` stops at `CallStop`; it asks the entry state to be one the program's callers make, in the environment `Env`, with a 16-byte aligned `sp` and the return address one of `retSites` (a return address inside the callee's own code would stop the run early), and `PSTATE.DIT` set at entry and unchanged at the return, with the environment kept (`Kept`); it also says that every state of the call's run before its return has the stack pointer at or below the entry one and is not running `Outer` (the program's top-level loop; `StaysNested`), so that a caller can cut its own run at the call; `CtCall` is `CtCallOut` with no output. Taking the two entry states equal gives a single run's safety and postcondition.
--   - **Postcondition clauses.** `AbiReturn`: running at the return address with the entry `sp`, `x19`–`x29` and the low halves of `v8`–`v15` restored. `MemFrame fp`: memory outside `fp` unchanged (permission, VM metadata, byte).
--   - **The kernel.** Upstream's `Syscall.standard` lets a non-fixed `mmap` and `mremap` place memory anywhere, and the trace records the address, so the statements quantify over a deterministic kernel `k`: `KernelOk k` asks every transition of `k` to be one of `Syscall.standard`, and the result (`x0` and status) of an `mmap` (`x8 = 222`) or `mremap` (`x8 = 216`) to depend only on `PlacementView` (the registers Linux reads for these calls, `x0`–`x5` and `x8`; every permission and VM metadata; the physical budget; the process status). `kernelProgram k` runs user code under `k`.
-- source:
--   google-deepmind/code-verification, arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaef/arm64-semantics), generic per-call constant-time contracts over Arm64/Trusted/Process/Effects.lean and Linux/Effects.lean

import Definitions.hex_86.hex_10.Def_Arm64v080_Process_Semantics

/-!
# Relational constant-time contracts for calls inside a whole program

Vocabulary for statements about single calls inside a program on the trusted arm64-semantics
v0.80.0 model, as milestones towards upstream's whole-program statement
`Arm64.Process.ElfConstantTime`: if two runs enter a function in states that differ only in
secret places, then both reach the return safely, their constant-time traces agree, and at the
return they again differ only in secret places.

It uses only the trusted v0.80.0 definitions: the machine state `Arm64.State`, the step relation
`Arm64.Step`, the per-step effects `Arm64.stepEffects`, the projection `Arm64.ctTraceEquiv`, and
demonic reachability `Arm64.StepReachesTrace`. Nothing here names a particular executable: a
mission instantiates the contract with its own loaded-image predicate, environment, return sites
and caller code (`CtCallOut`'s parameters).

- `Secrets`: the places whose contents may differ between the two runs: general registers, the low
  and high halves of the SIMD/FP registers (AAPCS64 preserves only the low halves of `v8`–`v15`),
  the condition flags, and memory bytes.
- `LowEq S s₁ s₂`: the two states agree everywhere except at the contents of `S`. Memory
  permissions and VM metadata always agree. Standard input agrees in length only, and the output
  trace agrees with written byte values erased: secrets are read from standard input, and the
  output may contain secrets.
- `CallStop s₀ s`: the first return of a call entered at `s₀` (the return address `x30` with the
  entry stack pointer), or the end of the process.
- `RunTo prog stop s s' tr`: a run from `s` to the first state `s'` where `stop` holds, with its
  effect trace.
- `CtRun Loaded prog entry stop Pre secIn secOut Post`: the contract, for a run from `entry` to
  `stop`, with a public output both runs share; `CtCallOut` (stop at the return) and `CtCall` (no
  output) are the forms per-function contracts use.
- `KernelOk k`, `kernelProgram k`: a deterministic Linux kernel within upstream's
  `Syscall.standard`, whose memory placements depend only on public state.
-/

namespace Arm64Ct

open Arm64

/-! ## Secret places and low equivalence -/

/-- The places of a machine state whose contents may differ between the two runs. -/
structure Secrets where
  /-- General registers `x0`–`x30` (index `31` names `xzr`, which holds no value). -/
  regs : BitVec 5 → Prop
  /-- The low 64 bits of the SIMD/FP registers `v0`–`v31`. -/
  vlo : BitVec 5 → Prop
  /-- The high 64 bits of the SIMD/FP registers `v0`–`v31`. -/
  vhi : BitVec 5 → Prop
  /-- The condition flags `NZCV`. -/
  flags : Prop
  /-- Memory bytes (their values; permissions and VM metadata are never secret). -/
  mem : BitVec 64 → Prop

namespace Secrets

/-- Nothing is secret. -/
def none : Secrets where
  regs _ := False
  vlo _ := False
  vhi _ := False
  flags := False
  mem _ := False

/-- Places secret in `S` or in `T`. -/
def union (S T : Secrets) : Secrets where
  regs i := S.regs i ∨ T.regs i
  vlo i := S.vlo i ∨ T.vlo i
  vhi i := S.vhi i ∨ T.vhi i
  flags := S.flags ∨ T.flags
  mem a := S.mem a ∨ T.mem a

/-- Every place secret in `S` is secret in `T`. -/
def Sub (S T : Secrets) : Prop :=
  (∀ i, S.regs i → T.regs i) ∧ (∀ i, S.vlo i → T.vlo i) ∧ (∀ i, S.vhi i → T.vhi i) ∧
  (S.flags → T.flags) ∧ (∀ a, S.mem a → T.mem a)

/-- Only the memory bytes `M` are secret. -/
def memOnly (M : BitVec 64 → Prop) : Secrets :=
  { none with mem := M }

/-- `S` without the memory bytes `M`. -/
def minusMem (S : Secrets) (M : BitVec 64 → Prop) : Secrets :=
  { S with mem := fun a => S.mem a ∧ ¬ M a }

/-- Where a call may leave secrets, by AAPCS64, beyond its caller's secrets `S` and the memory
`M` it writes secrets to: the caller-saved general registers `x0`–`x18` except those in `pubRet`
(the results the contract makes public), the low halves of `v0`–`v7` and `v16`–`v31`, the high
halves of all SIMD/FP registers, and the flags. -/
def afterCall (S : Secrets) (pubRet : BitVec 5 → Prop) (M : BitVec 64 → Prop) : Secrets where
  regs i := S.regs i ∨ (i.toNat ≤ 18 ∧ ¬ pubRet i)
  vlo i := S.vlo i ∨ ¬ (8 ≤ i.toNat ∧ i.toNat ≤ 15)
  vhi _ := True
  flags := True
  mem a := S.mem a ∨ M a

end Secrets

/-- The stack bytes from `lo` up to, not including, the stack pointer `sp`: the scratch space a
call may use below its entry stack pointer. -/
def stackBelow (lo sp : BitVec 64) (a : BitVec 64) : Prop :=
  lo.toNat ≤ a.toNat ∧ a.toNat < sp.toNat

/-- A trace event with its written byte value erased. -/
def eraseEvent : TraceEvent → TraceEvent
  | .writeByte st _ => .writeByte st 0#8
  | e => e

/-- The operating-system state agrees in the two runs, except for the contents of standard input
(only its length agrees) and the values of written bytes in the output trace. -/
def OsLowEq (o₁ o₂ : LinuxOsState) : Prop :=
  o₁.brkStart = o₂.brkStart ∧
  o₁.brk = o₂.brk ∧
  o₁.fs.entries = o₂.fs.entries ∧
  o₁.fs.fds = o₂.fs.fds ∧
  o₁.fs.stdin.length = o₂.fs.stdin.length ∧
  o₁.trace.map eraseEvent = o₂.trace.map eraseEvent ∧
  o₁.sigActions = o₂.sigActions ∧
  o₁.sigAltStack = o₂.sigAltStack ∧
  o₁.sigMask = o₂.sigMask ∧
  o₁.sigPending = o₂.sigPending ∧
  o₁.physMemAvail = o₂.physMemAvail

/-- Two machine states agree everywhere except at the contents of the secret places `S`:
registers outside `S.regs`, the low and high halves of SIMD/FP registers outside `S.vlo` and `S.vhi`, the flags unless `S.flags`, the
bytes outside `S.mem`; and always the stack pointer, the program counter, every memory permission
and VM metadata, `TPIDR_EL0`, `FPSR`, `PSTATE.DIT`, the store-exclusive failure schedule, the
status, and the operating-system state up to `OsLowEq`. -/
def LowEq (S : Secrets) (s₁ s₂ : State) : Prop :=
  (∀ i, ¬ S.regs i → s₁.regs.read i = s₂.regs.read i) ∧
  (∀ i, ¬ S.vlo i → (s₁.vregs.read i).extractLsb' 0 64 = (s₂.vregs.read i).extractLsb' 0 64) ∧
  (∀ i, ¬ S.vhi i → (s₁.vregs.read i).extractLsb' 64 64 = (s₂.vregs.read i).extractLsb' 64 64) ∧
  (¬ S.flags → s₁.pstate = s₂.pstate) ∧
  (∀ a, s₁.mem.perm a = s₂.mem.perm a) ∧
  (∀ a, s₁.mem.vmMeta a = s₂.mem.vmMeta a) ∧
  (∀ a, ¬ S.mem a → s₁.mem.read8 a = s₂.mem.read8 a) ∧
  s₁.sp = s₂.sp ∧
  s₁.pc = s₂.pc ∧
  s₁.tpidrEl0 = s₂.tpidrEl0 ∧
  s₁.fpsr = s₂.fpsr ∧
  s₁.dit = s₂.dit ∧
  s₁.exclFails = s₂.exclFails ∧
  s₁.status = s₂.status ∧
  OsLowEq s₁.os s₂.os

/-! ## Runs of a call -/

/-- The process has ended: exited or killed by a signal. -/
def Terminated (s : State) : Prop :=
  (∃ code, s.status = .Exited code) ∨ (∃ sig, s.status = .Signaled sig)

/-- Where a call entered at `s₀` stops: running at the return address `x30` of `s₀` with the stack
pointer of `s₀`, or the process has ended (a call to `exit`, or a fatal signal). -/
def CallStop (s₀ s : State) : Prop :=
  (s.status = .Running ∧ s.pc = s₀.regs.read 30 ∧ s.sp = s₀.sp) ∨ Terminated s

/-- A run of `prog` from `s` to the first state `s'` satisfying `stop`, with the effects `tr` its
steps emit (`stepEffects`, as in the trusted `StepsTrace`). No earlier state satisfies `stop`. -/
inductive RunTo (prog : Program) (stop : State → Prop) : State → State → List Effect → Prop where
  | here {s : State} (h : stop s) : RunTo prog stop s s []
  | step {s₁ s₂ s₃ : State} {tr : List Effect}
      (hcont : ¬ stop s₁) (hstep : Step prog s₁ s₂) (hrest : RunTo prog stop s₂ s₃ tr) :
      RunTo prog stop s₁ s₃ (stepEffects prog s₁ s₂ ++ tr)

/-! ## Address ranges and mappings -/

/-- The address `a` lies in `[base, base + len)`. -/
def InRange (base : BitVec 64) (len : Nat) (a : BitVec 64) : Prop :=
  base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + len

/-- The byte at `a` is mapped readable and writable, and not lazy-free (`MADV_FREE`): loads of
it do not fault (`canRead`) and stores leave its VM metadata unchanged. -/
def IsRw (m : Memory) (a : BitVec 64) : Prop :=
  m.perm a = some Perm.rw ∧ m.metaReadable a = true

/-- The byte at `a` is mapped readable and not lazy-free: loads of it do not fault (`canRead`). -/
def IsReadable (m : Memory) (a : BitVec 64) : Prop :=
  (∃ p, m.perm a = some p ∧ p.r = true) ∧ m.metaReadable a = true

/-! ## The contract -/

/-- The relational constant-time contract of the code at `entry`, run until `stop`, indexed by a
public parameter `p` (the public arguments and addresses), with a public output `w`.

For all `p` and two running entry states `s₁ s₂` at `entry`, both with the program's image
loaded (`Loaded`) and neither already a stop state (for a call: its return address is not
its entry), that satisfy `Pre p` and agree outside `secIn p`:
- every run from `s₁` reaches a state where `stop s₁` holds, without faulting, halting, getting
  stuck, running out of memory or diverging (demonic reachability, as in the trusted
  `ProcessRunsTo`);
- for every run from `s₁` and every run from `s₂` to their first `stop` state, the two effect
  traces are constant-time equivalent (`ctTraceEquiv`: no `.varTime` event and equal projections),
  and there is one public output `w` such that the two stop states agree outside
  `secOut p w s₁ s₁'` and both runs satisfy `Post p w`; `Loaded` still holds at both stop
  states.

The output `w` is shared by the two runs: it carries what the call makes public that a later call
needs as its own public parameter, so that a caller can continue both runs with one parameter. The secret places after
the call may depend on `w` and on the first run's entry and stop states: a call that stores a
secret into a block it allocates can name that block by its returned address.

Since `s₁` and `s₂` play symmetric roles, taking them equal gives the single run's safety,
termination and postcondition. -/
def CtRun (Loaded : State → Prop) (prog : Program) (entry : BitVec 64)
    (stop : State → State → Prop) {P W : Type}
    (Pre : P → State → Prop) (secIn : P → Secrets) (secOut : P → W → State → State → Secrets)
    (Post : P → W → State → State → Prop) : Prop :=
  ∀ p s₁ s₂,
    s₁.pc = entry → s₁.status = .Running → Loaded s₁ → Loaded s₂ →
    ¬ stop s₁ s₁ → ¬ stop s₂ s₂ →
    Pre p s₁ → Pre p s₂ → LowEq (secIn p) s₁ s₂ →
    StepReachesTrace prog (fun s _ => stop s₁ s) s₁ [] ∧
    ∀ s₁' s₂' tr₁ tr₂,
      RunTo prog (stop s₁) s₁ s₁' tr₁ →
      RunTo prog (stop s₂) s₂ s₂' tr₂ →
      ctTraceEquiv tr₁ tr₂ ∧ Loaded s₁' ∧ Loaded s₂' ∧
      ∃ w, LowEq (secOut p w s₁ s₁') s₁' s₂' ∧ Post p w s₁ s₁' ∧ Post p w s₂ s₂'

/-- Every state of a run of a call entered at `t`, up to its first return, has the stack pointer
at or below the entry stack pointer (the call never pops more than it pushed) and is not running
code in `Outer` (the code of the program's top-level loop, which a callee never runs). A caller
needs this to cut its own run at the call: no state of the callee's run is then a stop of the
caller, neither the caller's return (above the callee's entry `sp` when the caller has a frame)
nor one of the loop's heads. -/
def StaysNested (Outer : BitVec 64 → Prop) (prog : Program) (t : State) : Prop :=
  ∀ v tr, RunTo prog (CallStop t) t v tr →
    RunTo prog (fun u => CallStop t u ∨ t.sp.toNat < u.sp.toNat ∨ Outer u.pc) t v tr

/-- `CtRun` for a function call: the run stops at the call's first return (`CallStop`), and no
state before it has the stack pointer above the entry one or runs `Outer` (`StaysNested`). The
call is entered as the program's callers enter it: in the environment `Env`, with a 16-byte
aligned stack pointer (AAPCS64), the return address one of `retSites`, and `PSTATE.DIT` set; it
leaves `PSTATE.DIT` unchanged and keeps the environment (`Kept`, from the entry state to the
return state). -/
def CtCallOut (Loaded Env : State → Prop) (Kept : State → State → Prop)
    (retSites : List (BitVec 64)) (Outer : BitVec 64 → Prop)
    (prog : Program) (entry : BitVec 64) {P W : Type}
    (Pre : P → State → Prop) (secIn : P → Secrets) (secOut : P → W → State → State → Secrets)
    (Post : P → W → State → State → Prop) : Prop :=
  let Pre' := fun p s =>
    Env s ∧ s.dit = true ∧ s.sp.toNat % 16 = 0 ∧ s.regs.read 30 ∈ retSites ∧ Pre p s
  CtRun Loaded prog entry CallStop Pre' secIn secOut
    (fun p w s₀ s => Kept s₀ s ∧ s.dit = s₀.dit ∧ Post p w s₀ s) ∧
  ∀ p s, s.pc = entry → s.status = .Running → Loaded s → ¬ CallStop s s → Pre' p s →
    StaysNested Outer prog s

/-- `CtCallOut` without a public output. -/
def CtCall (Loaded Env : State → Prop) (Kept : State → State → Prop)
    (retSites : List (BitVec 64)) (Outer : BitVec 64 → Prop)
    (prog : Program) (entry : BitVec 64) {P : Type}
    (Pre : P → State → Prop) (secIn : P → Secrets) (secOut : P → State → State → Secrets)
    (Post : P → State → State → Prop) : Prop :=
  CtCallOut (W := Unit) Loaded Env Kept retSites Outer prog entry Pre secIn
    (fun p _ s₀ s => secOut p s₀ s) (fun p _ s₀ s => Post p s₀ s)

/-! ## Clauses for postconditions -/

/-- The call returned to its caller under the AAPCS64 procedure call standard: the process is
running at the return address with the entry stack pointer, and the callee-saved registers
`x19`–`x29` and the low 64 bits of `v8`–`v15` hold their entry values. -/
def AbiReturn (s₀ s : State) : Prop :=
  s.status = .Running ∧ s.pc = s₀.regs.read 30 ∧ s.sp = s₀.sp ∧
  (∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 → s.regs.read i = s₀.regs.read i) ∧
  (∀ i : BitVec 5, 8 ≤ i.toNat → i.toNat ≤ 15 →
    (s.vregs.read i).extractLsb' 0 64 = (s₀.vregs.read i).extractLsb' 0 64)

/-- Memory outside `fp` (the call's footprint) is unchanged: same permission, VM metadata and
byte. -/
def MemFrame (fp : BitVec 64 → Prop) (s₀ s : State) : Prop :=
  ∀ a, ¬ fp a →
    s.mem.perm a = s₀.mem.perm a ∧ s.mem.vmMeta a = s₀.mem.vmMeta a ∧
    s.mem.read8 a = s₀.mem.read8 a

/-- Memory permissions and VM metadata of the addresses `A` are unchanged (so a caller's stack and
buffers stay mapped as they were, whatever bytes the call wrote there). -/
def PermKept (A : BitVec 64 → Prop) (s₀ s : State) : Prop :=
  ∀ a, A a → s.mem.perm a = s₀.mem.perm a ∧ s.mem.vmMeta a = s₀.mem.vmMeta a

/-! ## A deterministic kernel

Upstream's syscall relation `Syscall.standard` lets a non-fixed `mmap` return any free range
(`execMmapRel`: `∃ base, ValidMmapAddr …`), and lets `mremap` fail spuriously or move anywhere
(`execMremapRel`). The trace records the returned address (`svcObs`) and every later access to the
mapping, so with `Program.pureMem` two executions of the same input can have different traces, and
`ElfConstantTime` fails for any program that maps memory this way (mallocng does). Real Linux
places a mapping by the address-space layout and a per-process random base, so it is one
deterministic kernel per base. The goal and the per-call contracts are stated for every
deterministic kernel whose placements depend only on the call's registers, the layout, the
physical memory budget and the process status, never on the bytes in memory. -/

/-- `s` is at a supervisor call that places memory: `mmap` (`x8 = 222`) or `mremap` (`x8 = 216`). -/
def AtPlacementCall (s : State) : Prop :=
  s.regs.read 8 = 222#64 ∨ s.regs.read 8 = 216#64

/-- Two states agree on everything a kernel may use to place a mapping: the system call's
argument registers `x0`–`x5` and its number `x8` (the registers Linux reads), every memory
permission and VM metadata, the physical memory budget, and the process status (a real kernel is
only asked about running processes). -/
def PlacementView (s₁ s₂ : State) : Prop :=
  (∀ i : BitVec 5, (i.toNat ≤ 5 ∨ i.toNat = 8) → s₁.regs.read i = s₂.regs.read i) ∧
  (∀ a, s₁.mem.perm a = s₂.mem.perm a) ∧
  (∀ a, s₁.mem.vmMeta a = s₂.mem.vmMeta a) ∧
  s₁.physMemAvail = s₂.physMemAvail ∧
  s₁.status = s₂.status

/-- A deterministic Linux kernel: every supervisor call takes a transition of upstream's
`Syscall.standard`, and a placing call's result (the returned register `x0` and the status)
depends only on its `PlacementView`. -/
def KernelOk (k : State → State) : Prop :=
  (∀ s, Syscall.standard s (k s)) ∧
  (∀ s₁ s₂, AtPlacementCall s₁ → PlacementView s₁ s₂ →
    (k s₁).regs.read 0 = (k s₂).regs.read 0 ∧ (k s₁).status = (k s₂).status)

/-- The program running user code under the deterministic kernel `k`. Its executions are
executions of upstream's `Program.pureMem` (`KernelOk` puts every transition of `k` in
`Syscall.standard`). -/
def kernelProgram (k : State → State) : Program :=
  Program.pureWithSvc (SvcRel.ofFn k)

end Arm64Ct


