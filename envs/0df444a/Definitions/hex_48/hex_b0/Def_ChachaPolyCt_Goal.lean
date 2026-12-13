-- Prove2me | Definitions.hex_48.hex_b0.Def_ChachaPolyCt_Goal
-- name    : ChachaPolyCt_Goal
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-13T15:27:29.443295+00:00
-- url     : https://prove2.me/theorems/48b00ca7-9275-517b-9dcd-7700ff00095e
-- title:
--   The goal's precondition and public view for the script driver (ctPre, ctPub, Goal)
-- statement:
--   The objects the goal is stated with; the property itself is upstream's trusted `Arm64.Process.ElfConstantTime` (`Arm64/Trusted/Process/Effects.lean`, arm64-semantics v0.80.0).
--   - **Public view.** `ctPub i` (`CtPub`): the command line, the environment, the executed file name, the initial files and directories, the kernel's initialization choices (`ProcessInit`), the length of standard input, and `verdicts` of the script (bundle `ChachaPolyCt_Script`), the accept/reject outcome of each authenticating call. Only the contents of standard input are outside it.
--   - **Precondition.** `ctPre i`: the inputs are valid Linux `execve` inputs (upstream's trusted `ProcessInputs.Valid`: argument and environment limits, the stack's size and placement, the auxiliary vector, the files), the loader accepts them (`scriptImg.loadState` succeeds; `scriptImg` is what `ElfImage.parse scriptElf` gives, statement [`scriptElf_parse`](https://prove2.me/theorems/6f6c4297-cde4-57f5-b86c-e300efa02af0)), `argv` is non-empty, physical memory covers `budgetPhys` of the script plus `heapInitReserve` and the allocator's reserve `vaReserveBytes`, the address-space bound `HeapVaFits` holds for the script's budget over the start mappings (`startIntervals = 8` intervals, `startBytes` = 1 MiB plus the stack), and the stack covers `stackImageBound` (the `execve` image: strings, pointers, 64 KiB for the auxiliary vector and alignment) plus `driverStackNeed` = 1 MiB.
--   - **Non-vacuity.** `ScriptFits args`: no zero byte in any token, Linux's argument limits (each token under `MAX_ARG_STRLEN`, `scriptArgBytes` within `argLimit STACK_SIZE_MAX`), `HeapVaFits` with the largest stack (`STACK_SIZE_MAX`), and the stack image of `"script" :: args` plus `driverStackNeed` and a page within it.
--   - **`Goal`.** A kernel with `KernelOk` exists; for every such `k`, `ElfConstantTime scriptElf ctPre ctPub (kernelProgram k)`; and every script with `ScriptFits` is the `argv.tail` of some input meeting `ctPre`.
--
--   `driverStackNeed`, `startIntervals`, `startBytes` and the 64 KiB in `stackImageBound` are the mission's own bounds, chosen above what the driver was measured to use.
-- source:
--   google-deepmind/code-verification, arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaef/arm64-semantics), ElfConstantTime (Arm64/Trusted/Process/Effects.lean) for the driver

import Definitions.hex_0a.hex_70.Def_Arm64v080_Process_Effects
import Definitions.hex_ee.hex_c0.Def_ChachaPolyCt_Elf
import Definitions.hex_8e.hex_b0.Def_ChachaPolyCt_Budget
import Definitions.hex_24.hex_9d.Def_ChachaPolyCt_Calls

/-!
# The goal: the script driver runs in constant time

The driver `scriptElf` reads a public script of BoringSSL ChaCha20-Poly1305 / XChaCha20-Poly1305
API calls from its command line (`argv[1..]`, the script language of `Def_ChachaPolyCt_Script`) and
all secret data (keys, nonces, additional data, plaintexts, ciphertexts, tags) from standard input.
Any program that calls those functions in some order with public lengths is such a script.

The statement is upstream's trusted whole-program constant-time property `ElfConstantTime`
(arm64-semantics v0.80.0, `Process/Effects.lean`): every input meeting `ctPre` runs to its end
safely, and any two inputs meeting `ctPre` with the same public view `ctPub` have constant-time
equivalent effect traces (no `.varTime` event, equal `ctTrace?` projections).

- `ctPub`: everything but the contents of standard input: the command line, environment and
  executed file name, the initial files and directories, the kernel's initialization choices
  (auxiliary vector, stack geometry, physical memory, store-exclusive schedule), the length of
  standard input, and the verdicts of the script's authenticating calls (`verdicts`): whether each
  `open`-type call accepts is public, as it is to anyone who sees whether a message was accepted.
- `ctPre`: the inputs are valid Linux `execve` inputs (upstream's trusted `ProcessInputs.Valid`,
  the default precondition of upstream's whole-program statements), the loader accepts them, and
  there is enough memory: the physical memory, the address space and the stack cover what the
  script can use, as functions of the public script (`budgetPhys` …, `Def_ChachaPolyCt_Budget`).
- The kernel: upstream's syscall relation lets a non-fixed `mmap` or a `mremap` place memory
  anywhere, nondeterministically, and the trace records the address, so the statement is made for
  every deterministic kernel `k` whose placements depend only on the call's registers, the address-space
  layout, the physical budget and the process status (`KernelOk`), with `prog := kernelProgram k`; and such a kernel
  exists. The other calls the driver makes (`read`, `write`, `exit`) are functions in upstream's
  model already.
- Non-vacuity: every script within the memory bounds and Linux's argument limits, without zero
  bytes in its tokens, has an input meeting `ctPre`.
-/

namespace ChachaPolyCt

open Arm64 Arm64.Process

/-- The public view of an input. -/
structure CtPub where
  argv : List (List (BitVec 8))
  envp : List (List (BitVec 8))
  execfn : List (BitVec 8)
  files : List (String × List (BitVec 8))
  dirs : List String
  init : ProcessInit
  stdinLen : Nat
  verdicts : List Bool

/-- The public view: all inputs except the contents of standard input, plus its length and the
script's verdicts. -/
def ctPub (i : ProcessInputs) : CtPub where
  argv := i.argv
  envp := i.envp
  execfn := i.execfn
  files := i.files
  dirs := i.dirs
  init := i.init
  stdinLen := i.stdin.length
  verdicts := verdicts i.argv.tail i.stdin

/-- Bytes the `execve` image takes at the top of the stack, bounded above: the strings of `argv`,
`envp` and the file name with their terminators, a pointer per string, and 64 KiB for the auxiliary
vector, the random bytes and alignment. -/
def stackImageBound (argv envp : List (List (BitVec 8))) (execfn : List (BitVec 8)) : Nat :=
  ((argv ++ envp).map fun a => a.length + 9).sum + execfn.length + 1 + 2 ^ 16

/-- Stack bytes the driver may use below the `execve` image (ours; measured use is under 3% of
it). -/
def driverStackNeed : Nat := 2 ^ 20

/-- Mapped intervals and bytes at `main`'s entry, bounded above: the four loaded segments, the
loader's small mapping and the stack (`stackSize` bytes). -/
def startIntervals : Nat := 8
def startBytes (stackSize : Nat) : Nat := 2 ^ 20 + stackSize

/-- The precondition: the inputs are valid (`ProcessInputs.Valid`), the loader accepts them,
`argv[0]` exists, and physical memory, address space and stack cover the script's budget. -/
def ctPre (i : ProcessInputs) : Prop :=
  i.Valid ∧
  (∃ s0, scriptImg.loadState i = .ok s0) ∧
  i.argv ≠ [] ∧
  budgetPhys i.argv.tail + heapInitReserve + vaReserveBytes (budgetCount i.argv.tail) ≤
    i.init.physMemAvail ∧
  HeapVaFits (budgetR i.argv.tail) (budgetCount i.argv.tail) (budgetBytes i.argv.tail)
    startIntervals (startBytes i.init.stackSize) ∧
  stackImageBound i.argv i.envp i.execfn + driverStackNeed ≤ i.init.stackSize

/-- The bytes Linux charges against its argument limit (upstream's `argBytes`) for the command
line `"script" :: args`, an empty environment and an empty file name. -/
def scriptArgBytes (args : List Bytes) : Nat :=
  1 + ((asciiBytes "script").length + 1) + (args.map fun a => a.length + 1).sum +
    8 * (args.length + 1)

/-- A script within Linux's argument limits and the bounds the largest stack allows, without zero
bytes in its tokens. -/
def ScriptFits (args : List Bytes) : Prop :=
  (∀ a ∈ args, ∀ b ∈ a, b ≠ 0#8) ∧
  (∀ a ∈ args, a.length + 1 ≤ MAX_ARG_STRLEN) ∧
  scriptArgBytes args ≤ argLimit STACK_SIZE_MAX ∧
  HeapVaFits (budgetR args) (budgetCount args) (budgetBytes args) startIntervals
    (startBytes STACK_SIZE_MAX) ∧
  stackImageBound (asciiBytes "script" :: args) [] [] + driverStackNeed + Arm64.Obj.pageSize ≤
    STACK_SIZE_MAX

/-- **Goal.** A deterministic kernel exists; under every one, the driver is constant time in
upstream's sense; and every script that fits has an input meeting the precondition. -/
def Goal : Prop :=
  (∃ k, KernelOk k) ∧
  (∀ k, KernelOk k → ElfConstantTime scriptElf ctPre ctPub (kernelProgram k)) ∧
  (∀ args, ScriptFits args → ∃ i, ctPre i ∧ i.argv.tail = args)

end ChachaPolyCt


