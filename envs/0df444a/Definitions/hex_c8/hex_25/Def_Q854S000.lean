-- Prove2me | Definitions.hex_c8.hex_25.Def_Q854S000
-- name    : Q854S000
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T18:44:11.421971+00:00
-- url     : https://prove2.me/theorems/c825b4b6-97c4-5fd0-80fd-f171c60b1e6a
-- title:
--   Definitions bundle Q854S000
-- statement:
--   A definitions bundle of the split of the formal proof of `ChachaPolyCt.startOk_and_exitOk_v2`, carved for this platform from the Lean development *Machine-code proof of startup and exit (startOk_and_exitOk_v2) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (symbolic execution of musl's static startup and exit path in the driver binary on the arm64-semantics v0.80.0 model). The declarations and their proofs are that development's. It formalizes the milestone ChachaPolyCt.startOk_and_exitOk_v2 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 62 declarations of that development: 47 definitions and 15 inductive types or structures. The definitions and types are `Q770.A`, `Q770.AfterAux`, `Q770.Base`, `Q770.Bnds`, `Q770.Code`, `Q770.Dat`, `Q770.Entry`, `Q770.Env`, `Q770.F`, `Q770.Final`, `Q770.FinalState`, `Q770.Foot`, `Q770.Got`, `Q770.Hdr`, `Q770.Inv`, `Q770.J`, `Q770.Keep`, `Q770.Loaded`, `Q770.Low`, `Q770.Mz`, `Q770.NStop`, `Q770.NoVar`, `Q770.OK`, `Q770.Others`, `Q770.Others20`, `Q770.Out`, `Q770.P`, `Q770.Reach`, `Q770.Run`, `Q770.Runs`, `Q770.Saved`, `Q770.SingleStart`, `Q770.St`, `Q770.Stk`, `Q770.Stop`, `Q770.Unt`, `Q770.Unt2`, `Q770.argvB`, `Q770.auxPairs`, `Q770.auxW` and 22 more.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Q770.Common`, `Q770.ExitOk`, `Q770.Start1`, `Q770.Start10`, `Q770.Start11`, `Q770.Start12`, `Q770.Start14`, `Q770.Start15`, `Q770.Start16`, `Q770.Start2`, `Q770.Start3`, `Q770.Start4`, `Q770.Start5`, `Q770.Start6`, `Q770.Start7`, `Q770.Start8`, `Q770.Start9`, `Q770.StartBase`, `Q770.StartRel`, `Q770.SysStep`.
--
--   **Imports.** It imports the published bundles `Def_Arm64v080Ct_Lib`, `Def_ChachaPolyCt_Calls`, `Def_ChachaPolyCt_Driver`, `Def_ChachaPolyCt_ErrQ`, `Def_ChachaPolyCt_Heap`, `Def_ChachaPolyCt_Heap_v2`, `Def_ChachaPolyCt_Ossl`, `Def_ChachaPolyCt_Sys` and `Def_ChachaPolyCt_Sys_v2`.
--
--   **Imported by** (directly, in this split): the bundles `Q854S001` and `Q854S003`.
-- source:
--   the submitter, written with Claude (symbolic execution of musl's static startup and exit path in the driver binary on the arm64-semantics v0.80.0 model), Machine-code proof of startup and exit (startOk_and_exitOk_v2) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved; ported: q807's startup/exit development, ported to the heap-repair (_v2) statements and the published instance layer; after the milestone ChachaPolyCt.startOk_and_exitOk_v2 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64; definitions carved from that development

import Std.Tactic.BVDecide
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_24.hex_9d.Def_ChachaPolyCt_Calls
import Definitions.hex_2c.hex_e3.Def_ChachaPolyCt_Driver
import Definitions.hex_5d.hex_be.Def_ChachaPolyCt_ErrQ
import Definitions.hex_b8.hex_ab.Def_ChachaPolyCt_Heap
import Definitions.hex_11.hex_1a.Def_ChachaPolyCt_Heap_v2
import Definitions.hex_6c.hex_4f.Def_ChachaPolyCt_Ossl
import Definitions.hex_44.hex_4c.Def_ChachaPolyCt_Sys
import Definitions.hex_9b.hex_fb.Def_ChachaPolyCt_Sys_v2

section
-- module Solutions.Q854S.Q770.Common
/-!
# Shared lemmas for M3 and M5 (q770): determinism, runs, instruction fetch
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

/-! ## Instruction fetch from `ImageLoaded` -/

/-- The code segment as `m` holds it. Preserved by every write outside `[0x1001000, 0x100f000)`. -/
noncomputable abbrev Code (m : Memory) : Prop := Arm64Ct.CodeAt m 0x1001000#64 scriptElfAt 0xe000

end Q770
end

section
-- module Solutions.Q854S.Q770.SysStep
/-!
# Symbolic execution lemmas for the system-call and exit paths (q770)
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

/-! ## Memory -/

/-- `m` differs from `m₀` only in bytes of `F`; permissions and metadata are those of `m₀`. -/
noncomputable def Inv (F : BitVec 64 → Prop) (m₀ m : Memory) : Prop :=
  (∀ a, m.perm a = m₀.perm a) ∧ (∀ a, m.vmMeta a = m₀.vmMeta a) ∧
  (∀ a, ¬ F a → m.read8 a = m₀.read8 a)

/-! ## 64-bit loads after stores -/

/-! ## States -/

variable (k : State → State) (e : State)

/-- The stop of a nested run: the call's return, or a state above the entry stack pointer or in
`main` (`StaysNested`); the runs built here never meet the last two. -/
noncomputable def NStop (e u : State) : Prop := CallStop e u ∨ e.sp.toNat < u.sp.toNat ∨ InMain u.pc

/-- The run from `s`, stopping at the call's return (or at a non-nested state). -/
noncomputable abbrev Run (s s' : State) (tr : List Effect) : Prop :=
  RunTo (kernelProgram k) (NStop e) s s' tr

/-- The facts about the entry state every path uses. -/
structure Entry : Prop where
  run : e.status = .Running
  dit : e.dit = true
  ret : (e.regs.read 30).toNat < 0x100b000

/-! ## Instruction forms -/

end Q770
end

section
-- module Solutions.Q854S.Q770.ExitOk
/-!
# M5: `exit` on the driver binary (q770)
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Q770

/-! ## More instruction forms -/

/-! ## Flags, extensions and little-endian reads -/

/-! ## The path -/

/-- `rf` agrees with `r0` on the callee-saved registers other than `x19`, `x20`, `x29`, `x30`. -/
noncomputable def Others20 (rf r0 : BitVec 5 → BitVec 64) : Prop :=
  ∀ i : BitVec 5, 19 ≤ i.toNat → i ≠ 19 → i ≠ 29 → i ≠ 30 → i ≠ 20 → rf i = r0 i

/-! ## The contract -/

end Q770
end

section
-- module Solutions.Q854S.Q770.StartBase
/-!
# Framework for `StartOk_v2` (q770)

`StartOk_v2` is relational, but the two start states differ only in the contents of standard input,
which startup never touches. Here:

* `Runs k s t`: a run from `s` to `t` that is the same for every operating-system state
  `o` (so for every standard input), with a fixed trace free of `.varTime`;
* `Runs.step`, `Runs.setTid`: single instruction steps (the latter the only system call of startup);
* `startOk_of_single`: `StartOk_v2` follows from `SingleStart`, a statement about ONE run.
-/

open Arm64 Arm64.Process ChachaPolyCt

namespace Q770

noncomputable abbrev St := Arm64.State

/-- Replace the operating-system state. -/
noncomputable def setOs (o : LinuxOsState) (s : St) : St := { s with os := o }

/-- The stop predicate of startup. -/
noncomputable def Stop (s : St) : Prop := (s.status = .Running ∧ s.pc = mainAddr) ∨ Terminated s

noncomputable def NoVar (tr : List Effect) : Prop := ∀ e ∈ tr, e ≠ .varTime

/-- A run from `s` to `t` for every operating-system state: it prefixes any run of `t`. -/
noncomputable def Runs (k : St → St) (s t : St) : Prop :=
  ∃ tr, NoVar tr ∧ ∀ (o : LinuxOsState) (u : St) (tr' : List Effect),
    RunTo (kernelProgram k) Stop (setOs o t) u tr' →
    RunTo (kernelProgram k) Stop (setOs o s) u (tr ++ tr')

end Q770
end

section
-- module Solutions.Q854S.Q770.StartRel
/-!
# `StartOk_v2` reduces to a statement about one run (q770)
-/

open Arm64 Arm64.Process ChachaPolyCt

namespace Q770

/-- The statement about one run of startup that remains after the relational part. -/
noncomputable def SingleStart (k : St → St) : Prop :=
  ∀ (i : ProcessInputs) (s : St), ctPre i → scriptImg.loadState i = .ok s →
    ∃ t, Runs k s t ∧ t.os = s.os ∧ Stop t ∧ ImageLoaded t ∧ MainEntry_v2 (ctPub i) s t

end Q770
end

section
-- module Solutions.Q854S.Q770.Start1
/-!
# Startup (q770): symbolic-execution framework

`sx`: one instruction of a `Runs`; `ex_*`: the effect of each instruction form on `mk`.
`A n` is the address `n`.
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

/-! ## Instructions that commute with the operating-system state and are not variable-time -/

/-! ## Addresses -/

noncomputable def A (n : Nat) : BitVec 64 := BitVec.ofNat 64 n

/-! ## The program counter -/

noncomputable def P (o : Nat) : BitVec 64 := BitVec.ofNat 64 (0x1001000 + o)

/-! ## One step -/

/-! ## Instruction forms -/

/-! ## Flags of a comparison -/

end Q770
end

section
-- module Solutions.Q854S.Q770.Start2
/-!
# Startup (q770): memory

`Base B T m0`: what startup needs of the loaded memory `m0` (stack `[B, T)`, startup frames in
`[B, B+4096)`). `OK B m0 m`: `m` differs from `m0` only in the startup footprint.
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

/-- The bytes startup writes. -/
noncomputable def Foot (B a : Nat) : Prop :=
  (B ≤ a ∧ a < B + 4096) ∨ (0x1010f68 ≤ a ∧ a < 0x1010f6c) ∨ (0x1010f78 ≤ a ∧ a < 0x1011000) ∨
  (0x1011080 ≤ a ∧ a < 0x1011218)

noncomputable def F (B : Nat) : BitVec 64 → Prop := fun a => Foot B a.toNat

noncomputable def OK (B : Nat) (m0 m : Memory) : Prop := Inv (F B) m0 m

structure Base (B T : Nat) (m0 : Memory) : Prop where
  lo : 2 ^ 38 ≤ B
  fr : B + 4096 ≤ T
  hi : T ≤ 2 ^ 48
  rw : ∀ a, (0x100f000 ≤ a ∧ a < 0x1012000) ∨ (B ≤ a ∧ a < T) → IsRw m0 (A a)
  ro : ∀ a, 0x1000000 ≤ a → a < 0x1001000 →
    IsReadable m0 (A a) ∧ m0.read8 (A a) = scriptElfAt (a - 0x1000000)
  code : Code m0

variable {B T : Nat} {m0 m : Memory}

/-! ## Reads after writes -/

/-- `m'` agrees with `m` outside `[lo, lo + n)`. -/
noncomputable def Out (lo n : Nat) (m m' : Memory) : Prop :=
  ∀ a, a < 2 ^ 64 → a < lo ∨ lo + n ≤ a → m'.read8 (A a) = m.read8 (A a)

/-! The forms the simplifier uses. -/

/-! ## Reads of the loaded memory preserved by `OK` -/

end Q770
end

section
-- module Solutions.Q854S.Q770.Start3
/-!
# Startup (q770): the loaded state
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

/-! ## Strings on the initial stack -/

noncomputable def strBytes (l : List (List (BitVec 8))) : List (BitVec 8) := l.flatMap fun s => s ++ [0#8]

noncomputable def strLen (l : List (List (BitVec 8))) : Nat := (l.map fun s => s.length + 1).sum

noncomputable def strAddrs : Nat → List (List (BitVec 8)) → List Nat
  | _, [] => []
  | b, s :: l => b :: strAddrs (b + (s.length + 1)) l

/-! ## The layout -/

variable (i : ProcessInputs)

noncomputable def top : Nat := i.init.stackTop.toNat

noncomputable def upperRaw : Nat := 8 + strLen i.argv + strLen i.envp + (i.execfn.length + 1) + 8

/-- The base of the strings area (the `AT_RANDOM` bytes). -/
noncomputable def infoB : Nat := top i - (16 + alignUp16 (upperRaw i))

noncomputable def platA : Nat := infoB i + 16 + (alignUp16 (upperRaw i) - upperRaw i)

noncomputable def argvB : Nat := platA i + 8

noncomputable def envpB : Nat := argvB i + strLen i.argv

noncomputable def execA : Nat := envpB i + strLen i.envp

noncomputable def auxPairs : List (Nat × Nat) :=
  [(3, 0x1000040), (4, 56), (5, 8), (6, 4096), (7, 0), (8, 0), (9, 0x10016c0),
   (11, i.init.auxv.uid.toNat), (12, i.init.auxv.euid.toNat), (13, i.init.auxv.gid.toNat),
   (14, i.init.auxv.egid.toNat), (15, platA i), (16, i.init.auxv.hwcap.toNat), (17, 100),
   (23, i.init.auxv.secure.toNat), (25, infoB i), (26, i.init.auxv.hwcap2.toNat), (31, execA i)] ++
  i.init.auxv.extra.map (fun p => (p.1.toNat, p.2.toNat))

noncomputable def headW : List Nat :=
  [i.argv.length] ++ strAddrs (argvB i) i.argv ++ [0] ++ strAddrs (envpB i) i.envp ++ [0]

noncomputable def auxW : List Nat := (auxPairs i ++ [(0, 0)]).flatMap fun (p : Nat × Nat) => [p.1, p.2]

noncomputable def rawW : List Nat := headW i ++ auxW i

noncomputable def words : List Nat := if (rawW i).length % 2 == 0 then rawW i else rawW i ++ [0]

noncomputable def sp0 : Nat := infoB i - 8 * (words i).length

noncomputable def tableB : List (BitVec 8) := (words i).flatMap fun w => Obj.bytesLE 8 (A w)

noncomputable def infoBytesL : List (BitVec 8) :=
  i.init.auxv.randomBytes ++ List.replicate (alignUp16 (upperRaw i) - upperRaw i) 0#8 ++
  [0x61#8, 0x61#8, 0x72#8, 0x63#8, 0x68#8, 0x36#8, 0x34#8, 0x00#8] ++ strBytes i.argv ++
  strBytes i.envp ++ (i.execfn ++ [0#8]) ++ List.replicate 8 0#8

noncomputable def stackBytes : List (BitVec 8) := tableB i ++ infoBytesL i

noncomputable def stackReg : Snapshot.Region := { start := A (sp0 i), perm := Perm.rw, bytes := stackBytes i }

noncomputable def botS : Nat := top i - i.init.stackSize

noncomputable def loadMem : Memory :=
  (⟨Snapshot.loadCellAt (scriptImg.segments ++ [stackReg i])⟩ : Memory).mapZero (A (botS i))
    i.init.stackSize

noncomputable def loaded : St :=
  { regs := RegFile.empty, vregs := VRegFile.empty, sp := A (sp0 i), pc := scriptImg.entry,
    pstate := PState.zero, mem := loadMem i, tpidrEl0 := 0#64, exclFails := i.init.exclFails,
    status := .Running,
    os := { brkStart := scriptImg.brkStart, brk := scriptImg.brkStart,
            physMemAvail := i.init.physMemAvail, fs := initFsState i, trace := [],
            sigMask := 0#64, sigPending := 0#64 } }

/-! ## What `ctPre` gives -/

structure Bnds (i : ProcessInputs) : Prop where
  topLe : top i ≤ 2 ^ 48
  botGe : 2 ^ 38 ≤ botS i
  size : i.init.stackSize ≤ 2 ^ 27
  sizeLe : i.init.stackSize ≤ top i
  low : botS i + 2 ^ 20 + 2 ^ 15 ≤ sp0 i
  le : sp0 i + 64 ≤ infoB i
  info : infoB i + 16 + alignUp16 (upperRaw i) = top i
  al : sp0 i % 16 = 0
  rnd : i.init.auxv.randomBytes.length = 16

/-! ## `loadState` -/


end Q770
end

section
-- module Solutions.Q854S.Q770.Start4
/-!
# Startup (q770): the loaded memory
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

variable (i : ProcessInputs)

/-! ## The loaded memory, region by region -/

variable {i}

/-- The base of the startup frames. -/
noncomputable def bs (i : ProcessInputs) : Nat := sp0 i - 4096

end Q770
end

section
-- module Solutions.Q854S.Q770.Start5
/-!
# Startup (q770): reachability, the system call, the initial stack and data
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

/-- Some state satisfying `Q` is reached. -/
noncomputable def Reach (k : St → St) (s : St) (Q : St → Prop) : Prop := ∃ t, Runs k s t ∧ Q t

/-! ## Reading words from bytes -/

/-! ## The initial stack -/

/-! ## The initial data -/

end Q770
end

section
-- module Solutions.Q854S.Q770.Start6
/-!
# Startup (q770), stage 1: `_start`, `__libc_start_main` up to `bl __init_libc`
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

/-! ## Memory that differs from the loaded one only in the startup frames -/

structure Stk (B : Nat) (m0 m : Memory) : Prop where
  ok : OK B m0 m
  out : Out B 4096 m0 m

/-! ## Stage 1 -/

end Q770
end

section
-- module Solutions.Q854S.Q770.Start7
/-!
# Startup (q770): `memset(aux, 0, 304)`
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

/-! ## Address arithmetic -/

/-! ## SIMD stores of zero -/

/-! ## Zeroed intervals -/

/-- `m` is `m1` with `[X, hi)` zeroed, nothing else outside `[X, X + 304)` changed. -/
structure Mz (B : Nat) (m0 m1 : Memory) (X hi : Nat) (m : Memory) : Prop where
  le : hi ≤ X + 304
  stk : Stk B m0 m
  out : Out X 304 m1 m
  zero : ∀ c, X ≤ c → c < hi → m.read8 (A c) = 0#8

/-! ## The `dc zva` loop -/

/-! ## `memset` -/

end Q770
end

section
-- module Solutions.Q854S.Q770.Start8
/-!
# Startup (q770): `__init_libc` up to the end of the `auxv` scan
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

/-! ## Bytes startup leaves as loaded -/

/-- The addresses `__init_libc` does not write. -/
noncomputable def Unt (B a : Nat) : Prop :=
  ¬ (B ≤ a ∧ a < B + 4096) ∧ ¬ (0x1010f80 ≤ a ∧ a < 0x1010f88) ∧
  ¬ (0x1010fa8 ≤ a ∧ a < 0x1010fb0) ∧ ¬ (0x1010fe8 ≤ a ∧ a < 0x1011000) ∧
  ¬ (0x1011080 ≤ a ∧ a < 0x1011088) ∧ ¬ (0x1011208 ≤ a ∧ a < 0x1011218)

noncomputable def Keep (P : Nat → Prop) (m0 m : Memory) : Prop :=
  ∀ a, a < 2 ^ 64 → P a → m.read8 (A a) = m0.read8 (A a)

/-! ## The `envp` scan -/

/-! ## The `auxv` scan -/

/-! ## From `__init_libc`'s entry to the end of the `auxv` scan -/

/-- The frame of `__init_libc` that its epilogue restores from. -/
structure Saved (C S n : Nat) (m : Memory) : Prop where
  lr : m.read64 (A (C + 8)) = P 0x9ddc
  x19 : m.read64 (A (C + 16)) = A (S + 8)
  x20 : m.read64 (A (C + 24)) = A n
  x21 : m.read64 (A (C + 32)) = P 0x704

structure AfterAux (B C S n a0 : Nat) (m0 : Memory) (AV : Nat) (F : Nat → Nat) (m : Memory) :
    Prop where
  ok : OK B m0 m
  keep : Keep (Unt B) m0 m
  saved : Saved C S n m
  auxv : m.read64 (A 0x1010f80) = A AV
  aux : ∀ j, j < 38 → m.read64 (A (C + 96 + 8 * j)) = A (F j)

end Q770
end

section
-- module Solutions.Q854S.Q770.Start9
/-!
# Startup (q770): `libc` fields and `__progname`
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

/-- The words `__init_libc`'s `libc` part reads from the loaded GOT. -/
structure Got (m0 : Memory) : Prop where
  environ : m0.read64 (A 0x100fe40) = A 0x1011080
  progFull : m0.read64 (A 0x100fe48) = A 0x1011210
  prog : m0.read64 (A 0x100fe50) = A 0x1011208

end Q770
end

section
-- module Solutions.Q854S.Q770.Start10
/-!
# Startup (q770): `static_init_tls`, `__copy_tls`, `__init_tp`
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

/-! ## The invariant during TLS set-up -/

/-- The addresses startup does not write. -/
noncomputable def Unt2 (B a : Nat) : Prop :=
  Unt B a ∧ ¬ (0x1010f68 ≤ a ∧ a < 0x1010f6c) ∧ ¬ (0x1010f78 ≤ a ∧ a < 0x1010f79) ∧
  ¬ (0x1010f90 ≤ a ∧ a < 0x1010fa8) ∧ ¬ (0x1011088 ≤ a ∧ a < 0x10110b8) ∧
  ¬ (0x1011100 ≤ a ∧ a < 0x1011108) ∧ ¬ (0x1011120 ≤ a ∧ a < 0x1011128) ∧
  ¬ (0x1011148 ≤ a ∧ a < 0x1011150) ∧ ¬ (0x1011160 ≤ a ∧ a < 0x1011168) ∧
  ¬ (0x10111f0 ≤ a ∧ a < 0x1011208)

structure J (B C : Nat) (m0 m1 m : Memory) : Prop where
  ok : OK B m0 m
  keep : Keep (Unt2 B) m0 m
  up : ∀ a, (C ≤ a ∨ a = 0x1010f80 ∨ a = 0x1010fa8) → a + 8 ≤ 2 ^ 64 →
    m.read64 (A a) = m1.read64 (A a)

/-- A write range that leaves the preserved words alone. -/
noncomputable def Low (C lo n : Nat) : Prop :=
  lo + n ≤ C ∧ (lo + n ≤ 0x1010f80 ∨ 0x1010f88 ≤ lo) ∧ (lo + n ≤ 0x1010fa8 ∨ 0x1010fb0 ≤ lo)

/-! ## The program-header loop -/

/-- What `static_init_tls` reads from the image. -/
structure Hdr (m0 : Memory) : Prop where
  t0 : m0.read32 (A 0x1000040) = 6#32
  t1 : m0.read32 (A 0x1000078) = 1#32
  t2 : m0.read32 (A 0x10000b0) = 1#32
  t3 : m0.read32 (A 0x10000e8) = 1#32
  t4 : m0.read32 (A 0x1000120) = 1#32
  t5 : m0.read32 (A 0x1000158) = 0x6474e552#32
  t6 : m0.read32 (A 0x1000190) = 0x6474e550#32
  t7 : m0.read32 (A 0x10001c8) = 0x6474e551#32
  v0 : m0.read64 (A 0x1000050) = A 0x1000040
  s7 : m0.read64 (A 0x10001f0) = A 0x1000000

/-! ## `__init_tp` -/

end Q770
end

section
-- module Solutions.Q854S.Q770.Start11
/-!
# Startup (q770): `static_init_tls`
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

/-- What `static_init_tls` reads from the loaded data. -/
structure Dat (m0 : Memory) : Prop where
  dyn : m0.read64 (A 0x100fe10) = A 0
  stk : m0.read32 (A 0x1010f68) = 0x20000#32
  head : m0.read64 (A 0x1010f88) = A 0
  cnt : m0.read64 (A 0x1010fa0) = A 0
  tls1 : m0.read64 (A 0x10111e0) = A 0
  tls3 : m0.read64 (A 0x10111f0) = A 0
  tls4 : m0.read64 (A 0x10111f8) = A 0

end Q770
end

section
-- module Solutions.Q854S.Q770.Start12
/-!
# Startup (q770): from `_start` to `main`
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

/-- Everything startup reads from the loaded memory outside the stack. -/
structure Loaded (m0 : Memory) : Prop where
  g18 : m0.canRead (A 0x100fe18) 8 = true
  g20 : m0.canRead (A 0x100fe20) 8 = true
  g28 : m0.read64 (A 0x100fe28) = P 0x704
  g58 : m0.read64 (A 0x100fe58) = A 0x1000000
  g60 : m0.read64 (A 0x100fe60) = A 0x1000000
  got : Got m0
  dat : Dat m0
  hdr : Hdr m0

/-- The memory at `main`'s entry. -/
structure Final (B S AV : Nat) (m0 m : Memory) : Prop where
  ok : OK B m0 m
  keep : Keep (Unt2 B) m0 m
  stack : ∀ a, S ≤ a → a + 8 ≤ 2 ^ 64 → m.read64 (A a) = m0.read64 (A a)
  auxv : m.read64 (A 0x1010f80) = A AV
  page : m.read64 (A 0x1010fa8) = A 4096

end Q770
end

section
-- module Solutions.Q854S.Q770.Start14
/-!
# Startup (q770): `MainEntry_v2` at the end of the run
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

/-- What is known about the final memory. -/
structure Env (i : ProcessInputs) (m : Memory) : Prop where
  hb : Bnds i
  final : Final (bs i) (sp0 i) (sp0 i + 8 * (headW i).length) (loadMem i) m

/-! ## `argv` -/

/-! ## The `auxv` pairs -/

end Q770
end

section
-- module Solutions.Q854S.Q770.Start15
/-!
# Startup (q770): assembly of `SingleStart`
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

/-! ## The loaded state satisfies `ImageLoaded` -/

/-! ## The `auxv` values -/

/-! ## `MainEntry_v2` -/

section

variable {i : ProcessInputs} {m : Memory}

/-- The final state. -/
structure FinalState (i : ProcessInputs) (t : St) : Prop where
  running : t.status = .Running
  pc : t.pc = P 0x704
  sp : t.sp = A (sp0 i - 48)
  tp : t.tpidrEl0 = A 0x1011150
  x0 : t.regs.read 0 = A i.argv.length
  x1 : t.regs.read 1 = A (sp0 i + 8)
  x30 : t.regs.read 30 = P 0x9dac
  os : t.os = (loaded i).os
  excl : t.exclFails = (loaded i).exclFails
  env : Env i t.mem

end

end Q770
end

section
-- module Solutions.Q854S.Q770.Start16
/-!
# Startup (q770): the layout and `singleStart`
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

section

variable {i : ProcessInputs} {t : St}

/-! ## Each region as an interval of addresses -/

/-! ## Layout -/

/-- The memory other code owns at `main`. -/
noncomputable def Others (i : ProcessInputs) (t : St) (a : BitVec 64) : Prop :=
  MainStack t a ∨ MainArgvMem t i.argv a

/-! ## `MainEntry_v2` -/

end

/-! ## `singleStart` -/

end Q770
end


