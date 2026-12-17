-- Prove2me | Definitions.hex_a2.hex_13.Def_Q851L000
-- name    : Q851L000
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T14:08:22.291185+00:00
-- url     : https://prove2.me/theorems/a2137649-7a0c-5de8-a42e-7445fbb9575b
-- title:
--   Definitions bundle Q851L000
-- statement:
--   A definitions bundle of the split of the formal proof of `ChachaPolyCt.ml2_allocSlotOk_v3`, carved for this platform from the Lean development *Machine-code proof of musl mallocng's alloc_slot contract (level 2 of the heap milestone of the BoringSSL ChaCha20-Poly1305 constant-time mission, AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (symbolic execution of musl 1.2.5 mallocng's AArch64 code on the arm64-semantics v0.80.0 model). The declarations and their proofs are that development's. It formalizes the statement ChachaPolyCt.ml2_allocSlotOk_v3 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 458 declarations of that development: 406 definitions, 37 inductive types or structures and 15 theorems. The definitions and types are `Q772.Apart`, `Q772.Clean`, `Q772.Code`, `Q772.Good`, `Q772.InSet`, `Q772.Off`, `Q772.RwN`, `Q772.Wrote`, `Q772.ldVal`, `Q772.word`, `Q812AM3.APost`, `Q812AM3.SlotAt`, `Q812AM3.SlotNat`, `Q812AM3.SlotOf`, `Q812AS.ASGoal`, `Q812AS.ActB`, `Q812AS.AvActvX`, `Q812AS.AvAtX`, `Q812AS.AvChkX`, `Q812AS.AvDeqNX`, `Q812AS.AvExtX`, `Q812AS.AvKX`, `Q812AS.AvRotX`, `Q812AS.AvS`, `Q812AS.AvSX`, `Q812AS.BG`, `Q812AS.BnB`, `Q812AS.CH`, `Q812AS.CSX`, `Q812AS.DI`, `Q812AS.DS`, `Q812AS.Ext`, `Q812AS.ExtS`, `Q812AS.FA`, `Q812AS.FR`, `Q812AS.FR2`, `Q812AS.FastKX`, `Q812AS.GE`, `Q812AS.GLen`, `Q812AS.GO` and 403 more.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Q772.Common`, `Q772.Exec`, `Q772.Mem`, `Q772.Wrote`, `Q812.AllocMetaV3_A`, `Q812.AllocMetaV3_B`, `Q812.Calloc1`, `Q812.Calloc3`, `Q812.CoreFreeV4_23`, `Q812.CoreImplA`, `Q812.CoreImplD`, `Q812.CoreImplD5`, `Q812.CoreImplE`, `Q812.CoreImplF`, `Q812.CoreImplG`, `Q812.CoreImplH`, `Q812.CoreImplI`, `Q812.CoreImplP`, `Q812.CoreImplQ`, `Q812.CoreImplS`, `Q812.CoreImplV`, `Q812.CoreImplW`, `Q812.CoreImplX`, `Q812.Frame2`, `Q812.L2Kern`, `Q812.L2Mmap`, `Q812.L2Step`, `Q812.NtFree_E2`, `Q812.NtFree_E4`, `Q812.NtFree_F1a`, `Q812.NtFree_K15`, `Q812.NtFree_K17`, `Q812.NtFree_K18`, `Q812.NtFree_R37`, `Q812.NtFree_R44`, `Q812.NtFree_R46`, `Q812.NtFree_R47`, `Q812.NtFree_R49`, `Q812.NtFree_R6`, `Q812.NtFree_T1`, `Q812.NtFree_X`, `Q812.ReallocL`, `Q812.ReallocN`, `Q812.ReallocQa`, `Q812.ReallocQb`, `Q812.Svc`, `Q851.AllocSlot_A`, `Q851.AllocSlot_B`, `Q851.AllocSlot_D`, `Q851.AllocSlot_DQ1`, `Q851.AllocSlot_DQ3`, `Q851.AllocSlot_G`, `Q851.AllocSlot_GA1`, `Q851.AllocSlot_GA10`, `Q851.AllocSlot_GA11`, `Q851.AllocSlot_GA12`, `Q851.AllocSlot_GA13`, `Q851.AllocSlot_GA14`, `Q851.AllocSlot_GA15`, `Q851.AllocSlot_GA16`, `Q851.AllocSlot_GA17`, `Q851.AllocSlot_GA18`, `Q851.AllocSlot_GA19`, `Q851.AllocSlot_GA2`, `Q851.AllocSlot_GA20`, `Q851.AllocSlot_GA21`, `Q851.AllocSlot_GA22`, `Q851.AllocSlot_GA23`, `Q851.AllocSlot_GA3`, `Q851.AllocSlot_GA5`, `Q851.AllocSlot_GA6`, `Q851.AllocSlot_GA8`, `Q851.AllocSlot_GA9`, `Q851.AllocSlot_GM1`, `Q851.AllocSlot_GM2`, `Q851.AllocSlot_GM3`, `Q851.AllocSlot_GM4`, `Q851.AllocSlot_GM6`, `Q851.AllocSlot_GM7`, `Q851.AllocSlot_GM8`, `Q851.AllocSlot_H`, `Q851.AllocSlot_I`, `Q851.AllocSlot_IC1`, `Q851.AllocSlot_IC13`, `Q851.AllocSlot_IC17`, `Q851.AllocSlot_IC18`, `Q851.AllocSlot_IC19`, `Q851.AllocSlot_IC2`, `Q851.AllocSlot_IC21`, `Q851.AllocSlot_IC23`, `Q851.AllocSlot_IC24`, `Q851.AllocSlot_IC25`, `Q851.AllocSlot_IC28`, `Q851.AllocSlot_IC29`, `Q851.AllocSlot_IC3`, `Q851.AllocSlot_IC31`, `Q851.AllocSlot_IC33`, `Q851.AllocSlot_IC39`, `Q851.AllocSlot_IC4`, `Q851.AllocSlot_IC40`, `Q851.AllocSlot_IC41`, `Q851.AllocSlot_IC42`, `Q851.AllocSlot_IC43`, `Q851.AllocSlot_IC45`, `Q851.AllocSlot_IC46`, `Q851.AllocSlot_IC47`, `Q851.AllocSlot_IC48`, `Q851.AllocSlot_IC5`, `Q851.AllocSlot_IC50`, `Q851.AllocSlot_IC51`, `Q851.AllocSlot_IC52`, `Q851.AllocSlot_IC53`, `Q851.AllocSlot_IC54`, `Q851.AllocSlot_IC56`, `Q851.AllocSlot_IC6`, `Q851.AllocSlot_J`, `Q851.AllocSlot_K`, `Q851.AllocSlot_MA2`, `Q851.AllocSlot_MF1`, `Q851.AllocSlot_MF10`, `Q851.AllocSlot_MF14`, `Q851.AllocSlot_MF19`, `Q851.AllocSlot_MF22`, `Q851.AllocSlot_NP1`, `Q851.AllocSlot_NP20`, `Q851.AllocSlot_NP22`, `Q851.AllocSlot_NP26`, `Q851.AllocSlot_NP27`, `Q851.AllocSlot_NP28`, `Q851.AllocSlot_NP29`, `Q851.AllocSlot_NP30`, `Q851.AllocSlot_NP31`, `Q851.AllocSlot_NP33`, `Q851.AllocSlot_NP34`, `Q851.AllocSlot_NP35`, `Q851.AllocSlot_NP38`, `Q851.AllocSlot_NP51`, `Q851.AllocSlot_NP54`, `Q851.AllocSlot_NP55`, `Q851.AllocSlot_NP57`, `Q851.AllocSlot_NP58`, `Q851.AllocSlot_NP61`, `Q851.AllocSlot_NP63`, `Q851.AllocSlot_NP65`, `Q851.AllocSlot_NP67`, `Q851.AllocSlot_NP71`, `Q851.AllocSlot_NP74`, `Q851.AllocSlot_NP76`, `Q851.AllocSlot_NP77`, `Q851.AllocSlot_NP79`, `Q851.AllocSlot_NP80`, `Q851.AllocSlot_NP81`, `Q851.AllocSlot_NP82`, `Q851.AllocSlot_NP83`, `Q851.AllocSlot_NP84`, `Q851.AllocSlot_NP85`, `Q851.AllocSlot_NP87`, `Q851.AllocSlot_NP89`, `Q851.AllocSlot_NP9`, `Q851.AllocSlot_O`, `Q851.AllocSlot_P`, `Q851.AllocSlot_R`, `Q851.AllocSlot_S`, `Q851.AllocSlot_V`, `Q851.AllocSlot_X`.
--
--   **Imports.** It imports the published bundles `Def_Arm64v080Ct_Lib`, `Def_ChachaPolyCt_Leaf`, `Def_ChachaPolyCt_MInvZ_v2`, `Def_ChachaPolyCt_MInv_v2`, `Def_ChachaPolyCt_MInv_v3`, `Def_ChachaPolyCt_MInv_v4`, `Def_ChachaPolyCt_ML2` and `Def_ChachaPolyCt_StateInvTrim`.
--
--   **Imported by** (directly, in this split): the statements `Q812AS.VM.VX.W.grpMSW_of_q851l`, `Q812AS.VM.VX.grpMapX_of_q851l`, `Q812AS.allocSlot_dev29_q851l`, `Q812AS.avKX_q851l`, `Q812AS.nestBridge_of_q851l`, `Q812AS.nestEnframe_q851l`, `Q812AS.nestFin17_of_q851l`, `Q812AS.nestFin18_of_q851l` and `Q812AS.nestPostX_of_q851l`; the proofs of `ChachaPolyCt.ml2_allocSlotOk_v3`, `Q812AS.VM.VX.W.grpMSW_of_q851l`, `Q812AS.VM.VX.grpMapX_of_q851l`, `Q812AS.allocSlot_dev29_q851l`, `Q812AS.avKX_q851l`, `Q812AS.nestBridge_of_q851l`, `Q812AS.nestEnframe_q851l`, `Q812AS.nestFin17_of_q851l`, `Q812AS.nestFin18_of_q851l` and `Q812AS.nestPostX_of_q851l`.
-- source:
--   the submitter, written with Claude (symbolic execution of musl 1.2.5 mallocng's AArch64 code on the arm64-semantics v0.80.0 model), Machine-code proof of musl mallocng's alloc_slot contract (level 2 of the heap milestone of the BoringSSL ChaCha20-Poly1305 constant-time mission, AArch64, arm64-semantics v0.80.0), carved; after the statement ChachaPolyCt.ml2_allocSlotOk_v3 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64; definitions carved from that development

import Std.Tactic.BVDecide
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3
import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4
import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2
import Definitions.hex_9a.hex_61.Def_ChachaPolyCt_StateInvTrim

section
-- module Solutions.Q851L.Q772.Common
/-!
# q771: determinism, runs, instruction fetch (copied from q770)
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

/-! ## Instruction fetch from `ImageLoaded` -/

/-- The code segment as `m` holds it. -/
noncomputable def Code (m : Memory) : Prop :=
  ∀ i, i < 0xe000 → m.perm (0x1001000#64 + BitVec.ofNat 64 i) = some ⟨true, false, true⟩ ∧
    m.read8 (0x1001000#64 + BitVec.ofNat 64 i) = scriptElfAt i

/-- The instruction word at file offset `o` of the code segment. -/
noncomputable def word (o : Nat) : BitVec 32 :=
  scriptElfAt (o + 3) ++ scriptElfAt (o + 2) ++ scriptElfAt (o + 1) ++ scriptElfAt o

end Q772
end

section
-- module Solutions.Q851L.Q772.Mem
/-!
# q771: reads over writes, and what writes keep
-/

open Arm64 ChachaPolyCt

namespace Q772

/-! ## `frame` and `bound` -/


/-- `n` writable bytes at `a`. -/
noncomputable def RwN (m : Memory) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i, i < n → IsRw m (a + BitVec.ofNat 64 i)

/-- `x` is not among the `n` bytes at `a`. -/
noncomputable def Off (x a : BitVec 64) (n : Nat) : Prop := n ≤ (x - a).toNat

/-- The `k` bytes at `x` are apart from the `n` bytes at `a`. -/
noncomputable def Apart (x : BitVec 64) (k : Nat) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i, i < k → Off (x + BitVec.ofNat 64 i) a n

end Q772
end

section
-- module Solutions.Q851L.Q772.Exec
/-!
# q771: lockstep symbolic execution of two runs

`Reach k s₀ S Q`: the two states `S false`, `S true` run, with the same effect trace `tr` (free of
`.varTime`), to states satisfying `Q`, passing through no stop state of the calls entered at `s₀`.
Both relational and functional clauses of a `CtRun` follow (`ctTraceEquiv_of_clean`).
-/

open Arm64 ChachaPolyCt

namespace Q772

noncomputable def Clean (tr : List Effect) : Prop := ∀ e ∈ tr, ctEffect? e = some e

noncomputable def Good (S : Bool → State) : Prop :=
  ∀ b, Code (S b).mem ∧ (S b).status = .Running ∧ (S b).dit = true

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

/-! ## Register-only and control-flow instructions -/

/-! ## Loads and stores -/

/-- The value a load of width `w` writes to its register. -/
noncomputable def ldVal (w : Width) (x : BitVec 64) : BitVec 64 :=
  match w with
  | .W32 => (x.truncate 32).zeroExtend 64
  | .W64 => x

end Q772
end

section
-- module Solutions.Q851L.Q772.Wrote
open Arm64 ChachaPolyCt

namespace Q772


noncomputable def InSet (A : BitVec 64 → Prop) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i, i < n → A (a + BitVec.ofNat 64 i)


/-- `m'` is `m` with some writable bytes of `A` overwritten. -/
structure Wrote (A : BitVec 64 → Prop) (m m' : Memory) : Prop where
  perm : ∀ x, m'.perm x = m.perm x
  vm : ∀ x, m'.vmMeta x = m.vmMeta x
  rd : ∀ x, ¬ A x → m'.read8 x = m.read8 x


end Q772
end

section
-- module Solutions.Q851L.Q812.Frame2
open ChachaPolyCt Arm64 Mng

set_option linter.unusedVariables false

namespace Q812Fr2

/-! ## Generic list and arithmetic facts -/

/-! ## Geometry of groups -/

/-- The footprint length of a group. -/
noncomputable def fpLen (g : GroupDesc) : Nat := if 0 < g.mapPages then g.mapPages * 4096 else g.nestedBytes

/-- `a` lies in the footprint of `g`. -/
noncomputable def InFp (g : GroupDesc) (a : BitVec 64) : Prop := InRange g.groupAddr (fpLen g) a

/-- The interior (offset in units, length) a slot status names. -/
noncomputable def slotInt : SlotStatus → Option (Nat × Nat)
  | .userAlloc _ r o => some (o, r)
  | .nestedGroup _ r o => some (o, r)
  | .free _ => none

/-- `a` lies in the interior `[slot k + 16 o, + r)` of `g`. -/
noncomputable def InSlotInt (g : GroupDesc) (k o r : Nat) (a : BitVec 64) : Prop :=
  g.groupAddr.toNat + (16 + k * g.stride + 16 * o) ≤ a.toNat ∧
    a.toNat < g.groupAddr.toNat + (16 + k * g.stride + 16 * o) + r

/-- `c` is a nested group in a slot of `p`. -/
noncomputable def IsChild (st : MallocngState) (p c : GroupDesc) : Prop :=
  p ∈ st.groups ∧ c ∈ st.groups ∧ c.mapPages = 0 ∧ c.nestingDepth = p.nestingDepth + 1 ∧
  ∃ idx, ∃ h : idx < p.slots.length, ∃ off,
    p.slots[idx] = .nestedGroup c.groupId c.nestedBytes off ∧
    16 * off + c.nestedBytes + 4 ≤ p.stride ∧
    c.groupAddr = p.slotAddr idx + BitVec.ofNat 64 (16 * off)

inductive Anc (st : MallocngState) : GroupDesc → GroupDesc → Prop
  | child {p c : GroupDesc} : IsChild st p c → Anc st p c
  | step {p c h : GroupDesc} : IsChild st p c → Anc st c h → Anc st p h

/-- Numeric facts of a well-formed group. -/
structure GFacts (g : GroupDesc) : Prop where
  stride : 16 ≤ g.stride
  len : g.slots.length = g.lastIdx + 1
  fp : 12 + (g.lastIdx + 1) * g.stride ≤ fpLen g
  top : 0 < g.mapPages → 16 + (g.lastIdx + 1) * g.stride ≤ fpLen g
  bound : g.groupAddr.toNat + fpLen g ≤ 2 ^ 48
  slot : ∀ k (hk : k < g.slots.length) o r, slotInt (g.slots[k]) = some (o, r) →
    16 * o + r + 4 ≤ g.stride


/-! ## User blocks -/

/-- `y` (an offset in `g`) lies in no slot interior of `g`. -/
noncomputable def NIX (g : GroupDesc) (y : Nat) : Prop :=
  ∀ k (hk : k < g.slots.length) o r, slotInt (g.slots[k]) = some (o, r) →
    ¬ (16 + k * g.stride + 16 * o ≤ y ∧ y < 16 + k * g.stride + 16 * o + r)


/-! ## Memory transfer -/

/-- Permissions and VM metadata agree. -/
noncomputable def PV (m m' : Memory) : Prop := ∀ a, m'.perm a = m.perm a ∧ m'.vmMeta a = m.vmMeta a

/-! ## Groups in memory -/

/-- `y` lies in slot `idx`'s region `[12 + idx S, 12 + (idx + 1) S)` outside its interior. -/
noncomputable def SR (g : GroupDesc) (idx : Nat) (sl : SlotStatus) (y : Nat) : Prop :=
  12 + idx * g.stride ≤ y ∧ y < 12 + idx * g.stride + g.stride ∧
    ∀ o r, slotInt sl = some (o, r) →
      ¬ (16 + idx * g.stride + 16 * o ≤ y ∧ y < 16 + idx * g.stride + 16 * o + r)


/-! ## The context and `meta` areas -/

/-! ## The `auxv` clauses -/


/-! ## Static bytes -/

end Q812Fr2
end

section
-- module Solutions.Q851L.Q812.ReallocQa
/-!
# q812 `realloc` in place: the pure state after `set_size` (`Q812Rq`)

One `userAlloc` slot of one group gets a new request size (`rqS`): every invariant of the pure
state that `MInv_v2` asks for (`StateInv`, `MExtraInv`, `NoEmptyTrimmed`, `MSep`) carries over when
the new size still fits the slot, and the user blocks change in that one entry (`MAbs`).
-/

open ChachaPolyCt Arm64 Mng Q812Fr2

set_option linter.unusedVariables false

namespace Q812Rq

/-- The `meta` address of group `i` (`0` if none). -/
noncomputable def fmeta (st : MallocngState) (i : Nat) : BitVec 64 :=
  match st.groups.find? (fun x => x.groupId == i) with
  | some x => x.metaAddr
  | none => 0#64

/-! ## `StateInv` -/

/-- The slot clause of `GroupWf`. -/
noncomputable def SC (st : MallocngState) (g : GroupDesc) (idx : Nat) (bitSet : Bool) (sl : SlotStatus) : Prop :=
  match sl with
  | .free _ => bitSet = true
  | .userAlloc aid req off =>
      bitSet = false ∧
      aid < st.nextAllocId ∧
      off ≤ 255 ∧
      16 * off + req + 4 ≤ g.stride ∧
      (MMAP_THRESHOLD ≤ req → g.sc = MMAP_SC) ∧
      (g.sc = MMAP_SC → (g.mapPages * 4096) - (16 + 16 * off + req + 4) < 4096)
  | .nestedGroup cgid preq off =>
      bitSet = false ∧
      g.sc < 48 ∧
      off ≤ 255 ∧
      16 * off + preq + 4 ≤ g.stride ∧
      ∃ cg ∈ st.groups,
        cg.groupId = cgid ∧
        cg.sc < g.sc ∧
        cg.mapPages = 0 ∧
        cg.parentSlot = some (g.groupId, idx) ∧
        cg.nestingDepth = g.nestingDepth + 1 ∧
        cg.groupAddr = g.slotAddr idx + BitVec.ofNat 64 (16 * off) ∧
        preq = cg.nestedBytes

/-! ## `MExtraInv`, `NoEmptyTrimmed`, `MSep`, accounting -/

/-! ## The user blocks -/

/-- The user blocks of one group. -/
noncomputable def UB (g : GroupDesc) : List (BitVec 64 × Nat) :=
  (g.slots.zipIdx).filterMap fun x =>
    match x.1 with
    | .userAlloc _ req off => some (g.slotAddr x.2 + BitVec.ofNat 64 (16 * off), req)
    | _ => none

end Q812Rq
end

section
-- module Solutions.Q851L.Q812.Calloc1
/-!
# q812 `calloc`: stepping tools

One instruction of `calloc` (`0x100b238`–`0x100b318`), of the `malloc` stub, or of the leaf
`__malloc_allzerop` (`0x100cbb4`–`0x100cd20`), the same in both runs, inside a `calloc` call
entered at `s` (whose return addresses lie below `0x100b238`).

`RV E u X v dom ps`: the state `u` of the leaf `__malloc_allzerop` entered at `E`: at `X`, with
the registers of `dom` holding `v`, the flags `ps` (when known), and memory, stack pointer and
the registers above `x18` as at `E`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q812C

/-! ## One step inside `calloc` -/

noncomputable abbrev TR (k : State → State) (s : Bool → State) (S : Bool → State) (Q : (Bool → State) → Prop) :
    Prop :=
  Arm64Ct.TReach (kernelProgram k) (fun b => Arm64Ct.NStop InMain (s b)) S Q

/-! ## Register files -/

/-- `v` with register `d` set to `x`. -/
noncomputable def upd (v : BitVec 5 → BitVec 64) (d : BitVec 5) (x : BitVec 64) : BitVec 5 → BitVec 64 :=
  fun j => if j = d then x else v j

/-! ## The leaf's states -/

end Q812C

namespace Q812C

/-! ## Flags of a subtraction -/

noncomputable def fsub64 (x y : BitVec 64) : PState := (AddWithCarry64 x (~~~y) true).2

noncomputable def fsub32 (x y : BitVec 64) : PState :=
  (AddWithCarry32 (x.setWidth 32) (~~~(y.setWidth 32)) true).2

/-- The flags of `ANDS`/`TST` with result `r`. -/
noncomputable def flog (r : BitVec 64) : PState := { n := r.msb, z := r == 0#64, c := false, v := false }

end Q812C
end

section
-- module Solutions.Q851L.Q812.Calloc3
/-!
# q812 `calloc`: the inputs of `__malloc_allzerop` from the representation

For a user block `P` of a group `g` of the pure state `st` that `MRep` lays out in memory, the
bytes the leaf reads are the slot header, the group's `meta` pointer, the `meta` fields, the
`meta_area` check word and the context's secret (`AZ`), and the leaf returns `1` only for a group of
size class 63 or a trimmed single-slot group.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812C

/-! ## Little-endian words from bytes -/

/-! ## The flags word of a `meta` -/

/-! ## Read-only data: the size-class table -/

/-- Read-only data as `m` holds it. -/
noncomputable def RoData (m : Memory) : Prop :=
  ∀ i, i < 0x1000 → (∃ q, m.perm (0x1000000#64 + BitVec.ofNat 64 i) = some q ∧ q.r = true) ∧
    m.metaReadable (0x1000000#64 + BitVec.ofNat 64 i) = true ∧
    m.read8 (0x1000000#64 + BitVec.ofNat 64 i) = scriptElfAt i

/-! ## Facts of a group -/

/-! ## The leaf's numeric hypotheses and its result -/

noncomputable def zF (g : GroupDesc) : BitVec 64 := packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
noncomputable def zF16 (g : GroupDesc) : BitVec 16 := (zF g).extractLsb' 8 8 ++ (zF g).extractLsb' 0 8
noncomputable def zF8 (g : GroupDesc) : BitVec 8 := (zF g).extractLsb' 0 8
noncomputable def zU (g : GroupDesc) : BitVec 16 := BitVec.ofNat 16 (sizeClassUnits g.sc)

/-! ## The leaf's reads in two memories that agree on them -/

/-! ## The leaf's reads are the allocator's or the image's -/

end Q812C
end

section
-- module Solutions.Q851L.Q812.ReallocL
/-!
# q812 `realloc`: the inlined `get_meta` (`0x100cd60`–`0x100ce40`)

From the end of the prologue (`x19 = p`, `x21 = n`) through the in-band header, the group
`meta`, its `mem` back pointer, the `last_idx`, `avail_mask`/`freed_mask` checks, the
`meta_area` check word and the size-class checks, reading what `Q812C.AZ` describes (the same
reads as `__malloc_allzerop`). The run ends at `0x100ce40` with the decoded view `vC`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q812Re

open Q812C (upd TR fsub64 fsub32 flog)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-- The slot stride: `maplen * 4096 - 16` for a mapped single-slot group, else the class size. -/
noncomputable def strN (F : BitVec 64) (F8 : BitVec 8) (U : BitVec 16) : Nat :=
  if F.toNat / 4096 ≠ 0 ∧ F8.toNat % 32 = 0 then F.toNat / 4096 * 4096 - 16 else U.toNat * 16

/-! ## The whole decode, and the dispatch at `0x100ceec` -/

end Q812Re
end

section
-- module Solutions.Q851L.Q812.ReallocN
/-!
# `realloc`'s in-place path (`inPlace'`, q812 brief B)

From `0x100cef4` with the decoded values: the inlined `size_to_class(n)` (`clsRun`), the class
comparison at `0x100cf7c`, then either the move path (`0x100cf84`, `MoveK`) or `set_size` at
`0x100cff0` (`ssRun`) and the return through `0x100d028` (`ld2ExitN`). The allocator facts the
in-place return needs (`IPF`: the bytes `set_size` writes, the fresh block, the rebuilt
`MInv_v2`) are isolated in `ipFacts`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 1000000
namespace Q812Re
open Q812C (upd TR fsub64 fsub32)

/-! ## The size class of the request (brute force over the requests that fit in place) -/

noncomputable def bfK (u : Nat) : Nat := (debruijn32Bytes.getD (sizeClassDebruijnIdx (BitVec.ofNat 32 u)) 0#8).toNat
noncomputable def bfB (u : Nat) : Nat := (bfK u - 1) * 4
noncomputable def bfC (u : Nat) : Nat := if sizeClassUnits (bfB u + 1) < u then bfB u + 2 else bfB u
noncomputable def bfCls (u : Nat) : Nat := if u ≤ sizeClassUnits (bfC u) then bfC u else bfC u + 1

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized


/-! ## `set_size` instruction semantics -/

/-! ## The representation facts across `set_size`'s stores -/



/-! ## The in-place path -/

end Q812Re
end

section
-- module Solutions.Q851L.Q812.ReallocQb
/-!
# q812 `realloc` in place: the slot's region and `set_size`'s bytes (`Q812Rq`)

The bytes of slot `idx` of a group `g` (`InReg`, offsets `[12 + idx S, 12 + (idx + 1) S)`) lie in a
top group's mapping, off every other group's bookkeeping bytes and off every live block but the
slot's own one. `set_size` writes only such bytes (`ssW_y`); the reads of its memory (`ssMem`).
-/

open ChachaPolyCt Arm64 Mng Q812Fr2

set_option linter.unusedVariables false

namespace Q812Rq

/-- `a` is a byte of slot `idx`'s region `[12 + idx S, 12 + (idx + 1) S)` of `g`. -/
noncomputable def InReg (g : GroupDesc) (idx : Nat) (a : BitVec 64) : Prop :=
  ∃ y, 12 + idx * g.stride ≤ y ∧ y < 12 + idx * g.stride + g.stride ∧
    a = g.groupAddr + BitVec.ofNat 64 y

/-! ## `set_size`'s memory -/

/-! ## The new slot in memory -/

end Q812Rq
end

section
-- module Solutions.Q851L.Q812.Svc
/-!
# q812: one lockstep `svc #0` step

`stSvc`: one `svc #0`, the same in both runs, under `kernelProgram k`: the next states are the
kernel's results `wrapSvcState (S b) (k (S b))`, the step's effects those of `linuxSvcEffects`.
`stSvcRet`: the register-only system calls (`brk`, `munmap`, `mremap`, `mmap`, `madvise`) when
both runs agree on the arguments, on the result `x0`, and the kernel returns normally.
`stPlace`: a placing call (`mmap`, `mremap`) under `KernelOk k` and the two runs' `PlacementView`.
`stMremap`: the `svc` of the `mremap` wrapper at `0x100d244`, with the kernel's normal return
derived from `execMremapRel` (pc + 4, only `x0`, memory and the budget changed).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q812Sv

open Q812C (TR)

/-! ## The `svc` instruction and its effects -/

/-- The arguments `x0`–`x5` and number `x8` of two states agree. -/
noncomputable def ArgEq (s₁ s₂ : State) : Prop :=
  ∀ i : BitVec 5, (i.toNat ≤ 5 ∨ i.toNat = 8) → s₁.regs.read i = s₂.regs.read i

/-- The effects of a register-only system call `nr` returning normally: one `svcObs`. -/
noncomputable def svcArgs (s s' : State) (nr : BitVec 64) : List (BitVec 64) :=
  let a0 := s.regs.read 0
  let a1 := s.regs.read 1
  let a2 := s.regs.read 2
  let a3 := s.regs.read 3
  let a4 := s.regs.read 4
  let a5 := s.regs.read 5
  let ret := s'.regs.read 0
  if nr = 214#64 then [a0, ret]
  else if nr = 215#64 then [a0, a1, ret]
  else if nr = 216#64 then [a0, a1, a2, a3, a4, ret]
  else if nr = 222#64 then [a0, a1, a2, a3, a4, a5, ret]
  else [a0, a1, a2, ret]

/-! ## The kernel's result -/

@[simp] theorem wrap_regs (s r : State) : (wrapSvcState s r).regs = r.regs := rfl
@[simp] theorem wrap_status (s r : State) : (wrapSvcState s r).status = r.status := rfl
@[simp] theorem wrap_pc (s r : State) : (wrapSvcState s r).pc = r.pc := rfl
@[simp] theorem wrap_sp (s r : State) : (wrapSvcState s r).sp = r.sp := rfl
@[simp] theorem wrap_pstate (s r : State) : (wrapSvcState s r).pstate = r.pstate := rfl
@[simp] theorem wrap_vregs (s r : State) : (wrapSvcState s r).vregs = r.vregs := rfl
@[simp] theorem wrap_dit (s r : State) : (wrapSvcState s r).dit = r.dit := rfl
@[simp] theorem wrap_tp (s r : State) : (wrapSvcState s r).tpidrEl0 = s.tpidrEl0 := rfl
@[simp] theorem wrap_os (s r : State) : (wrapSvcState s r).os = r.os := rfl

/-! ## One `svc #0` in both runs -/

/-! ## `mremap` -/

/-! ## Normal returns -/

/-- `t` is a normal return of a system call at `s`: pc + 4, the status kept, only `x0` of the
general registers written, `sp`, flags, vector registers, `DIT`, thread pointer, `FPSR` and the
store-exclusive schedule kept. -/
structure SvcRet (s t : State) : Prop where
  pc : t.pc = s.pc + 4#64
  status : t.status = s.status
  regs : ∀ i : BitVec 5, i ≠ 0#5 → t.regs.read i = s.regs.read i
  sp : t.sp = s.sp
  pstate : t.pstate = s.pstate
  vregs : t.vregs = s.vregs
  dit : t.dit = s.dit
  tp : t.tpidrEl0 = s.tpidrEl0
  fpsr : t.fpsr = s.fpsr
  excl : t.exclFails = s.exclFails

end Q812Sv
end

section
-- module Solutions.Q851L.Q812.L2Step
/-!
# q812 level 2: lockstep stepping inside the allocator's helper functions (Brief K, item 3)

`SV E u X SP m v ps O`: a run state `u` inside an internal call, at pc `X`, stack pointer `SP`,
memory `m`, every general register `j` holding `v j`, flags `ps` (when known), operating-system
state `O`, and the other fields as at the base state `E`. One step lemma per instruction shape
(`stR` register write, `stF` flags, `stJ` jump, `stStp`/`stStpPre`/`stStr` stores, `stLdp`/
`stLdpPost`/`stLdrSp`/`stLdr` loads, `stMrs`), each the same instruction in both runs, below the
entry stack pointer of the enclosing call (`TR k s`), so never a stop.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812L2

open Q812C (TR upd)

/-- A run state inside an internal call. -/
structure SV (E u : State) (X SP : BitVec 64) (m : Memory) (v : BitVec 5 → BitVec 64)
    (ps : Option PState) (O : LinuxOsState) : Prop where
  pc : u.pc = X
  sp : u.sp = SP
  mem : u.mem = m
  regs : ∀ j, u.regs.read j = v j
  fl : ∀ p, ps = some p → u.pstate = p
  vregs : u.vregs = E.vregs
  status : u.status = .Running
  dit : u.dit = true
  tp : u.tpidrEl0 = E.tpidrEl0
  fpsr : u.fpsr = E.fpsr
  excl : u.exclFails = E.exclFails
  os : u.os = O
  code : Q772.Code m

/-! ## The generic step -/

/-! ## Step shapes -/

/-! ## Instruction semantics -/

/-- `sxtw` of the low word of `x`. -/
noncomputable def sxtwV (x : BitVec 64) : BitVec 64 := evalBitfield .W64 .SBFM 0#64 x 0 31

/-! ## Stores and loads at the stack pointer -/

/-! ## Casting a view -/

/-! ## Stack windows -/

/-- The `n` bytes below `B`. -/
noncomputable def Win (B : BitVec 64) (n : Nat) (a : BitVec 64) : Prop := B.toNat - n ≤ a.toNat ∧ a.toNat < B.toNat

end Q812L2
end

section
-- module Solutions.Q851L.Q812.L2Kern
/-!
# q812 level 2: the kernel's allocator calls under `KernelOk` (Brief K, item 3)

- `k_brk`, `k_munmap`, `k_mprotect`: under `KernelOk k` the kernel's result at a `brk`, `munmap`,
  `mprotect` call is the deterministic function of upstream's table; `k_mmap`: at an `mmap` call
  it is a transition of `execMmapRel`.
- `KRet s s'`: `s'` is a normal return of a system call at `s` (only `x0`, memory and the OS
  state changed, pc + 4); `mmap_ret`, `munmap_ret`, `mprotect_ret`, `brk_ret`: every outcome of
  these calls in which the process keeps running is a `KRet`.
- `munmap_eq`, `mprotect_eq`, `brk_eq`: the cross-run equality of the returned `x0` and of the
  status of the non-placing calls, from the two runs' agreement on what the call reads (the
  `PlacementView`: arguments, perms, VM metadata, `physMemAvail`, status; for `brk` also `brk`
  and `brkStart`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812L2

open Q812C (TR upd)

/-! ## The kernel's relation at each call -/

/-! ## Normal returns -/

/-- `s'` is a normal return of a system call at `s`: only memory, the OS state and `x0` written,
pc + 4. -/
noncomputable def KRet (s s' : State) : Prop :=
  ∃ (m : Memory) (o : LinuxOsState) (x : BitVec 64),
    s' = (({ s with mem := m, os := o } : State).writeReg64 Reg.x0 x).advancePC

/-! ## Cross-run equality of the non-placing calls -/

/-! ## One allocator `svc #0` in both runs, on the `SV` view -/

/-- The register-only allocator calls, `mprotect` (226) included. -/
noncomputable def RegOnly' (nr : BitVec 64) : Prop :=
  nr = 214#64 ∨ nr = 215#64 ∨ nr = 216#64 ∨ nr = 222#64 ∨ nr = 226#64 ∨ nr = 233#64

end Q812L2
end

section
-- module Solutions.Q851L.Q812.CoreFreeV4_23
/-!
# q812 `__libc_free` (Brief M): the representation carried over byte by byte

`Ag m m' a` and the representation pieces under it (copied from `Q812My`, `Realloc3Y4`, which this
file does not import); `mrep_ag`, `mbody_ag`: `MRep`, `MBody` carried to a memory that agrees on the
allocator's regions, the image and the live blocks, with the permissions of `others` kept (the
`munmap` of a range off all of them, and stack writes).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false

namespace Q812CF4

/-- The byte `a` agrees in `m` and `m'`. -/
noncomputable def Ag (m m' : Memory) (a : BitVec 64) : Prop :=
  m'.perm a = m.perm a ∧ m'.vmMeta a = m.vmMeta a ∧ m'.read8 a = m.read8 a

/-! ## Groups -/


/-! ## `MRep` and `MBody` byte by byte -/

end Q812CF4
end

section
-- module Solutions.Q851L.Q812.L2Mmap
/-!
# q812 level 2: the `mmap` wrapper in both runs (Brief K, item 3)

The instruction lemmas of musl's `mmap` (`0x100d114`), the kernel's non-fixed anonymous `mmap`
outcome (`mmap_place`), and `mmapRun`: the non-`MAP_FIXED` path in both runs.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812L2

open Q812C (TR upd)

/-! ## Instructions -/

noncomputable def tstP (x : BitVec 64) : PState := { n := x.msb, z := x == 0#64, c := false, v := false }

/-! ## The kernel's non-fixed anonymous `mmap` -/

/-- The low 32 bits of `x`, zero-extended (`mov wd, wn`). -/
noncomputable def zx (x : BitVec 64) : BitVec 64 := (x.setWidth 32).setWidth 64

attribute [local irreducible] sxtwV zx

end Q812L2
end

section
-- module Solutions.Q851L.Q812.AllocMetaV3_A
/-!
# q812 `__malloc_alloc_meta` (Brief R): the call's context and its stop

* `APre`, `APost`: the contract's pre- and postcondition (`ml2_allocMetaOk_v3`);
* `AC`: what both runs have at the entry;
* `QA`: the stop condition `ctCallOut_of_treach` asks;
* `finalA`: `QA` at a return.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR upd)
open Q812L2
open Q812CF4 (Ag)

/-- `__malloc_alloc_meta`'s postcondition. -/
noncomputable def APost (env : HeapEnv) (p : MArgs) (w : MOut) (s₀ s : State) : Prop :=
  MCallPost env p.L p.st p.rs p.fl p.stackLo s₀ s ∧
    Mng.StateInv w.st ∧ AvailNotLazy s w.st ∧ MBody env p.L w.st w.rs (p.fl ++ [s.regs.read 0]) s ∧
    MGrow p.st w.st p.rs w.rs (p.fl ++ [s.regs.read 0]) s₀ s ∧
    MapGrowth s₀.mem s.mem (if metaShort p.st 1 then 1 else 0) p.B ∧
    AllocMetaSame p.st w.st ∧
    U64At s.mem (s.regs.read 0) 0#64 ∧ U64At s.mem (s.regs.read 0 + 8#64) 0#64 ∧
    ∀ a, InMRegion w.st w.rs a → InMRegion p.st p.rs a ∨ s₀.mem.perm a = none

end Q812AM3
end

section
-- module Solutions.Q851L.Q812.AllocMetaV3_B
/-!
# q812 `__malloc_alloc_meta` (Brief R): words, slots and rings

Generic word facts (`u64_w64`, `u32_w32`, `bytesAt_wrote`), the geometry of carved `meta` slots
(`SlotOf`: 40-byte slots of distinct addresses are apart, off every `meta_area` header, inside a
`meta_area` page, off groups' mappings, live blocks, `others` and the image), and the free ring with
its head removed (`ringPrev_tail`, `ringNext_tail`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812CF4 (Ag)

/-! ## Words -/

/-! ## Ranges -/

/-! ## Carved `meta` slots -/

/-- `x` is a carved `meta` slot of `st`. -/
noncomputable def SlotOf (st : MallocngState) (x : BitVec 64) : Prop :=
  ∃ ma ∈ st.metaAreas, ∃ k < ma.carvedSlots, x = ma.base + BitVec.ofNat 64 (24 + 40 * k)

/-- `x` is one of the 101 `meta` slots of a `meta_area` page of `st`. -/
noncomputable def SlotAt (st : MallocngState) (x : BitVec 64) : Prop :=
  ∃ ma ∈ st.metaAreas, ∃ k < 101, x = ma.base + BitVec.ofNat 64 (24 + 40 * k)

/-- The numeric facts of a slot. -/
structure SlotNat (st : MallocngState) (x : BitVec 64) (ma : MetaAreaDesc) (k : Nat) : Prop where
  mem : ma ∈ st.metaAreas
  klt : k < 101
  eq : x.toNat = ma.base.toNat + 24 + 40 * k
  al : ma.base.toNat % 4096 = 0
  lo : 65536 ≤ ma.base.toNat
  hi : ma.base.toNat + 4096 ≤ 2 ^ 48

/-! ## The free ring without its head -/

end Q812AM3
end

section
-- module Solutions.Q851L.Q812.CoreImplS
/-!
# q812 `__libc_malloc_impl` (Brief N): stepping tools

`gst0`: one instruction at the entry stack pointer (the prologue's first store, the final `ret`),
not a stop since its pc is not the return address. `stSvcI`, `svKI`: the `L2Kern` `svc` step with
the stack pointer strictly below the entry's in place of a bound on the return address (the
malloc core returns to `0x100b25c` and `0x100cf8c`). `sLd`, `sSt`, `sBc`: loads, stores and
conditional branches. `mmapRunI`: `L2Mmap.mmapRun` with per-run registers (the caller's
callee-saved and scratch registers may hold secrets). `unlockRun`: `__unlock` with the lock word
zero.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CI

open Q812C (TR upd)
open Q812L2

attribute [local irreducible] sxtwV zx

/-- The registers after a successful non-fixed `mmap` returning `x`, with the arguments `av`. -/
noncomputable def mmRegsI (v av : BitVec 5 → BitVec 64) (x : BitVec 64) : BitVec 5 → BitVec 64 :=
  upd (upd (upd (upd (upd v 0 x) 2 (sxtwV (zx (av 2#5)))) 3 (sxtwV (zx (av 3#5)))) 4 (sxtwV (zx (av 4#5))))
    8 222#64

end Q812CI
end

section
-- module Solutions.Q851L.Q812.CoreImplE
/-!
# q812 `__libc_malloc_impl` (Brief N): the inlined `enframe`

From `0x100caa0` (stride in `x4`) to the epilogue at `0x100cb90`: the offset `off` from the slot's
old header or the counter, reduced below the slack, the header bytes, the suffix bytes. Addresses
are `tA G S idx c`, byte `c` of the slot's region (from 4 bytes before the slot).
-/

open Arm64 ChachaPolyCt Mng

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CI

open Q812C (TR upd)
open Q812L2

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-- Byte `c` of the region of slot `idx` (stride `S`) of the group at `G`. -/
noncomputable def tA (G : BitVec 64) (S idx c : Nat) : BitVec 64 := G + BitVec.ofNat 64 (12 + idx * S + c)

/-- The offset before reduction: the old header's offset plus one, or the counter. -/
noncomputable def tOff0 (B3 : BitVec 8) (H16 : BitVec 16) (C : BitVec 64) : Nat :=
  if B3 = 0#8 then C.toNat % 256 else (H16.toNat + 1) % 256

/-- The bits below the top bit of `x < 256`, set. -/
noncomputable def tSm (x : Nat) : Nat :=
  (x ||| x / 2 ||| (x ||| x / 2) / 4) ||| (x ||| x / 2 ||| (x ||| x / 2) / 4) / 16

/-- The offset after reduction below the slack `sl`. -/
noncomputable def tOff (o sl : Nat) : Nat :=
  if o ≤ sl then o else if sl < (o &&& tSm sl) then (o &&& tSm sl) - sl - 1 else o &&& tSm sl

/-- The bytes past the block. -/
noncomputable def tRem (S req off : Nat) : Nat := S - 4 - 16 * off - req

/-- The memory after `enframe`'s writes. -/
noncomputable def tM1 (G : BitVec 64) (S idx off : Nat) (m : Memory) : Memory :=
  if off = 0 then m else
    ((m.writeSized .B8 (tA G S idx 1) 0xffffffe0#64).writeSized .H16 (tA G S idx 2)
      (BitVec.ofNat 64 off)).writeSized .B8 (tA G S idx (16 * off)) 0#64

noncomputable def tM2 (G : BitVec 64) (S idx off : Nat) (m : Memory) : Memory :=
  (m.writeSized .B8 (tA G S idx (16 * off + 1)) (BitVec.ofNat 64 idx)).writeSized .H16
    (tA G S idx (16 * off + 2)) (BitVec.ofNat 64 (idx * (S / 16) + off))

noncomputable def tM3 (G : BitVec 64) (S idx req off : Nat) (m : Memory) : Memory :=
  if tRem S req off = 0 then m
  else if tRem S req off ≤ 4 then m.writeSized .B8 (tA G S idx (16 * off + 4 + req)) 0#64
  else ((m.writeSized .B8 (tA G S idx (16 * off + 4 + req)) 0#64).writeSized .B8
    (tA G S idx (S - 5)) 0#64).writeSized .W32 (tA G S idx (S - 4))
      (BitVec.ofNat 64 (tRem S req off))

noncomputable def tM4 (G : BitVec 64) (S idx req off : Nat) (m : Memory) : Memory :=
  m.writeSized .B8 (tA G S idx (16 * off + 1))
    (BitVec.ofNat 64 (32 * ibHdrTag5 (tRem S req off) + idx))

noncomputable def enM (G : BitVec 64) (S idx req off : Nat) (m : Memory) : Memory :=
  tM4 G S idx req off (tM3 G S idx req off (tM2 G S idx off (tM1 G S idx off m)))

/-! ## Writes -/

/-- The offset `enframe` picks. -/
noncomputable def tO (B3 : BitVec 8) (H16 : BitVec 16) (C : BitVec 64) (Z req : Nat) : Nat :=
  tOff (tOff0 B3 H16 C) ((Z - req - 4) / 16)

end Q812CI
end

section
-- module Solutions.Q851L.Q812.CoreImplP
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
/-!
# q812 level 2, Brief N: the pure commit of a claimed slot (`Q812CI`)

`__libc_malloc_impl` hands out slot `idx` of group `gid`: its bit leaves `avail_mask` and the slot
becomes a user block with a fresh allocation id (`cmS`). Every invariant of the pure state that
`MInv_v3` asks for carries over (`StateInv`, from `MExtraExcept` also `MExtraInv` and
`NoEmptyTrimmed`, `MSep`), and the user blocks gain the new block (`MAbs`).
-/

open ChachaPolyCt Arm64 Mng Q812Fr2

set_option linter.unusedVariables false

namespace Q812CI

/-! ## Bits -/

/-! ## The commit -/

/-- Group `x`, when it is group `gid`, with bit `idx` of `avail_mask` cleared and slot `idx` set to
`sl`. -/
noncomputable def cmG (gid idx : Nat) (sl : SlotStatus) (x : GroupDesc) : GroupDesc :=
  if x.groupId = gid then
    { x with availMask := x.availMask &&& ~~~(1#32 <<< idx), slots := x.slots.set idx sl }
  else x

/-- Group `x`, when it is group `gid`, with bit `idx` of `avail_mask` cleared. -/
noncomputable def clG (gid idx : Nat) (x : GroupDesc) : GroupDesc :=
  if x.groupId = gid then { x with availMask := x.availMask &&& ~~~(1#32 <<< idx) } else x

theorem cmG_len (gid idx : Nat) (sl : SlotStatus) (x : GroupDesc) :
    (cmG gid idx sl x).slots.length = x.slots.length := by
  unfold cmG; split <;> simp

/-! ## The claim's facts -/

/-! ## `StateInv` -/

/-! ## `MExtraInv`, `NoEmptyTrimmed`, regions, accounting, user blocks -/

end Q812CI
end

section
-- module Solutions.Q851L.Q812.CoreImplG
/-!
# q812 `__libc_malloc_impl` (Brief N): the claimed slot's region

`GF`: a free slot `idx` of a group `g` of a well-formed, separated state. Its region
`[12 + idx S, 12 + (idx + 1) S)` lies in a top group's mapping, off every other group's bookkeeping
bytes, every `meta_area` page and every live block (copies of `Q812Rq.GX`'s lemmas for a free slot).
`grp_slot`, `mrep_cm`: the representation after a write confined to the region that makes the slot
the committed user slot.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2

set_option linter.unusedVariables false

namespace Q812CI

open Q812Rq (InReg )

/-- A free slot of a group of a well-formed, separated state. -/
structure GF (env : HeapEnv) (st : MallocngState) (rs : List (BitVec 64 × Nat)) (L : Live)
    (g : GroupDesc) (idx : Nat) : Prop where
  hsi : StateInv st
  hsep : MSep env st rs
  habs : MAbs st L
  hg : g ∈ st.groups
  hidx : idx < g.slots.length
  hfree : ∃ h, g.slots[idx] = .free h

/-! ## The group after a write confined to one slot's region -/

end Q812CI
end

section
-- module Solutions.Q851L.Q812.CoreImplF
/-!
# q812 `__libc_malloc_impl` (Brief N): the slot `enframe` writes

`enM` writes only bytes of the slot's region, keeps permissions and VM metadata (`Wrote`), and
leaves the slot laid out as the user slot of `req` bytes at offset `off` (`SlotRep`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CI

/-- The bytes of slot `idx`'s region (from the 4 bytes before the slot to its end). -/
noncomputable def RegA (G : BitVec 64) (Z idx : Nat) (a : BitVec 64) : Prop := ∃ c, c < Z ∧ a = tA G Z idx c

end Q812CI
end

section
-- module Solutions.Q851L.Q812.CoreImplA
/-!
# q812 `__libc_malloc_impl` (Brief N): the inline claim's `avail_mask` write

The inline claim stores the head group's new `avail_mask` (the old one minus its lowest bit) at
`meta + 24`. Those four bytes are no other representation byte: the `meta` records are 40-byte
slots `base + 24 + 40 k` of page-aligned `meta_area` pages, so they miss every other `meta`
record, every free `meta`'s 16 bytes, every page's 20-byte header, the context (in the image) and
every group's footprint (in a top group's mapping, apart from the `meta_area` pages).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option linter.unusedVariables false

namespace Q812CI

/-- The `avail_mask` bytes of the group whose `meta` is `M`. -/
noncomputable def AvB (M a : BitVec 64) : Prop := ∃ j, j < 4 ∧ a = M + BitVec.ofNat 64 (24 + j)

end Q812CI
end

section
-- module Solutions.Q851L.Q812.CoreImplD
/-!
# q812 `__libc_malloc_impl` (Brief N): `MBody` across a new mapping

`Mo m m'`: every byte mapped in `m` keeps its cell in `m'` (what a non-fixed `mmap` does:
`mapZero` changes only unmapped cells). `mbody_mo`: the allocator's representation survives it.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option linter.unusedVariables false

namespace Q812CI

/-- Every byte mapped in `m` keeps its cell in `m'`. -/
noncomputable def Mo (m m' : Memory) : Prop := ∀ a, (m.perm a).isSome → m'.cells a = m.cells a

end Q812CI
end

section
-- module Solutions.Q851L.Q812.CoreImplQ
/-!
# q812 `__libc_malloc_impl` (Brief N): the claimed state `claimSlot`

`claimSlot st gPos idx` (in the `map clG` form `clS`) differs from `st` only in one group's
`avail_mask`: every region, the user blocks, the physical bytes and the counts are the same, so
`MSep`, `MAbs`, `MAnon`, `AvailInReserve`, `RegionsMapped`, `MetaAccounted`, `FlightOk` and
`MStart` carry over both ways.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option linter.unusedVariables false

namespace Q812CI

/-- `claimSlot` in the `map` form. -/
noncomputable def clS (st : MallocngState) (gid idx : Nat) : MallocngState :=
  { st with groups := st.groups.map (clG gid idx) }

end Q812CI
end

section
-- module Solutions.Q851L.Q812.CoreImplV
/-!
# q812 `__libc_malloc_impl` (Brief N): the prologue, `0x100c75c`–`0x100c794`

`stp x29, x30, [sp, #-80]!` (at the entry stack pointer, `stpPre0`), the `size_overflows` test
(not taken: `req < 2^48`), the callee-saved stores `x19`–`x25` into the frame, `mov x20, x0`, and
the `MMAP_THRESHOLD` test: on to `0x100c798` (`req ≤ 131051`) or `0x100c93c`.

`pM`: the frame's nine words; `pM_rd`: read back; `pM_wrote`: only the frame is written;
`ML`: two runs' memories agree outside a set (kept by equal writes and by writes inside it).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CI

open Q812C (TR upd)
open Q812L2

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd

/-! ## The frame -/

/-- Word `i` of the frame at `B`. -/
noncomputable def fa (B : BitVec 64) (i : Nat) : BitVec 64 := B + BitVec.ofNat 64 (8 * i)

/-! ## Two runs' memories -/

/-- `m₁` and `m₂` agree outside `A`. -/
noncomputable def ML (A : BitVec 64 → Prop) (m₁ m₂ : Memory) : Prop := ∀ a, ¬ A a → m₁.read8 a = m₂.read8 a

/-! ## The prologue run -/

end Q812CI
end

section
-- module Solutions.Q851L.Q812.CoreImplW
/-!
# q812 `__libc_malloc_impl` (Brief N): the inlined `size_to_class`, `0x100c798`–`0x100c820`

For `1 ≤ req ≤ 131051`: the small classes (`req + 3 ≤ 0x9f`: `sc = (req + 3) / 16`), otherwise the
de Bruijn lookup (table at `0x1000538`) and the two table compares (brute force over the
`8192` unit counts, `bfOk'`). The class `sc ≤ 47` has `req + 4 ≤ 16 * sizeClassUnits sc`; it is in
`w19` and `x21`.
-/

open Arm64 ChachaPolyCt Mng

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CI

open Q812C (TR upd)
open Q812L2

/-! ## Brute force -/

noncomputable def bfOk' (u : Nat) : Bool :=
  decide (1 ≤ Q812Re.bfK u ∧ Q812Re.bfB u + 3 < 48 ∧ Q812Re.bfCls u ≤ 47 ∧
    u ≤ sizeClassUnits (Q812Re.bfCls u))

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

end Q812CI
end

section
-- module Solutions.Q851L.Q812.CoreImplX
/-!
# q812 `__libc_malloc_impl` (Brief N): the lock test and the class choice, `0x100c820`–`0x100c8ac`

`need_locks` (`libc + 3`) is zero; `x24 = __malloc_lock`, `x25 = 0x1011000`; `x22` the active head
`meta` of the class. When no group is active, a small even class may move to the next coarse class
(`sc | 1`, by the usage counts). Then on to the inline claim at `0x100c8b0` (a head `meta`), or to
`alloc_slot` at `0x100ca50`. The values read (`AH`, `UB`, `AV`, `FM`) are the same in both runs.
-/

open Arm64 ChachaPolyCt Mng

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CI

open Q812C (TR upd)
open Q812L2

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-- The allocator values the class choice reads. -/
structure MX (m : Bool → Memory) (AH UB : Nat → BitVec 64) (AV FM : Nat → BitVec 32) : Prop where
  l3 : ∀ b, (m b).read8 (libcAddr + 3#64) = 0#8
  l3r : ∀ b, (m b).canRead (libcAddr + 3#64) 1 = true
  ah : ∀ b c, c < 48 → U64At (m b) (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * c)) (AH c)
  ub : ∀ b c, c < 48 → U64At (m b) (mallocCtxAddr + BitVec.ofNat 64 (0x1d0 + 8 * c)) (UB c)
  av : ∀ b c, c < 48 → AH c ≠ 0#64 → U32At (m b) (AH c + 0x18#64) (AV c)
  fm : ∀ b c, c < 48 → AH c ≠ 0#64 → U32At (m b) (AH c + 0x1c#64) (FM c)

end Q812CI
end

section
-- module Solutions.Q851L.Q812.CoreImplI
/-!
# q812 `__libc_malloc_impl` (Brief N): the inline claim, `0x100c8b0`–`0x100c8f4`

`avail_mask` of the active head `meta` is read; if zero, on to `alloc_slot` at `0x100ca50`; else
its lowest set bit `i = ctz32Pure avail` is cleared in memory, `x25` becomes the context, `w19` the
context's counter, `x21 = x23 = i` (the de Bruijn table), and on to `0x100c8f8`.
-/

open Arm64 ChachaPolyCt Mng

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CI

open Q812C (TR upd)
open Q812L2

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-- The flags of a 32-bit `ands`. -/
noncomputable def fand (r : BitVec 32) : PState := { n := r.msb, z := r == 0#32 }

/-- The memory after the claim. -/
noncomputable def clM (m : Memory) (MT : BitVec 64) (AV : BitVec 32) : Memory :=
  m.write32 (MT + 0x18#64) (AV &&& ~~~(1#32 <<< ctz32Pure AV))

end Q812CI
end

section
-- module Solutions.Q851L.Q812.CoreImplH
/-!
# q812 `__libc_malloc_impl` (Brief N): from the entry

`mcOf`: the entry context `MC` from `CtCall`'s precondition (run 1's level-2 witnesses serve both
runs). `mxOf`: the context words `lockRun`/`choiceRun` read. `mallocMain`: the prologue, the size
check, `size_to_class`, `__lock`, the class choice, then `inlinePath` or `slotPath`; requests
above `131051` go to the size-class-63 path, taken here as the hypothesis `BigK`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CI

open Q812C (TR upd)
open Q812L2

/-- The head group of class `c`. -/
noncomputable def hgOf (st : MallocngState) (c : Nat) : Option GroupDesc :=
  match (st.activeRings.getD c []).head? with
  | none => none
  | some gid => st.groups.find? (fun g => g.groupId == gid)

noncomputable def avOf (st : MallocngState) (c : Nat) : BitVec 32 :=
  match hgOf st c with
  | some g => g.availMask
  | none => 0#32

noncomputable def fmOf (st : MallocngState) (c : Nat) : BitVec 32 :=
  match hgOf st c with
  | some g => g.freedMask
  | none => 0#32

end Q812CI
end

section
-- module Solutions.Q851L.Q812.CoreImplD5
/-!
# q812 `__libc_malloc_impl` (Brief N): size-class-63 instructions and the `unmap_seq` loop

Closed forms of the size-class-63 path's instructions (`cmn`, `ands`, `cmp` on 32 bits, the
post-indexed `strb`, the mask `and`/`orr`), the step for the post-indexed store, and `seqLoop`:
the loop `0x100c9fc`–`0x100ca04` zeroing `unmap_seq`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CI

open Q812C (TR upd)
open Q812L2


section
variable {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}

/-- `n` bytes zeroed from `A`, one by one. -/
noncomputable def zz (m : Memory) (A : BitVec 64) : Nat → Memory
  | 0 => m
  | n + 1 => (zz m A n).write8 (A + BitVec.ofNat 64 n) 0#8

end

end Q812CI
end

section
-- module Solutions.Q851L.Q812.NtFree_X
open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q812NF

open Q812C (TR upd)
open Q812L2

/-- The base `E0` with the failure stream `l`. -/
noncomputable abbrev eB (E0 : State) (l : List Bool) : State := { E0 with exclFails := l }

end Q812NF
end

section
-- module Solutions.Q851L.Q812.NtFree_T1
/-!
# q812 `nontrivial_free` (Brief S): carrying `MBody` to a new pure state

`RT st st'`: every group of `st'` has a group of `st` with the same id, mapping length and address,
and `st'` has `st`'s `meta_area` pages, break and reservation count. Then `st'`'s regions lie in
`st`'s (`RT.reg`) and `MSep` carries over (`RT.msep`). `mbody_tr`: `MBody` of `st` at `s` gives
`MBody` of `st'` at `s'` from `MRep s' st'`, the same user blocks, the counts, the `meta` slots in
flight, and memory whose permissions, VM metadata and image bytes (outside the allocator's static
data) are unchanged.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812NF

/-- The fields of a group the regions use. -/
noncomputable def gKey (x : GroupDesc) : Nat × Nat × BitVec 64 := (x.groupId, x.mapPages, x.groupAddr)

/-- `st'`'s regions are among `st`'s. -/
structure RT (st st' : MallocngState) : Prop where
  sub : ∀ y ∈ st'.groups, ∃ x ∈ st.groups, gKey x = gKey y
  ma : st'.metaAreas = st.metaAreas
  bs : st'.brkStart = st.brkStart
  bc : st'.brkCur = st.brkCur
  sh : st'.metaAllocShift = st.metaAllocShift

end Q812NF
end

section
-- module Solutions.Q851L.Q812.NtFree_F1a
/-!
# q812 `nontrivial_free` (Brief S): the postcondition when no group is freed

`stM st f ar`: every group mapped by `f`, which keeps each group's id, mapping, address, `meta` and
user blocks (masks and ring links may change), and active rings `ar`. `postM`: from the new state's
invariants and representation, the contract's pure and representation clauses with nothing to unmap
(`FreedMap` with length `0`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812NF

/-- `st` with every group mapped by `f` and active rings `ar`. -/
noncomputable def stM (st : MallocngState) (f : GroupDesc → GroupDesc) (ar : List (List Nat)) : MallocngState :=
  { st with groups := st.groups.map f, activeRings := ar }

/-- `f` keeps what the regions, the user blocks and the `meta` slots use. -/
structure GM (f : GroupDesc → GroupDesc) : Prop where
  key : ∀ x, gKey (f x) = gKey x
  ub : ∀ x, UB (f x) = UB x
  ma : ∀ x, (f x).metaAddr = x.metaAddr

end Q812NF
end

section
-- module Solutions.Q851L.Q812.NtFree_E2
/-!
# q812 `nontrivial_free` (Brief S): `queue`, the state's invariants

`eP st g`, `eN st g`, `eAr st g`: the ring links and active rings after `queue` appends `g` to the
ring of its class (`R ++ [g]`, `R = st.activeRings[g.sc]`): `g` gets the old tail and head as
neighbours, the head's `prev` and the tail's `next` become `g` (both, for a one-group ring); an
empty ring becomes `[g]` with `g` its own neighbour. `UQ.siE`: `StateInv` of the new state.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

/-- The ring clause of `StateInv` for one ring. -/
noncomputable def RingOk (X : MallocngState) (sc : Nat) (ring : List Nat) : Prop :=
  ring.Nodup ∧
  (∀ gid ∈ ring, ∃ g ∈ X.groups, g.groupId = gid ∧ g.sc = sc) ∧
  (∀ gid ∈ ring.drop 1, ∀ g ∈ X.groups, g.groupId = gid →
    g.availMask = 0#32 ∧ g.freedMask ≠ 0#32) ∧
  (∀ (i : Nat) (hi : i < ring.length), ∀ g ∈ X.groups, g.groupId = ring[i]'hi →
    g.prevMeta = ringPrev (ring.map (fmeta X)) i ∧ g.nextMeta = ringNext (ring.map (fmeta X)) i)

end Q812NF
end

section
-- module Solutions.Q851L.Q812.NtFree_E4
/-!
# q812 `nontrivial_free` (Brief S): `MRep` after stores to ring links, masks and active heads

`LW st a`: `a` is a byte of the `prev`, `next` or `freed_mask` word of a group's `meta`;
`ActW a`: `a` is a byte of an active-ring head word of `__malloc_context`. `mrepL`: when memory
changes only at such bytes, and holds there the new links, masks and heads, `MRep` passes to
`stM st f ar` for any `f` that changes only those three fields.
(After `CoreFree7.mrepF`, which does this for one `freed_mask` word.)
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

/-- A byte of an active-ring head word. -/
noncomputable def ActW (a : BitVec 64) : Prop :=
  ∃ j < 384, a = mallocCtxAddr + BitVec.ofNat 64 (0x50 + j)

end Q812NF
end

section
-- module Solutions.Q851L.Q812.NtFree_K15
/-!
# q812 `nontrivial_free` (Brief S): `JD` (a group alone on its ring), `0x100b434`–`0x100b4f4`

`jdRun`: `ctx.active[sc]` (= `m`) loaded and cleared, `m->prev = m->next = 0`, the head test
(`m` was the head), the new head `0` (`cbz`), then `scRun` to `0x100b4f4`. `JDH`, `JD_of`: `JD k`
from the reads on the frame memory and `TailH` on the memory at `0x100b4f4`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812C (TR upd fsub32 fsub64 flog)
open Q812L2

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-- `ctx.active[sc]`. -/
noncomputable abbrev activeA (sc : Nat) : BitVec 64 := mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * sc)

end Q812NF
end

section
-- module Solutions.Q851L.Q812.NtFree_K17
/-!
# q812 `nontrivial_free` (Brief S): `activate_group(new head)`, `0x100b584`–`0x100b4e4`

`actRun`: the new head `N = ctx.active[sc] ≠ 0` loaded, its `avail_mask` (0: the `cbnz` to the trap
is not taken), `act = (2 << N->mem->active_idx) - 1`, `freed_mask &= ~act` by the exclusive loop,
`avail_mask = act & freed`, back to `0x100b4e4`. `mAct m N FR ai`: the memory after.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812C (TR upd fsub32 fsub64 flog)
open Q812L2

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-- The activation's mask `(2 << ai) - 1`. -/
noncomputable abbrev actM (ai : Nat) : BitVec 32 := (2#32 <<< ai) - 1#32

/-- The memory after `activate_group(N)`: `freed_mask &= ~act`, `avail_mask = act & freed`. -/
noncomputable def mAct (m : Memory) (N : BitVec 64) (FR : BitVec 32) (ai : Nat) : Memory :=
  (m.write32 (N + 0x1c#64) (FR &&& (0#32 - 2#32 <<< ai))).write32 (N + 0x18#64) (actM ai &&& FR)

end Q812NF
end

section
-- module Solutions.Q851L.Q812.NtFree_K18
/-!
# q812 `nontrivial_free` (Brief S): `JC` (dequeue from a ring with other groups), `0x100b4b4`–`0x100b4f4`

`jcRun`: `m->prev->next = m->next; m->next->prev = m->prev`; if `ctx.active[sc] == m` then
`ctx.active[sc] = m->next`; `m->prev = m->next = 0`; if `m` was the head at entry,
`activate_group(new head)` (`actRun'`); then `scRun` to `0x100b4f4`. `mDq`, `mJC`: the memories.
`JCH`, `JC_of`: `JC k` from the reads on the frame memory and `TailH` at `0x100b4f4`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812C (TR upd fsub32 fsub64 flog)
open Q812L2

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-- The unlink: `prev->next = next`, `next->prev = prev`. -/
noncomputable def mD1 (m : Memory) (Pv N : BitVec 64) : Memory := (m.write64 (Pv + 8#64) N).write64 N Pv

/-- After the unlink, the head update (when `m` heads its ring) and `m->prev = m->next = 0`. -/
noncomputable def mDq (m : Memory) (M Pv N AH : BitVec 64) (sc : Nat) : Memory :=
  (((if M = AH then (mD1 m Pv N).write64 (activeA sc) N else mD1 m Pv N).write64 M 0#64).write64
    (M + 8#64) 0#64)

end Q812NF
end

section
-- module Solutions.Q851L.Q812.NtFree_R6
/-!
# q812 `nontrivial_free` (Brief S): `MRep` of the post state for a group on no ring

The bytes `free_group` writes for a group on no ring (`EW`): the group's 40-byte `meta`, the
`prev`/`next` words of the free `meta`s, and the context words `free_meta_head` (0x10),
`usage_by_class` and `unmap_seq` (0x1d0–0x370) and `seq` (0x390). `mrepE`: `MRep` of `postE` in a
memory that differs from the entry memory only there, given the new context words and the new
free ring's links.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

/-- A `meta` slot address of some `meta_area` page. -/
noncomputable def MS (m : BitVec 64) : Prop :=
  ∃ B : BitVec 64, ∃ k, B.toNat % 4096 = 0 ∧ B.toNat + 4096 ≤ 2 ^ 48 ∧ k ≤ 100 ∧
    m = B + BitVec.ofNat 64 (24 + 40 * k)

end Q812NF
end

section
-- module Solutions.Q851L.Q812.NtFree_R37
/-!
# q812 `nontrivial_free` (Brief S): the model for `next ∉ {0, m}`

`CI X i y ri`: group `y` (position `i`) is entry `ri` of its ring, which has another member.
`stC X i M y ri`: `y` erased, the survivors relinked/activated by `fixC`, `y` erased from its
ring, `M` pushed on the free-meta ring. Basic facts: membership, ids, metas, `fmeta`.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

/-- The ring of `y`. -/
noncomputable abbrev cR (X : MallocngState) (y : GroupDesc) : List Nat := X.activeRings.getD y.sc []
/-- Its metas. -/
noncomputable abbrev cA (X : MallocngState) (y : GroupDesc) : List (BitVec 64) := (cR X y).map (fmeta X)
noncomputable abbrev cPv (X : MallocngState) (y : GroupDesc) (ri : Nat) : BitVec 64 := ringPrev (cA X y) ri
noncomputable abbrev cN (X : MallocngState) (y : GroupDesc) (ri : Nat) : BitVec 64 := ringNext (cA X y) ri

end Q812NF
end

section
-- module Solutions.Q851L.Q812.NtFree_R44
/-!
# q812 `nontrivial_free` (Brief S): `MRep` after stores to ring links, both masks and active heads

As `NtFree_E4` (`LW`, `mrepL`), with the `avail_mask` word too (`LW2`, `LkOnly2`, `mrepL2`): the
activation in `free_group`'s dequeue (`activate_group`) stores `avail_mask` and `freed_mask`.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

/-- A byte of a group's `prev`, `next`, `avail_mask` or `freed_mask` word. -/
noncomputable def LW2 (st : MallocngState) (a : BitVec 64) : Prop :=
  ∃ x ∈ st.groups, ∃ y, (y < 16 ∨ (24 ≤ y ∧ y < 32)) ∧ a = x.metaAddr + BitVec.ofNat 64 y

/-- `x` with the ring links and masks of `f x`. -/
noncomputable def LkOnly2 (f : GroupDesc → GroupDesc) (x : GroupDesc) : GroupDesc :=
  { x with prevMeta := (f x).prevMeta, nextMeta := (f x).nextMeta, availMask := (f x).availMask, freedMask := (f x).freedMask }

end Q812NF
end

section
-- module Solutions.Q851L.Q812.NtFree_R46
/-!
# q812 `nontrivial_free` (Brief S): the stores of `mJC` (dequeue from a ring with other groups)

`CJ sc M Pv N hd`: the bytes `mJC` writes (`Pv->next`, `N->prev`, `active[sc]` and `N`'s masks
when `hd`, `M`'s links). `mJC_wrote`. `md`: equal meta-slot addresses have equal slot and offset.
`cj_meta`/`cj_ctx`: bytes `mJC` leaves alone.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

/-- The bytes `mJC` writes. -/
noncomputable def CJ (sc : Nat) (M Pv N : BitVec 64) (hd : Bool) (a : BitVec 64) : Prop :=
  (hd = true ∧ ∃ j < 8, a = activeA sc + BitVec.ofNat 64 j) ∨ (∃ y < 16, a = M + BitVec.ofNat 64 y) ∨
    (∃ y, 8 ≤ y ∧ y < 16 ∧ a = Pv + BitVec.ofNat 64 y) ∨ (∃ y < 8, a = N + BitVec.ofNat 64 y) ∨
    (hd = true ∧ ∃ y, 24 ≤ y ∧ y < 32 ∧ a = N + BitVec.ofNat 64 y)

end Q812NF
end

section
-- module Solutions.Q851L.Q812.NtFree_R47
/-!
# q812 `nontrivial_free` (Brief S): the words `mJC` leaves

`JCR m M Pv N AH sc`: the entry facts for `mJC` (meta slots, distinctness, read-write words, the
metas off the image). `JCR.wN`, `wP`, `wM0`, `wM8`, `wAv`, `wFr`, `wA`: the words it stores, as read
at the end. `JCR.wrote`, `JCR.keep`: the written set and the bytes it leaves.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

/-- The entry facts for `mJC`. -/
structure JCR (m : Memory) (M Pv N AH : BitVec 64) (sc : Nat) : Prop where
  hM : MS M
  hPv : MS Pv
  hN : MS N
  hMP : M ≠ Pv
  hMN : M ≠ N
  hsc : sc < 48
  rP8 : Q772.RwN m (Pv + 8#64) 8
  rN : Q772.RwN m N 8
  r0 : Q772.RwN m M 8
  r8 : Q772.RwN m (M + 8#64) 8
  rA : M = AH → Q772.RwN m (activeA sc) 8
  r18 : M = AH → Q772.RwN m (N + 0x18#64) 4
  r1c : M = AH → Q772.RwN m (N + 0x1c#64) 4
  ni : ∀ S, (S = M ∨ S = Pv ∨ S = N) → ∀ y, y < 40 → ¬ InImage (S + BitVec.ofNat 64 y)

end Q812NF
end

section
-- module Solutions.Q851L.Q812.NtFree_R49
/-!
# q812 `nontrivial_free` (Brief S): active heads after the unlink

`CI.hd_iff`: `y` heads its ring (`M = AH`) iff `ri = 0`. `fmeta_stM`. `hdv`: the active head words
after the dequeue (`N` for `y`'s class when `y` was the head, else unchanged). `CI.ahmY`: any
state with `y`'s ring entry erased and the other metas found as in `X` has those heads.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

section
variable {X : MallocngState} {i : Nat} {y : GroupDesc} {ri : Nat}

/-- The active head words after the dequeue. -/
noncomputable def hdv (X : MallocngState) (y : GroupDesc) (ri sc : Nat) : BitVec 64 :=
  if sc = y.sc ∧ ri = 0 then cN X y ri else activeHeadMeta X sc

end

end Q812NF
end

section
-- module Solutions.Q851L.Q851.AllocSlot_A
/-!
# q812 `alloc_slot` (Brief T): the call's context and its stop

* `SPre`, `SPost`: the contract's pre- and postcondition (`ml2_allocSlotOk_v2`);
* `SC`: what both runs have at the entry;
* `QS`: the stop condition `ctCallOut_of_treach` asks;
* `CS k env d`: the contract restricted to `slotDepth sc ≤ d` (the induction's statement);
* `finalS`: `QS` at a return.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812C (TR upd)
open Q812L2
open Q812CF4 (Ag)

/-- `alloc_slot`'s precondition. -/
noncomputable def SPre (env : HeapEnv) (p : MArgs) (s : State) : Prop :=
  Mng.StateInv p.st ∧ AvailNotLazy s p.st ∧ MExtraInv p.st ∧ NoEmptyTrimmed p.st ∧
    MBody env p.L p.st p.rs p.fl s ∧ MSecPre env p s ∧
    ¬ p.sec.regs 0 ∧ ¬ p.sec.regs 1 ∧ StackOk p.stackLo (allocSlotStack p.sc) s ∧
    s.regs.read 0 = BitVec.ofNat 64 p.sc ∧ s.regs.read 1 = BitVec.ofNat 64 p.req ∧
    p.sc < 48 ∧ 1 ≤ p.req ∧ p.req + 4 ≤ Mng.sizeClassStride p.sc ∧
    (if metaShort p.st (slotDepth p.sc) then 8192 else 0) + 1081344 ≤ s.physMemAvail ∧
    1081344 ≤ p.B ∧
    (metaShort p.st (slotDepth p.sc) = true → nextReserveBytes p.st ≤ p.B) ∧
    VaRoom s.mem ((if metaShort p.st (slotDepth p.sc) then 1 else 0) + 1) p.B

/-- `alloc_slot`'s postcondition. -/
noncomputable def SPost (env : HeapEnv) (p : MArgs) (w : MOut) (s₀ s : State) : Prop :=
  MCallPost env p.L p.st p.rs p.fl p.stackLo s₀ s ∧
    s.regs.read 0 = BitVec.ofNat 64 w.idx ∧
    Mng.StateInv w.st ∧ AvailNotLazy s w.st ∧ MBody env p.L (claimSlot w.st w.gPos w.idx) w.rs p.fl s ∧
    MGrow p.st w.st p.rs w.rs p.fl s₀ s ∧
    ClaimOk p.sc p.req w.st w.gPos w.idx s

/-- q851 (v3): the state conjunct of `ml2_allocSlotOk_v3`'s strengthened post: `StateInv`, or, for a
class at least 27 (the trimmed single-slot path), `StateInvTrim`. -/
noncomputable def SIT (p : MArgs) (st : MallocngState) : Prop :=
  Mng.StateInv st ∨ (27 ≤ p.sc ∧ StateInvTrim st)

/-- q851 (v3): `SPost` with `StateInv w.st` weakened to `SIT p w.st`. -/
noncomputable def SPostT (env : HeapEnv) (p : MArgs) (w : MOut) (s₀ s : State) : Prop :=
  MCallPost env p.L p.st p.rs p.fl p.stackLo s₀ s ∧
    s.regs.read 0 = BitVec.ofNat 64 w.idx ∧
    SIT p w.st ∧ AvailNotLazy s w.st ∧ MBody env p.L (claimSlot w.st w.gPos w.idx) w.rs p.fl s ∧
    MGrow p.st w.st p.rs w.rs p.fl s₀ s ∧
    ClaimOk p.sc p.req w.st w.gPos w.idx s

/-- The stop condition. -/
noncomputable def QS (env : HeapEnv) (p : MArgs) (s : Bool → State) (S' : Bool → State) : Prop :=
  (∀ b, Arm64Ct.CallStop (s b) (S' b)) ∧ ImageLoaded (S' false) ∧ ImageLoaded (S' true) ∧
    ∃ w, Arm64Ct.LowEq (mSecOut p (fun i => i = 0#5) (s false)) (S' false) (S' true) ∧
      ∀ b, EnvKept (s b) (S' b) ∧ (S' b).dit = (s b).dit ∧ SPost env p w (s b) (S' b)

/-- The entry context. -/
structure SC (env : HeapEnv) (p : MArgs) (s : Bool → State) : Prop where
  pc : ∀ b, (s b).pc = 0x100be24#64
  run : ∀ b, (s b).status = .Running
  ld : ∀ b, ImageLoaded (s b)
  eok : ∀ b, EnvOk (s b)
  dit : ∀ b, (s b).dit = true
  al : ∀ b, (s b).sp.toNat % 16 = 0
  ra : ∀ b, (s b).regs.read 30 ∈ [0x100ca5c#64, 0x100c510#64]
  pre : ∀ b, SPre env p (s b)
  low : Arm64Ct.LowEq p.sec (s false) (s true)

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_B
/-!
# q812 `alloc_slot` (Brief T): the prologue and the first dispatch, `0x100be24`–`0x100be5c`

`stp x29, x30, [sp, #-0x60]!; mov x29, sp; stp x23, x24, [sp, #0x30]; sxtw x23, w0;
stp x21, x22, [sp, #0x20]; adrp x22, ctx; add x3, x22, #0x218; stp x25, x26, [sp, #0x40];
mov x25, x1; add x1, x23, #0xa; mov x21, x23; ldr x2, [x3, x1, lsl #3]; cbz x2; ldr w0, [x2, #0x18];
cbnz w0` and, for an empty ring, `stp x19, x20, [sp, #0x10]; stp x27, x28, [sp, #0x50]`.

* `aM`, `aM2`: the frame after the prologue (and after the lazy saves of `x19`, `x20`, `x27`, `x28`);
* `aR`: the registers after the prologue;
* `mxA`: the context words and the head group's masks at any memory that only wrote the frame;
* `proRun`: the run from the entry to the three continuations (`0x100c02c` fast claim,
  `0x100be60` empty avail mask, `0x100c0a4` `alloc_group` with an empty ring).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812C (TR upd)
open Q812L2
open Q812CF4 (Ag )
open Q812CI (fa MX hgOf avOf fmOf )

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-! ## The frame -/

/-- The frame's bytes `[B, B + 0x60)`. -/
noncomputable def FA (B : BitVec 64) (a : BitVec 64) : Prop := ∃ c, c < 0x60 ∧ a = B + BitVec.ofNat 64 c

/-- The frame base `sp - 0x60`. -/
noncomputable def aB (SP : BitVec 64) : BitVec 64 := SP + 0xffffffffffffffa0#64

/-- The memory after the prologue's four pair stores (`x29`, `x30`, `x23`, `x24`, `x21`, `x22`,
`x25`, `x26` of the entry, at `B`, `B + 8`, `B + 0x30`, …). -/
noncomputable def aM (u : State) (B : BitVec 64) : Memory :=
  (((((((u.mem.write64 (fa B 0) (u.regs.read 29)).write64 (fa B 1) (u.regs.read 30)).write64 (fa B 6)
    (u.regs.read 23)).write64 (fa B 7) (u.regs.read 24)).write64 (fa B 4) (u.regs.read 21)).write64
    (fa B 5) (u.regs.read 22)).write64 (fa B 8) (u.regs.read 25)).write64 (fa B 9) (u.regs.read 26)

/-- `aM` and the lazy saves `stp x19, x20, [sp, #0x10]; stp x27, x28, [sp, #0x50]`. -/
noncomputable def aM2 (u : State) (B : BitVec 64) : Memory :=
  ((((aM u B).write64 (fa B 2) (u.regs.read 19)).write64 (fa B 3) (u.regs.read 20)).write64 (fa B 10)
    (u.regs.read 27)).write64 (fa B 11) (u.regs.read 28)

/-- The registers after the prologue: `x29 = B`, `x23 = x21 = sc`, `x22 = 0x1011000`,
`x3 = ctx`, `x25 = req`, `x1 = sc + 10`, `x2 = ctx.active[sc]`; the rest the entry's. -/
noncomputable def aR (u : State) (B : BitVec 64) (sc req : Nat) (x2 : BitVec 64) : BitVec 5 → BitVec 64 :=
  upd (upd (upd (upd (upd (upd (upd (upd (fun j => u.regs.read j) 29#5 B) 23#5 (BitVec.ofNat 64 sc))
    22#5 0x1011000#64) 3#5 0x1011218#64) 25#5 (BitVec.ofNat 64 req)) 1#5 (BitVec.ofNat 64 (sc + 10)))
    21#5 (BitVec.ofNat 64 sc)) 2#5 x2

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_D
/-!
# q812 `alloc_slot` (Brief T): the path obligations, the recursion and the contract

The run of `alloc_slot(sc, req)` splits at the prologue's dispatch (`proRun`) and at the recursive
call `0x100c50c → 0x100be24` (nested group). The remaining path segments are named obligations,
each from a precise state shape to the stop `QS`:

* `FastK` — `0x100c02c`: the ring head has an available slot (`try_avail`'s claim and return);
* `AvK` — `0x100be60`: the ring head's `avail_mask` is zero (the rest of `try_avail`: dequeue,
  rotation, activation, `activate_group`, `decay_bounces`, the claim); it may continue into
  `alloc_group` through `GrpCont` (dequeued single full group);
* `GrpPre NI` — `0x100c0a4` (`alloc_group` from an empty ring, shape `GE`): `__malloc_alloc_meta`,
  the counts, the mapped group to the return, and the nested group up to the recursive call,
  which it hands to `NestCont` with the outer data `NI`;
* `NestPost NI` — after the recursive call returns (`0x100c510`, the inner contract's post): the
  parent slot's `enframe`, the canaries, the group set-up, `queue` and the return.

`nestCall` wires the recursive call (`treach_call` on the contract for smaller `slotDepth`),
`cs_all` is the strong induction on `slotDepth`, and `allocSlot_of` gives the published statement
from the four obligations (for any choice of the shared outer data `NI`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812C (TR upd)
open Q812L2
open Q812CI (fa hgOf avOf fmOf)

/-! ## `alloc_group`'s entry `0x100c0a4` -/

/-- How `alloc_group` is reached: from an empty ring (`none`), or after `try_avail` dequeued the
ring's only group `g`, full (`some g`). -/
noncomputable def GO (st : MallocngState) (sc : Nat) : Option GroupDesc → Prop
  | none => activeHeadMeta st sc = 0#64
  | some g => hgOf st sc = some g ∧ st.activeRings.getD sc [] = [g.groupId] ∧
      g.availMask = 0#32 ∧ g.freedMask = 0#32

/-- The memory at `0x100c0a4`: the frame (with the lazy saves), and for a dequeued group
`ctx.active[sc] := 0` (`0x100bebc`) and its `prev`, `next` zeroed (`0x100bea0`). -/
noncomputable def gM (u : State) (B : BitVec 64) (sc : Nat) : Option GroupDesc → Memory
  | none => aM2 u B
  | some g => (((aM2 u B).write64 (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * sc)) 0#64).write64
      g.metaAddr 0#64).write64 (g.metaAddr + 8#64) 0#64

/-- The registers `alloc_group` relies on at `0x100c0a4`: `x21 = x23 = sc`, `x22 = 0x1011000`,
`x25 = req`, `x29 = B`, and `x19`, `x20`, `x24`, `x26`–`x28`, `x30`, `x31` the entry's. -/
noncomputable def GR (u : State) (B : BitVec 64) (sc req : Nat) (w : BitVec 5 → BitVec 64) : Prop :=
  w 21#5 = BitVec.ofNat 64 sc ∧ w 22#5 = 0x1011000#64 ∧ w 23#5 = BitVec.ofNat 64 sc ∧
    w 25#5 = BitVec.ofNat 64 req ∧ w 29#5 = B ∧
    ∀ j : BitVec 5, (j = 19#5 ∨ j = 20#5 ∨ j = 24#5 ∨ j = 26#5 ∨ j = 27#5 ∨ j = 28#5 ∨ j = 30#5 ∨
      j = 31#5) → w j = u.regs.read j

/-- The state shape at `alloc_group`'s entry. -/
noncomputable def GE (env : HeapEnv) (p : MArgs) (s : Bool → State) (o : Option GroupDesc) (T : Bool → State) :
    Prop :=
  ∀ b, ∃ w, SV (s b) (T b) 0x100c0a4#64 (aB (s false).sp) (gM (s b) (aB (s false).sp) p.sc o) w none
    (s b).os ∧ GR (s b) (aB (s false).sp) p.sc p.req w

/-! ## The recursive call -/

/-- The inner call's entry (after `bl alloc_slot` at `0x100c50c`): parameter `p'`, the inner
precondition in both runs, return address `0x100c510`, `slotDepth` smaller. -/
structure NestCall (env : HeapEnv) (p : MArgs) (s : Bool → State) (p' : MArgs) (T : Bool → State) :
    Prop where
  pc : ∀ b, (T b).pc = 0x100be24#64
  run : ∀ b, (T b).status = .Running
  ld : ∀ b, ImageLoaded (T b)
  eok : ∀ b, EnvOk (T b)
  dit : ∀ b, (T b).dit = true
  al : ∀ b, (T b).sp.toNat % 16 = 0
  ra : ∀ b, (T b).regs.read 30 = 0x100c510#64
  spl : ∀ b, (T b).sp.toNat < (s b).sp.toNat
  pre : ∀ b, SPre env p' (T b)
  low : Arm64Ct.LowEq p'.sec (T false) (T true)
  dep : slotDepth p'.sc < slotDepth p.sc

/-- The shared data the outer call keeps across the recursive call (chosen by the provers of
`GrpPre` and `NestPost`). -/
noncomputable abbrev NIT : Type := HeapEnv → MArgs → (Bool → State) → MArgs → (Bool → State) → Prop

/-! ## The path obligations -/

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_G
/-!
# q812 `alloc_slot` (Brief T): `try_avail` with `avail_mask = 0`, the entry and the lone full group

`0x100be60`–`0x100be70`: `stp x19, x20, [sp, #0x10]; stp x27, x28, [sp, #0x50];
ldr w4, [x2, #0x1c]; ldr x0, [x2, #8]; cbnz w4` (freed mask, `next`). Then
* `freed ≠ 0`: the rotation `0x100bec4` (`AvRot`, open);
* `freed = 0`, `next ≠ m`: `dequeue` of one of several groups (`AvDeqN`, open);
* `freed = 0`, `next = m` (the ring is `[g]`): `cmp; b.eq; str xzr, [x3, x1, lsl #3]; b;
  add x0, x22, #0x218; add x1, x23, #0xa; stp xzr, xzr, [x2]; ldr x2, [x0, x1, lsl #3];
  cbnz x2; b 0x100c0a4` → `alloc_group` with `o = some g` (`GrpCont`): proved here.

`avK_of hR hN : AvK k env`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812C (TR upd fsub64)
open Q812L2
open Q812CF4 (Ag )
open Q812CI (fa clM MX hgOf avOf fmOf )

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-- The registers at `0x100be74` / `0x100bec4`: `x4 = freed`, `x0 = next`. -/
noncomputable def avR (u : State) (B : BitVec 64) (sc req : Nat) (AH : BitVec 64) (FM : BitVec 32) (NM : BitVec 64) :
    BitVec 5 → BitVec 64 :=
  upd (upd (upd (aR u B sc req AH) 0#5 0#64) 4#5 (BitVec.setWidth 64 FM)) 0#5 NM

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_H
/-!
# q812 `alloc_slot` (Brief T): the generic claim tail of `try_avail`

`AvS env p s X HW M`: the run is in `try_avail` with the pure state `X` represented at the memories
`M b`, which differ from the entry's only in the frame and the bytes `HW` (heap metadata off the
live blocks and the `meta` slots in flight, or the allocator's static data), keep the entry's
`x19`…`x30` in the frame, agree between the runs off the secrets, and grow the entry state as
`MGrow` allows.

`claimTail`: at `0x100c02c` with `x0 = avail ≠ 0` and `x2` the `meta` of the head group `h` of
`X`'s ring `sc`, and `x19`, `x20`, `x27`, `x28` restored: `claimRun`, then `finS` with `w.st = X`.
Every slow path of `AvK` ends here.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812C (TR upd)
open Q812L2
open Q812CF4 (Ag)
open Q812CI (fa clM MX hgOf avOf fmOf clS AvB ML)

/-- The frame words the return restores (`x29`, `x30`, `x21`…`x26` of the entry `u`). -/
noncomputable def FR (m : Memory) (u : State) (B : BitVec 64) : Prop :=
  m.read64 (fa B 0) = u.regs.read 29 ∧ m.read64 (fa B 1) = u.regs.read 30 ∧
    m.read64 (fa B 4) = u.regs.read 21 ∧ m.read64 (fa B 5) = u.regs.read 22 ∧
    m.read64 (fa B 6) = u.regs.read 23 ∧ m.read64 (fa B 7) = u.regs.read 24 ∧
    m.read64 (fa B 8) = u.regs.read 25 ∧ m.read64 (fa B 9) = u.regs.read 26

/-- `try_avail`'s state: pure state `X` at the memories `M`, written bytes `HW`. -/
structure AvS (env : HeapEnv) (p : MArgs) (s : Bool → State) (X : MallocngState)
    (HW : BitVec 64 → Prop) (M : Bool → Memory) : Prop where
  si : StateInv X
  mx : MExtraInv X
  net : NoEmptyTrimmed X
  body : ∀ b, MBody env p.L X p.rs p.fl { s b with mem := M b }
  anl : ∀ b, AvailNotLazy { s b with mem := M b } X
  wr : ∀ b, Q772.Wrote (fun a => FA (aB (s false).sp) a ∨ HW a) (s b).mem (M b)
  fr : ∀ b, FR (M b) (s b) (aB (s false).sp)
  hwrw : ∀ b a, HW a → IsRw (s b).mem a
  hwimg : ∀ a, HW a → InImage a → HeapStatic a
  hwfp : ∀ a, HW a → (InMRegion p.st p.rs a ∧ ¬ InLive p.L a ∧ ¬ InFlight p.fl a) ∨ HeapStatic a
  low : ML (mSecOut p (fun i => i = 0#5) (s false)).mem (M false) (M true)
  grow : ∀ b, MGrow p.st X p.rs p.rs p.fl (s b) { s b with mem := M b }
  reg : ∀ a, InMRegion X p.rs a → InMRegion p.st p.rs a

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_I
/-!
# q812 `alloc_slot` (Brief T): rotating an active ring (pure)

`try_avail` with the head group exhausted but with freed slots moves the head to `m->next`
(`*pm = m->next`): the pure ring `a :: l` becomes `l ++ [a]`.

* `rot1`, `rotSt`; `ringNext_rot`, `ringPrev_rot`, `ringOk_rot`, `si_rot`: `StateInv` is kept when
  the old head has `avail = 0` and `freed ≠ 0` (the condition on every non-head member);
* `ctx_ar`: the context's representation after the store of one `ctx.active[sc]` word;
* `mbody_ar`: `MBody` after stores into the context only (copy of `Q812CI.mbody_gen` for a change
  of the active rings);
* `rot_head`: the new head and its `meta` (`= m->next`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812CI (hgOf )
open Q812Rq (fmeta)

/-- One step of rotation. -/
noncomputable def rot1 : List Nat → List Nat
  | [] => []
  | a :: l => l ++ [a]

/-- Ring `sc` rotated by one. -/
noncomputable def rotSt (st : MallocngState) (sc : Nat) : MallocngState :=
  { st with activeRings := st.activeRings.set sc (rot1 (st.activeRings.getD sc [])) }

/-! ## The context after a store of `ctx.active[sc]` -/

/-- The 8 bytes of `ctx.active[sc]`. -/
noncomputable def ActB (sc : Nat) (a : BitVec 64) : Prop :=
  InRange (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * sc)) 8 a

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_J
/-!
# q812 `alloc_slot` (Brief T): the rotation `0x100bec4` to `0x100becc`

`mov x2, x0; str x0, [x3, x1, lsl #3]`: `*pm = m->next`, the ring rotated (`rotSt`).

* `AvAt k env`: the obligation at `0x100becc` (`try_avail` after the move of the head: the skip
  of a fully-free group, the activation test, `activate_group`, `decay_bounces`, the claim): an
  `AvS` state whose ring `sc` has every member exhausted with freed slots, `x2` its head's `meta`,
  the registers `alloc_group` would see (`GR`) and the lazy saves in the frame (`FR2`);
* `avRot_of hA : AvRot k env`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812C (TR upd)
open Q812L2
open Q812CF4 (Ag)
open Q812CI (fa hgOf avOf fmOf ML)
open Q812Rq (fmeta)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-- The lazy saves `x19`, `x20`, `x27`, `x28` in the frame. -/
noncomputable def FR2 (m : Memory) (u : State) (B : BitVec 64) : Prop :=
  m.read64 (fa B 2) = u.regs.read 19 ∧ m.read64 (fa B 3) = u.regs.read 20 ∧
    m.read64 (fa B 10) = u.regs.read 27 ∧ m.read64 (fa B 11) = u.regs.read 28

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_K
/-!
# q812 `alloc_slot` (Brief T): a rotation inside `try_avail` (generic)

`avS_rot`: from an `AvS` state whose ring `sc` is `m :: l` with every member exhausted with freed
slots, the store `ctx.active[sc] := m->next` gives the `AvS` state of `rotSt X sc` (written bytes
`HW ∨ ActB sc`); the new head and the ring condition carry over (`rot_ring`).
Used by the skip of a fully-free group (`0x100bf58`) and the move to the next group
(`0x100bf10`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812C (TR upd)
open Q812L2
open Q812CF4 (Ag)
open Q812CI (fa hgOf avOf fmOf ML)

/-- The exhausted-ring condition. -/
noncomputable def RingEx (X : MallocngState) (sc : Nat) : Prop :=
  ∀ y ∈ X.groups, y.groupId ∈ X.activeRings.getD sc [] → y.availMask = 0#32 ∧ y.freedMask ≠ 0#32

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_O
/-!
# q812 `alloc_slot` (Brief T): the activated state `acS`

`activate_group(m)`: `avail = act & freed`, `freed &= ~act` with `act = (2 << active_idx) - 1`.
`acS st gid` (`map acG`): the group `gid` so activated; every other field of every group is the
same, so the regions, user blocks, counts and `meta` addresses carry over (copies of `CoreImplQ`'s
lemmas for `clS`), and `StateInv`, `MExtraInv`, `NoEmptyTrimmed` hold when the group had
`avail = 0` and heads its ring (`si_ac`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812CI (clS clG)
open Q812NF (actM)

/-- `activate_group` on the group `gid`. -/
noncomputable def acG (gid : Nat) (x : GroupDesc) : GroupDesc :=
  { x with
    availMask := if x.groupId = gid then actM x.activeIdx &&& x.freedMask else x.availMask,
    freedMask := if x.groupId = gid then x.freedMask &&& (0#32 - 2#32 <<< x.activeIdx)
      else x.freedMask }

/-- The activated state. -/
noncomputable def acS (st : MallocngState) (gid : Nat) : MallocngState :=
  { st with groups := st.groups.map (acG gid) }

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_P
/-!
# q812 `alloc_slot` (Brief T): `MRep` of the activated state

`MkB M`: the 8 mask bytes `M + 24 .. M + 31` of the `meta` `M` (`avail_mask`, `freed_mask`).
Copies of `CoreImplA`'s lemmas for the claim's `avail_mask` write (`AvB`), widened to both masks:
`mrep_ac`: `MRep` of `acS st gid` after a write confined to the group's mask bytes that stores the
activated masks.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

/-- The mask bytes of the group whose `meta` is `M`. -/
noncomputable def MkB (M a : BitVec 64) : Prop := ∃ j, j < 8 ∧ a = M + BitVec.ofNat 64 (24 + j)


end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_R
/-!
# q812 `alloc_slot` (Brief T): `activate_group`'s exclusive loop, `0x100bff0`–`0x100c000`

`ldaxr w6, [x5]; cmp w1, w6; b.ne (not taken: nothing else writes); stlxr w6, w4, [x5];
cbnz w6, 0x100bff0`, until the store succeeds: `Q812NF.actIter`/`actLoop` (nontrivial_free's copy
at `0x100b5cc`) with the registers renamed (`actIter6`, `actLoop6`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812C (TR upd fsub32)
open Q812L2
open Q812NF (eB )

noncomputable def xSa6 (u : State) (A : BitVec 64) : State :=
  { u with exclFails := u.exclFails.tail, regs := u.regs.write 6#5 0#64, pc := u.pc + 4#64, mem := Mem.writeSized u.mem MemWidth.W32 A (u.regs.read 4#5) }

noncomputable def xFa6 (u : State) : State :=
  { u with exclFails := u.exclFails.tail, regs := u.regs.write 6#5 1#64, pc := u.pc + 4#64 }

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_S
/-!
# q812 `alloc_slot` (Brief T): `decay_bounces`' store

`decay_bounces(sc)`: when `7 ≤ sc ≤ 38` and `ctx.bounces[sc-7] ≠ 0`, the byte is decremented.
`bnSt X i x`: the pure state with `bounces[i] := x`; `ctx_bn` (`CtxRep` after the byte store),
`mbody_bn` (a copy of `mbody_ar`), `si_bn`, `avS_bn` (the `AvS` state after the store, written
bytes `HW ∨ BnB i`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812C (TR upd)
open Q812L2
open Q812CI (fa hgOf ML )

/-- The pure state after `bounces[i] := x`. -/
noncomputable def bnSt (X : MallocngState) (i : Nat) (x : BitVec 8) : MallocngState :=
  { X with bounces := X.bounces.set i x }

/-- The byte `ctx.bounces[i]`. -/
noncomputable def BnB (i : Nat) (a : BitVec 64) : Prop := a = mallocCtxAddr + BitVec.ofNat 64 (0x370 + i)

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_V
/-!
# q812 `alloc_slot` (Brief T): the extended state `exS`

The `active_idx` extension of a lone group (`0x100bf74`): `m->mem->active_idx = cnt - 1`.
`exS st gid ai` (`map exG`): the group `gid` gets `activeIdx := ai`; every other field of every
group is the same, so the regions, user blocks, counts and `meta` addresses carry over (copies of
`AllocSlot_O`'s lemmas), and `StateInv` holds when `ai` lies in `(activeIdx, lastIdx]` (`si_ex`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

/-- The extension of the group `gid` to `active_idx = ai`. -/
noncomputable def exG (gid ai : Nat) (x : GroupDesc) : GroupDesc :=
  { x with activeIdx := if x.groupId = gid then ai else x.activeIdx }

/-- The extended state. -/
noncomputable def exS (st : MallocngState) (gid ai : Nat) : MallocngState :=
  { st with groups := st.groups.map (exG gid ai) }

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_X
/-!
# q812 `alloc_slot` (Brief T): the span loop of the `active_idx` extension, `0x100bfa4`–`0x100bfb4`

`while ((span ^ (span + size - 1)) < 4096) { cnt++; span += size; }` with `span = 16 + cnt * size`
in `w1`, `cnt` in `w3`, `size` in `w6`. `lpGo size n c`: the final count within `n` rounds,
`lpDn size n c`: the loop ends within `n` rounds. `lp_dn`: for every size class but 0 and every
start count below 34 it ends within 200 rounds (checked by `decide`).
-/

open Arm64 ChachaPolyCt Mng

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812C (TR upd fsub32)
open Q812L2

/-- The loop test at count `c`. -/
noncomputable def lpT (size c : Nat) : Bool := decide ((size + (16 + c * size) - 1) ^^^ (16 + c * size) ≤ 4095)

/-- The count after at most `n` rounds. -/
noncomputable def lpGo (size : Nat) : Nat → Nat → Nat
  | 0, c => c
  | n + 1, c => if lpT size c then lpGo size n (c + 1) else c

/-- The loop ends within `n` rounds. -/
noncomputable def lpDn (size : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | n + 1, c => if lpT size c then lpDn size n (c + 1) else true

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_DQ1
/-!
# q812 `alloc_slot` (Brief T): the pure `dequeue` of a full ring head (no activation)

`try_avail` with the head `y` of ring `sc` full (`avail = freed = 0`) and not alone:
`dequeue(pm, m)` unlinks `y` (its links zero), the neighbours relinked, `*pm = m->next`; `y` stays
a group (off every ring). Unlike `free_group`'s dequeue nothing is activated.

`DI X y ri` (as `Q812NF.CI` without the slot hypothesis), `fD`, `stD`; the ring facts.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq
open Q812NF (cR cA cPv cN RingOk stM)

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812AS

/-- `y` is entry `ri` of a ring with another member. -/
structure DI (X : MallocngState) (y : GroupDesc) (ri : Nat) : Prop where
  hsi : StateInv X
  yl : y ∈ X.groups
  h48 : y.sc < 48
  hri : ri < (_root_.Q812NF.cR X y).length
  hR : (_root_.Q812NF.cR X y)[ri]'hri = y.groupId
  h2 : 2 ≤ (_root_.Q812NF.cR X y).length

/-- The groups after the dequeue stores. -/
noncomputable def fD (X : MallocngState) (y : GroupDesc) (ri : Nat) (x : GroupDesc) : GroupDesc :=
  { x with
    prevMeta := if x.groupId = y.groupId then 0#64 else
      if x.metaAddr = cN X y ri then cPv X y ri else x.prevMeta,
    nextMeta := if x.groupId = y.groupId then 0#64 else
      if x.metaAddr = cPv X y ri then cN X y ri else x.nextMeta }

/-- The state after the dequeue. -/
noncomputable def stD (X : MallocngState) (y : GroupDesc) (ri : Nat) : MallocngState :=
  stM X (fD X y ri) (X.activeRings.set y.sc ((_root_.Q812NF.cR X y).eraseIdx ri))

section
variable {X : MallocngState} {y : GroupDesc} {ri : Nat}

theorem DI.hsc (C : DI X y ri) : y.sc < X.activeRings.length := by
  have := C.hsi.2.2.2.2.2.1; have := C.h48; omega

theorem DI.A_len (C : DI X y ri) : (cA X y).length = (_root_.Q812NF.cR X y).length := List.length_map _

theorem DI.stD_len (C : DI X y ri) :
    (stD X y ri).activeRings.length = X.activeRings.length := List.length_set

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_DQ3
/-!
# q812 `alloc_slot` (Brief T): the memory after the dequeue stores, and its `MRep`

`mDq m M Pv N M sc` (the dequeue of the ring head `M`: `Pv->next = N`, `N->prev = Pv`,
`active[sc] = N`, `M->prev = M->next = 0`; no activation). `QD`, `mq_wrote`: the bytes written.
`JCR.finQ`, `wNQ`, `wPQ`, `wMQ`, `wAQ`, `keepQ`: the words read at the end. `DI.ahmY`: the active
heads of `stD`. `mrepD`: `MRep` of `stD` by `mrepL2`.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

/-- The bytes the dequeue writes. -/
noncomputable def QD (sc : Nat) (M Pv N : BitVec 64) (a : BitVec 64) : Prop :=
  (∃ j < 8, a = activeA sc + BitVec.ofNat 64 j) ∨ CJ sc M Pv N false a

end Q812NF
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GA1
/-!
# q812 `alloc_slot` (Brief T): the dequeue of a lone full group (pure state and `MRep`)

`try_avail` with the ring `sc` equal to `[y]` and `y` full: `ctx.active[sc] = 0`,
`y->prev = y->next = 0` (`0x100bebc`, `0x100bea0`), then `alloc_group`. The pure state is
`stD X y 0` again (the ring emptied, `y`'s links zero; every other group unchanged).

`DS X y`; `DS.si` (`StateInv`), `DS.mrep` (`MRep` at the memory `gM … (some y)`).
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq
open Q812NF (cR cA cPv cN RingOk stM LW2 ActW hdv)

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812AS

/-- `y` is the only member of its ring. -/
structure DS (X : MallocngState) (y : GroupDesc) : Prop where
  hsi : StateInv X
  yl : y ∈ X.groups
  h48 : y.sc < 48
  hR : _root_.Q812NF.cR X y = [y.groupId]

section
variable {X : MallocngState} {y : GroupDesc}

theorem DS.hsc (C : DS X y) : y.sc < X.activeRings.length := by
  have := C.hsi.2.2.2.2.2.1; have := C.h48; omega

theorem DS.stD_len (C : DS X y) : (stD X y 0).activeRings.length = X.activeRings.length :=
  List.length_set

/-! ## The memory -/

/-- The bytes written: `ctx.active[sc]` and `y`'s links. -/
noncomputable def SW (sc : Nat) (M : BitVec 64) (a : BitVec 64) : Prop :=
  (∃ j < 8, a = Q812NF.activeA sc + BitVec.ofNat 64 j) ∨ (∃ k < 16, a = M + BitVec.ofNat 64 k)

/-- The memory after the lone dequeue. -/
noncomputable def mS (m : Memory) (M : BitVec 64) (sc : Nat) : Memory :=
  ((m.write64 (Q812NF.activeA sc) 0#64).write64 M 0#64).write64 (M + 8#64) 0#64

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GA2
/-!
# q812 `alloc_slot` (Brief T): `alloc_group`'s entry `0x100c0a4` with a pure state

`GS env p s X HW M`: at `alloc_group`'s entry the ring `sc` of the pure state `X` is empty, `X`
differs from `p.st` only in group links and rings (`gm`), and `X` represents the memory `M`
(`MBody`, the invariants, the written bytes `HW`, the frame words, the two runs' agreement).
`gs_none` (entry from an empty ring: `X = p.st`), `gs_some` (after the lone dequeue:
`X = stD p.st g 0`).

`GrpA k env NI`: the obligation at `0x100c0a4` from a `GS` state. `grpPre_of hA : GrpPre k env NI`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812CI (fa hgOf ML)
open Q812NF (cR cA cPv cN )
open Q812L2
open Q812C (TR upd)

/-- A state at `alloc_group`'s entry. -/
structure GS (env : HeapEnv) (p : MArgs) (s : Bool → State) (X : MallocngState)
    (HW : BitVec 64 → Prop) (M : Bool → Memory) : Prop where
  si : StateInv X
  mx : MExtraInv X
  net : NoEmptyTrimmed X
  body : ∀ b, MBody env p.L X p.rs p.fl { s b with mem := M b }
  anl : ∀ b, AvailNotLazy { s b with mem := M b } X
  wr : ∀ b, Q772.Wrote (fun a => FA (aB (s false).sp) a ∨ HW a) (s b).mem (M b)
  fr : ∀ b, FR (M b) (s b) (aB (s false).sp)
  fr2 : ∀ b, FR2 (M b) (s b) (aB (s false).sp)
  hwrw : ∀ b a, HW a → IsRw (s b).mem a
  hwimg : ∀ a, HW a → InImage a → HeapStatic a
  hwfp : ∀ a, HW a → (InMRegion p.st p.rs a ∧ ¬ InLive p.L a ∧ ¬ InFlight p.fl a) ∨ HeapStatic a
  low : ML (mSecOut p (fun i => i = 0#5) (s false)).mem (M false) (M true)
  gm : ∃ f ar, Q812NF.GM f ∧ X = Q812NF.stM p.st f ar
  emp : X.activeRings.getD p.sc [] = []

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GA3
/-!
# q812 `alloc_slot` (Brief T): the call of `__malloc_alloc_meta` at `0x100c0b8`

`GRM`: the registers at `__malloc_alloc_meta`'s entry `0x100bb2c` (after `alloc_group`'s
`adrp`/`add`/`ldrh`/`lsl`/`ubfiz`/`bl`). `pA p s₀ X`: the call's parameter (the outer secrets after
a call, the pure state `X`, the rest of `p`).

`GrpM k env NI`: the obligation after `__malloc_alloc_meta` returns (its published post).
`metaCall`: the call itself, by `ml2_allocMetaOk_v3` and `treach_call`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812CI (fa hgOf ML)
open Q812L2
open Q812C (TR upd)

/-- The registers at `__malloc_alloc_meta`'s entry from `alloc_group`. -/
noncomputable def GRM (u : State) (B : BitVec 64) (sc req : Nat) (w : BitVec 5 → BitVec 64) : Prop :=
  w 0#5 = 0x10004d8#64 ∧ w 21#5 = BitVec.ofNat 64 sc ∧ w 22#5 = 0x1011000#64 ∧
    w 23#5 = BitVec.ofNat 64 sc ∧ w 24#5 = BitVec.ofNat 64 (sizeClassUnits sc * 16) ∧
    w 25#5 = BitVec.ofNat 64 req ∧ w 26#5 = 0x1000000#64 ∧
    w 27#5 = BitVec.ofNat 64 (sizeClassUnits sc * 16) ∧ w 29#5 = B ∧ w 30#5 = 0x100c0bc#64 ∧
    ∀ j : BitVec 5, (j = 19#5 ∨ j = 20#5 ∨ j = 28#5 ∨ j = 31#5) → w j = u.regs.read j

/-- The parameter of the `__malloc_alloc_meta` call. -/
noncomputable def pA (p : MArgs) (S0 : State) (X : MallocngState) : MArgs :=
  { p with sec := mSecOut p (fun i => i = 0#5) S0, st := X }

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GA5
/-!
# q812 `alloc_slot` (Brief T): after `__malloc_alloc_meta`, `0x100c0bc` to the count tables

`mov x19, x0; cbz x0` (not taken: the new `meta` is a carved slot, nonzero); `add x0, x22, #0x218;
add x1, x23, #0x3a; adrp x2; cmp w21, #8; ldr x4, [x2, #0xfa8]` (page size `4096`);
`ldr x2, [x0, x1, lsl #3]` (`usage_by_class[sc]`); `b.gt` to the medium classes `0x100c118`, else
the small classes `0x100c0e0`.

`PM`: the call's result. `KR`: the registers there. Obligations `GrpS` (small, `sc ≤ 8`) and
`GrpD` (medium, `8 < sc`); `grpM_of hS hD : GrpM k env NI`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd fsub32)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-- The result of the `__malloc_alloc_meta` call entered at `T`. -/
structure PM (env : HeapEnv) (p : MArgs) (s : Bool → State) (X : MallocngState) (T : Bool → State)
    (w : MOut) (U : Bool → State) : Prop where
  stop : ∀ b, Arm64Ct.CallStop (T b) (U b)
  ld : ∀ b, ImageLoaded (U b)
  low : Arm64Ct.LowEq (mSecOut (pA p (s false) X) (fun i => i = 0#5) (T false)) (U false) (U true)
  post : ∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit ∧
    Q812AM3.APost env (pA p (s false) X) w (T b) (U b)

/-- The registers at the count tables: `x19 = m`, `x2 = usage_by_class[sc]`, `x4 = 4096`, and
`x20`–`x29` the return state's. -/
noncomputable def KR (u : State) (X : MallocngState) (sc : Nat) (v : BitVec 5 → BitVec 64) : Prop :=
  v 19#5 = u.regs.read 0 ∧ v 2#5 = X.usageByClass.getD sc 0#64 ∧ v 4#5 = 4096#64 ∧
    ∀ j : BitVec 5, 20 ≤ j.toNat → j.toNat ≤ 29 → v j = u.regs.read j

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GA6
/-!
# q812 `alloc_slot` (Brief T): the group's slot count, small classes `0x100c0e0`–`0x100c114`

`cnt = small_cnt_tab[sc][i]` for the first `i < 2` with `4 * small_cnt_tab[sc][i] ≤ usage`, else
`i = 2` (`add x0, x23, x23, lsl #1; adr x1, small_cnt_tab; add x3, x1, x0; ldrb w20, [x1, x0];
ubfiz x0, x20, #2, #8; cmp x0, x2; b.ls; ldrb w20, [x3, #1]; …; ldrb w20, [x3, #2]; b`).

`cntOf sc u`: the count (small classes `cS`, medium classes `cM`: `med_cnt_tab[sc & 3]` halved
while even and `usage < 4 * cnt`, then while `size * cnt > 0xfffff`). `KR2`, obligation `GrpK`
(at `0x100c158` with `x20 = cntOf sc usage`). `grpS_of hK : GrpS k env NI`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd fsub64)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-- `small_cnt_tab[sc][i]`. -/
noncomputable def sT (sc i : Nat) : Nat := (scriptElfAt (0x560 + 3 * sc + i)).toNat

/-- The small classes' count. -/
noncomputable def cS (sc u : Nat) : Nat :=
  if 4 * sT sc 0 ≤ u then sT sc 0 else if 4 * sT sc 1 ≤ u then sT sc 1 else sT sc 2

/-- `med_cnt_tab[sc & 3]`. -/
noncomputable def mT (sc : Nat) : Nat := (scriptElfAt (0x558 + sc % 4)).toNat

/-- Halve while even and `u < 4 * c` (at most `n` rounds). -/
noncomputable def hvU (u : Nat) : Nat → Nat → Nat
  | 0, c => c
  | n + 1, c => if c % 2 = 0 ∧ u < 4 * c then hvU u n (c / 2) else c

/-- Halve while `size * c > 0xfffff` (at most `n` rounds). -/
noncomputable def hvS (size : Nat) : Nat → Nat → Nat
  | 0, c => c
  | n + 1, c => if 0xfffff < size * c then hvS size n (c / 2) else c

/-- The medium classes' count. -/
noncomputable def cM (sc u : Nat) : Nat := hvS (sizeClassUnits sc * 16) 6 (hvU u 6 (mT sc))

/-- The count `alloc_group` picks for class `sc` at usage `u`. -/
noncomputable def cntOf (sc u : Nat) : Nat := if sc ≤ 8 then cS sc u else cM sc u

/-- The registers at `0x100c158`: `KR` and `x20 = cnt`. -/
noncomputable def KR2 (u : State) (X : MallocngState) (sc cnt : Nat) (v : BitVec 5 → BitVec 64) : Prop :=
  v 19#5 = u.regs.read 0 ∧ v 2#5 = X.usageByClass.getD sc 0#64 ∧ v 4#5 = 4096#64 ∧
    v 20#5 = BitVec.ofNat 64 cnt ∧
    ∀ j : BitVec 5, 21 ≤ j.toNat → j.toNat ≤ 29 → v j = u.regs.read j

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GA8
/-!
# q812 `alloc_slot` (Brief T): the size test, `0x100c158`–`0x100c17c` and `0x100c1d4`–`0x100c1f4`

`sxtw x28, w20; cmp w20, #1; lsr x1, x4, #1` (`pagesize / 2 = 2048`); `b.eq` to the `cnt == 1`
adjustment (`size + 16 ≤ 2048`: `cnt = 2`, back to the test; else straight to the mapped group);
`mul x0, x24, x28; add x3, x0, #16; cmp x3, x1; b.ls` to the nested group `0x100c488`, else
`lsl w6, w20, #2; sxtw x6, w6` and the mapped group `0x100c180`.

`c2 sc u`: the count after the adjustment. `KR3`; obligations `GrpMap` (`0x100c180`,
`2048 < size * c2 + 16`) and `GrpNst` (`0x100c488`, `size * c2 + 16 ≤ 2048`);
`grpK_of hP hN' : GrpK k env NI`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd fsub32 fsub64)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds
  Q772.ldVal Mem.readSized

/-- The count after the `cnt == 1` adjustment. -/
noncomputable def c2 (sc u : Nat) : Nat :=
  if cntOf sc u = 1 ∧ sizeClassUnits sc * 16 + 16 ≤ 2048 then 2 else cntOf sc u

/-- The registers after the size test: `KR2` with `x20 = x28 = c`, `x1 = 2048`,
`x0 = size * c`, and `x21`–`x27`, `x29` the return state's. -/
noncomputable def KR3 (u : State) (X : MallocngState) (sc c : Nat) (v : BitVec 5 → BitVec 64) : Prop :=
  v 19#5 = u.regs.read 0 ∧ v 2#5 = X.usageByClass.getD sc 0#64 ∧ v 4#5 = 4096#64 ∧
    v 20#5 = BitVec.ofNat 64 c ∧ v 28#5 = BitVec.ofNat 64 c ∧ v 1#5 = 2048#64 ∧
    v 0#5 = BitVec.ofNat 64 (sizeClassUnits sc * 16 * c) ∧
    ∀ j : BitVec 5, 21 ≤ j.toNat → j.toNat ≤ 29 → j ≠ 28#5 → v j = u.regs.read j

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GA9
/-!
# q812 `alloc_slot` (Brief T): the nested group's `size_to_class`, `0x100c488`–`0x100c508`

`cmp x0, #0x90; add x1, x0, #0xc; lsr x25, x0, #4; b.ls` (`q = size * cnt / 16 ≤ 9`: class `q`),
else the inlined de Bruijn `size_to_class` of `u = q + 1` (as `CoreImplW.clsBig`, with one more
`orr lsr #16` smear step, a no-op for `u ≤ 128`), ending in `cinc w25, w25, hi`; then `mov w0, w25`.

`KR4`; obligation `GrpNC` at the `bl` `0x100c50c` (`x0 = x25 = sizeToClassFromQ q`,
`x1 = size * cnt + 12`); `grpNst_of hC : GrpNst k env NI`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd fsub64)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-- The registers at the nested `bl`: `x19 = m`, `x20 = x28 = cnt`, `x1 = size * cnt + 12`,
`x0 = x25 = sizeToClassFromQ (units * cnt)`, and `x21`–`x29` (but `x25`, `x28`) the return state's. -/
noncomputable def KR4 (u : State) (sc c : Nat) (v : BitVec 5 → BitVec 64) : Prop :=
  v 19#5 = u.regs.read 0 ∧ v 20#5 = BitVec.ofNat 64 c ∧ v 28#5 = BitVec.ofNat 64 c ∧
    v 1#5 = BitVec.ofNat 64 (16 * (sizeClassUnits sc * c) + 12) ∧
    v 0#5 = BitVec.ofNat 64 (sizeToClassFromQ (sizeClassUnits sc * c)) ∧
    v 25#5 = BitVec.ofNat 64 (sizeToClassFromQ (sizeClassUnits sc * c)) ∧
    ∀ j : BitVec 5, 21 ≤ j.toNat → j.toNat ≤ 29 → j ≠ 25#5 → j ≠ 28#5 → v j = u.regs.read j

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GA10
/-!
# q812 `alloc_slot` (Brief T): the arithmetic of the nested call

When the nested group is taken (`size * c2 + 16 ≤ 2048`, `GrpNst`/`GrpNC`), the count is at least 2,
and the inner call's class `j = sizeToClassFromQ (units * c2)` and request `size * c2 + 12` satisfy
the inner precondition's arithmetic: `sc < j < 48`, `sc < 24`, `req' + 4 ≤ sizeClassStride j`,
`slotDepth j < slotDepth sc` and `allocSlotStack j + 96 ≤ allocSlotStack sc`
(`nest_arith`, brute force over `sc < 48`, `c ≤ 32`).

The `bl alloc_slot` at `0x100c50c`: `GrpIn` (at the inner entry `0x100be24`, `x30 = 0x100c510`),
`grpNC_of hI : GrpNC`, `grpPre_of_MI hk hP hI : GrpPre k env NI`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd)

/-- The brute-force table. -/
noncomputable def nestOk (sc c : Nat) : Bool :=
  decide (2 ≤ c → sizeClassUnits sc * 16 * c + 16 ≤ 2048 →
    sc < sizeToClassFromQ (sizeClassUnits sc * c) ∧ sizeToClassFromQ (sizeClassUnits sc * c) < 48 ∧
      sc < 24 ∧
      16 * (sizeClassUnits sc * c) + 12 + 4 ≤ sizeClassStride (sizeToClassFromQ (sizeClassUnits sc * c)))


/-- The inner precondition without the parts `grpChoose_of` derives (the stack bound, `x0`, `x1`,
the class and request arithmetic). -/
noncomputable def SPreRest (env : HeapEnv) (p' : MArgs) (u : State) : Prop :=
  Mng.StateInv p'.st ∧ AvailNotLazy u p'.st ∧ MExtraInv p'.st ∧ NoEmptyTrimmed p'.st ∧
    MBody env p'.L p'.st p'.rs p'.fl u ∧ MSecPre env p' u ∧ ¬ p'.sec.regs 0 ∧ ¬ p'.sec.regs 1 ∧
    (∀ a, stackBelow p'.stackLo u.sp a → IsRw u.mem a ∧ ¬ InImage a) ∧
    (if metaShort p'.st (slotDepth p'.sc) then 8192 else 0) + 1081344 ≤ u.physMemAvail ∧
    1081344 ≤ p'.B ∧ (metaShort p'.st (slotDepth p'.sc) = true → nextReserveBytes p'.st ≤ p'.B) ∧
    VaRoom u.mem ((if metaShort p'.st (slotDepth p'.sc) then 1 else 0) + 1) p'.B


/-- `SPreRest` without the stack's permissions (derived by `stk_V`). -/
noncomputable def SPreRest2 (env : HeapEnv) (p' : MArgs) (u : State) : Prop :=
  Mng.StateInv p'.st ∧ AvailNotLazy u p'.st ∧ MExtraInv p'.st ∧ NoEmptyTrimmed p'.st ∧
    MBody env p'.L p'.st p'.rs p'.fl u ∧ MSecPre env p' u ∧ ¬ p'.sec.regs 0 ∧ ¬ p'.sec.regs 1 ∧
    (if metaShort p'.st (slotDepth p'.sc) then 8192 else 0) + 1081344 ≤ u.physMemAvail ∧
    1081344 ≤ p'.B ∧ (metaShort p'.st (slotDepth p'.sc) = true → nextReserveBytes p'.st ≤ p'.B) ∧
    VaRoom u.mem ((if metaShort p'.st (slotDepth p'.sc) then 1 else 0) + 1) p'.B


/-- `SPreRest2` without the allocator state's parts (from alloc_meta's post, `grpChoose3_of`). -/
noncomputable def SPreRest3 (env : HeapEnv) (p' : MArgs) (u : State) : Prop :=
  MSecPre env p' u ∧ ¬ p'.sec.regs 0 ∧ ¬ p'.sec.regs 1 ∧
    (if metaShort p'.st (slotDepth p'.sc) then 8192 else 0) + 1081344 ≤ u.physMemAvail ∧
    1081344 ≤ p'.B ∧ (metaShort p'.st (slotDepth p'.sc) = true → nextReserveBytes p'.st ≤ p'.B) ∧
    VaRoom u.mem ((if metaShort p'.st (slotDepth p'.sc) then 1 else 0) + 1) p'.B

/-- `SPreRest3` without the secrets (`p'.sec = secN`, `grpChoose4_of`): the budgets. -/
noncomputable def SPreRest4 (p' : MArgs) (u : State) : Prop :=
  (if metaShort p'.st (slotDepth p'.sc) then 8192 else 0) + 1081344 ≤ u.physMemAvail ∧
    1081344 ≤ p'.B ∧ (metaShort p'.st (slotDepth p'.sc) = true → nextReserveBytes p'.st ≤ p'.B) ∧
    VaRoom u.mem ((if metaShort p'.st (slotDepth p'.sc) then 1 else 0) + 1) p'.B


/-- `SPreRest4` without the physical budget and `p'.B` (`grpChoose5_of`, with `p'.B = p.B`). -/
noncomputable def SPreRest5 (p' : MArgs) (u : State) : Prop :=
  (metaShort p'.st (slotDepth p'.sc) = true → nextReserveBytes p'.st ≤ p'.B) ∧
    VaRoom u.mem ((if metaShort p'.st (slotDepth p'.sc) then 1 else 0) + 1) p'.B

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GA11
/-!
# q812 `alloc_slot` (Brief T): the mapped group's `is_bouncing` / `account_bounce`, `0x100c180`–`0x100c1f4`

`add x5, x22, #0x218` (`ctx`); `sub w3, w21, #7; cmp w3, #31; ldrb w1, [x5, #0x390]` (`seq`);
`b.hi` (class outside `7..38`: `mov w7, #1; mov w5, #0`); else `unmap_seq[sc-7]`, `bounces[sc-7]`,
`w5 = bounces > 99` (`is_bouncing`), `w7 = !w5`, and when `unmap_seq[sc-7] ≠ 0` and
`seq - unmap_seq[sc-7] ≤ 9` the store `bounces[sc-7] = bounces ≥ 99 ? 150 : bounces + 1`.
All paths meet at `0x100c200`: obligation `GrpMB`; `grpMap_of hB : GrpMap`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd fsub32 fsub64)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds
  Q772.ldVal Mem.readSized

/-- `bounces[sc - 7]`, `unmap_seq[sc - 7]`. -/
noncomputable def bOf (st : MallocngState) (sc : Nat) : BitVec 8 := st.bounces.getD (sc - 7) 0#8
noncomputable def uOf (st : MallocngState) (sc : Nat) : BitVec 8 := st.unmapSeq.getD (sc - 7) 0#8

/-- `is_bouncing(sc)`. -/
noncomputable def isBnc (st : MallocngState) (sc : Nat) : Bool :=
  decide (7 ≤ sc ∧ sc ≤ 38 ∧ 99 < (bOf st sc).toNat)

/-- Whether `account_bounce(sc)` runs: a recent unmap of the class. -/
noncomputable def acct (st : MallocngState) (sc : Nat) : Bool :=
  decide (7 ≤ sc ∧ sc ≤ 38 ∧ uOf st sc ≠ 0#8 ∧ st.seq.toNat ≤ (uOf st sc).toNat + 9)

/-- The new `bounces` byte. -/
noncomputable def bNew (x : BitVec 8) : BitVec 8 := if 99 ≤ x.toNat then 0x96#8 else x + 1#8

noncomputable def bAddr (sc : Nat) : BitVec 64 := mallocCtxAddr + BitVec.ofNat 64 (0x370 + (sc - 7))

/-- The memory after the bounce accounting. -/
noncomputable def bMem (m : Memory) (st : MallocngState) (sc : Nat) : Memory :=
  if acct st sc then m.write8 (bAddr sc) (bNew (bOf st sc)) else m

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GA12
/-!
# q812 `alloc_slot` (Brief T): the mapped group's `step_seq`, `0x100c200`–`0x100c210`

`add x3, x22, #0x218` (`ctx`); `cmp w1, #0xff; b.eq 0x100c358` (wrap: obligation `GrpMW`);
`add w1, w1, #1; strb w1, [x3, #0x390]` (`seq + 1`), then `0x100c214`: obligation `GrpMS`.
`grpMB_of hS hW : GrpMB`; `grpPre_of_MSW hk hS hW hC : GrpPre`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd fsub32 fsub64)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds
  Q772.ldVal Mem.readSized

/-- `ctx->seq`. -/
noncomputable def seqAddr : BitVec 64 := mallocCtxAddr + 0x390#64

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GA13
/-!
# q812 `alloc_slot` (Brief T): the mapped group's tests at `0x100c214`–`0x100c22c`

`cmp w21, #0x1f; cset w1, le; bics wzr, w1, w21; b.ne 0x100c37c` (class `≤ 31` and even: obligation
`GrpMA`); `cmp w7, #0; ccmp x2, x6, #2, ne; b.lo 0x100c394` (not bouncing and `usage < 4·cnt`: obligation
`GrpMR`, count reduction); otherwise `0x100c230` (obligation `GrpMC`).
`grpMS_of hA hR hC : GrpMS`; `grpPre_of_MT hk hA hR hC hW hN8 : GrpPre`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd fsub32 fsub64)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds
  Q772.ldVal Mem.readSized

/-- `w1 = (sc <= 31)` after `cset w1, le`. -/
noncomputable def leV (sc : Nat) : BitVec 64 := if decide (31 < sc) = true then 0#64 else 1#64

/-- The flags of `bics wzr, w1, w21`. -/
noncomputable def bF (x : BitVec 64) (sc : Nat) : PState :=
  { n := (BitVec.setWidth 32 x).msb && !(BitVec.ofNat 32 sc).msb,
    z := BitVec.setWidth 32 x &&& ~~~BitVec.ofNat 32 sc == 0#32 }

/-- Count reduction's guard: not bouncing and `usage < 4·cnt`. -/
noncomputable def redC (p : MArgs) (X : MallocngState) : Prop :=
  isBnc X p.sc = false ∧ (X.usageByClass.getD p.sc 0#64).toNat <
    (BitVec.ofNat 64 (4 * c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat)).toNat

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GA14
/-!
# q812 `alloc_slot` (Brief T): the even small class's paired usage, `0x100c37c`–`0x100c390`

`add w1, w21, #1; add x3, x22, #0x218; add x1, x3, w1, sxtw #3; ldr x1, [x1, #0x1d0]`
(`usage_by_class[sc+1]`), `add x2, x2, x1`, `b 0x100c224` (back to the bouncing / usage test with
`x2 = usage[sc] + usage[sc+1]`): obligation `GrpMAJ`. `grpMA_of hJ : GrpMA`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd fsub32 fsub64)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds
  Q772.ldVal Mem.readSized

/-- `usage_by_class[sc+1]` and its address. -/
noncomputable def uN (X : MallocngState) (sc : Nat) : BitVec 64 := X.usageByClass.getD (sc + 1) 0#64
noncomputable def uA (sc : Nat) : BitVec 64 := mallocCtxAddr + BitVec.ofNat 64 (0x1d0 + 8 * (sc + 1))

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GA15
/-!
# q812 `alloc_slot` (Brief T): the even small class's second pass through `0x100c224`–`0x100c22c`

`cmp w7, #0; ccmp x2, x6, #2, ne; b.lo 0x100c394` with `x2 = usage[sc] + usage[sc+1]`: count
reduction (obligation `GrpMAR`) or `0x100c230` (obligation `GrpMAC`). `grpMAJ_of hR hC : GrpMAJ`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd fsub32 fsub64)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds
  Q772.ldVal Mem.readSized

/-- The paired class's count-reduction guard. -/
noncomputable def redC2 (p : MArgs) (X : MallocngState) : Prop :=
  isBnc X p.sc = false ∧ (X.usageByClass.getD p.sc 0#64 + uN X p.sc).toNat <
    (BitVec.ofNat 64 (4 * c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat)).toNat

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GA16
/-!
# q812 `alloc_slot` (Brief T): count reduction, `0x100c394`–`0x100c3e8`

`and w1, w21, #3`, then by `sc % 4` and the group size `A = size·cnt` against `4096 << k`:
`sc%4 = 0`: `A > 32768 → cnt = 3`, `A > 8192 → cnt = 5`; `sc%4 = 1`: `A > 32768 → cnt = 2`;
`sc%4 = 2`: `A > 16384 → cnt = 3`; otherwise no change (`0x100c230`). A new count goes to
`0x100c3ec` with `x0 = x20 = cnt`. One generic theorem `red_of` over the register predicate serves
both entries (`GrpMR`: usage of `sc`; `GrpMAR`: paired usage): `grpMR_of`, `grpMAR_of`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd fsub32 fsub64)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds
  Q772.ldVal Mem.readSized

/-- The reduced count, if any. -/
noncomputable def newCnt (sc A : Nat) : Option Nat :=
  if sc % 4 = 0 then (if 32768 < A then some 3 else if 8192 < A then some 5 else none)
  else if sc % 4 = 1 then (if 32768 < A then some 2 else none)
  else if sc % 4 = 2 then (if 16384 < A then some 3 else none)
  else none

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GA17
/-!
# q812 `alloc_slot` (Brief T): count reduction for both entries

`grpMR_of h0 h3 : GrpMR` and `grpMAR_of h0 h3 : GrpMAR` from `red_of` (GA16): obligations at
`0x100c230` (no new count) and `0x100c3ec` (new count `n` in `x0`, `x20`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd)

/-- The group size `size · cnt`. -/
noncomputable def gA (X : MallocngState) (sc : Nat) : Nat :=
  sizeClassUnits sc * 16 * c2 sc (X.usageByClass.getD sc 0#64).toNat

/-- The stepped memory. -/
noncomputable def mSq (U : Bool → State) (X : MallocngState) (sc : Nat) (b : Bool) : Memory :=
  (bMem (U b).mem X sc).writeSized .B8 seqAddr (BitVec.ofNat 64 (X.seq.toNat + 1))

/-- The side conditions of the two entries. -/
noncomputable def cR (p : MArgs) (X : MallocngState) : Prop := ¬ (p.sc ≤ 31 ∧ p.sc % 2 = 0) ∧ redC p X
noncomputable def cAR (p : MArgs) (X : MallocngState) : Prop := (p.sc ≤ 31 ∧ p.sc % 2 = 0) ∧ redC2 p X

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GA18
/-!
# q812 `alloc_slot` (Brief T): the reduced group's size, `0x100c3ec`–`0x100c404`

`mul x0, x24, x0; sub x3, x4, #1; mov x26, #-16; sub x26, x26, x0; add x0, x0, #16;
and x26, x26, x3; add x26, x26, x0`: `x0 = size·n + 16`, `x3 = 4095`, `x26` the page-rounded group
mapping size, then trimming at `0x100c408`. Generic `t3ec_of`; `grpRedS_of` for both entries.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds
  Q772.ldVal Mem.readSized

/-- `x26` after the size computation for the group size `a`. -/
noncomputable def rnd (a : BitVec 64) : BitVec 64 := ((0xfffffffffffffff0#64 - a) &&& 4095#64) + (a + 16#64)

/-- Registers at `0x100c408` from the predicate `R0` and the group size `a`. -/
noncomputable def K408 (R0 : (BitVec 5 → BitVec 64) → Prop) (a : BitVec 64) (v : BitVec 5 → BitVec 64) : Prop :=
  ∃ v0, R0 v0 ∧ (∀ j : BitVec 5, j ≠ 0#5 → j ≠ 3#5 → j ≠ 26#5 → v j = v0 j) ∧
    v 0#5 = a + 16#64 ∧ v 3#5 = 4095#64 ∧ v 26#5 = rnd a

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GA19
/-!
# q812 `alloc_slot` (Brief T): the group size and the trimming test, `0x100c230`–`0x100c25c`

`smull x27, w27, w20` (`a = 16·units·cnt`), `cmp w20, #7`, `sub x3, x4, #1`, `mov x26, #-16`,
`sub x26, x26, x27`, `eor w1, w5, #1`, `cset w0, le`, `add x27, x27, #16`, `and x26, x26, x3`,
`tst w0, w1`, `add x26, x26, x27`, `b.ne 0x100c408`: trimming (`cnt ≤ 7` and not bouncing) at
`0x100c408`, else the `mmap` set-up at `0x100c260`. Generic `t230_of`; `e230_of` for an entry
predicate; `grpMC_of`, `grpMAC_of`, `grpRedN_of`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd fsub32 fsub64)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds
  Q772.ldVal Mem.readSized

/-- Registers after `0x100c25c` from `R0` and the group size `a`. -/
noncomputable def K230 (R0 : (BitVec 5 → BitVec 64) → Prop) (a : BitVec 64) (v : BitVec 5 → BitVec 64) : Prop :=
  ∃ v0, R0 v0 ∧ (∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → j ≠ 3#5 → j ≠ 26#5 → j ≠ 27#5 → v j = v0 j) ∧
    v 3#5 = 4095#64 ∧ v 26#5 = rnd a ∧ v 27#5 = a + 16#64

/-- The flags of `tst w0, w1` for `w0 = !q`, `w1 = !r`. -/
noncomputable def tF (q r : Bool) : PState := { n := false, z := q || r, c := false, v := false }

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GA20
/-!
# q812 `alloc_slot` (Brief T): the three entries to `0x100c230`

`GrpMC` (no count reduction tried), `GrpMAC` (paired class, no reduction tried) and `GrpRedN`
(reduction tried, count kept) all run `t230_of` (GA19): obligations `GrpX` at `0x100c408`
(trimming) and `0x100c260` (`mmap` set-up). `grpPre_of_MZ` collects the remaining obligations.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd)

/-- Trimming condition: `cnt ≤ 7` and not bouncing. -/
noncomputable def trimC (p : MArgs) (X : MallocngState) : Prop :=
  c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat ≤ 7 ∧ isBnc X p.sc = false

noncomputable def ntrimC (p : MArgs) (X : MallocngState) : Prop := ¬ trimC p X

/-- `R` with `x1` freed. -/
noncomputable def RF1 (R : State → MallocngState → Nat → Nat → (BitVec 5 → BitVec 64) → Prop) :
    State → MallocngState → Nat → Nat → (BitVec 5 → BitVec 64) → Prop :=
  fun u X sc c v => ∃ v0, R u X sc c v0 ∧ ∀ j : BitVec 5, j ≠ 1#5 → v j = v0 j

noncomputable def cMC (p : MArgs) (X : MallocngState) : Prop := ¬ (p.sc ≤ 31 ∧ p.sc % 2 = 0) ∧ ¬ redC p X
noncomputable def cMAC (p : MArgs) (X : MallocngState) : Prop := (p.sc ≤ 31 ∧ p.sc % 2 = 0) ∧ ¬ redC2 p X
noncomputable def cRN (C : MArgs → MallocngState → Prop) (p : MArgs) (X : MallocngState) : Prop :=
  C p X ∧ newCnt p.sc (gA X p.sc) = none

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GA21
/-!
# q812 `alloc_slot` (Brief T): single-slot trimming, `0x100c408`–`0x100c450`

`rr = round_up(req + 20, 4096)` in `x25`; if `rr < 16·units + 16` the group is one slot of `rr`
bytes (`x26 = rr`, `w20 = 1`); else if `rr < 16384` nothing changes; else if `usage ≥ 2·cnt`
nothing changes, otherwise one slot. All paths go to the `mmap` set-up `0x100c260`. Generic
`trim_of` over the register predicate; the outcomes are listed by `TrimRes`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd fsub32 fsub64)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds
  Q772.ldVal Mem.readSized

/-- `round_up(req + 20, 4096)`. -/
noncomputable def rrq (req : Nat) : BitVec 64 :=
  ((0xffffffffffffffec#64 - BitVec.ofNat 64 req) &&& 4095#64) + (BitVec.ofNat 64 req + 20#64)

/-- The trimming outcomes: new `x26` and `x20`. -/
noncomputable def TrimRes (rr y26 x2 : BitVec 64) (u16 cnt : Nat) (n26 n20 : BitVec 64) : Prop :=
  (rr.toNat < u16 + 16 ∧ n26 = rr ∧ n20 = 1#64) ∨
  (u16 + 16 ≤ rr.toNat ∧ rr.toNat < 16384 ∧ n26 = y26 ∧ n20 = BitVec.ofNat 64 cnt) ∨
  (u16 + 16 ≤ rr.toNat ∧ 16384 ≤ rr.toNat ∧ 2 * cnt ≤ x2.toNat ∧ n26 = y26 ∧ n20 = BitVec.ofNat 64 cnt) ∨
  (u16 + 16 ≤ rr.toNat ∧ 16384 ≤ rr.toNat ∧ x2.toNat < 2 * cnt ∧ n26 = rr ∧ n20 = 1#64)

/-- Registers at `0x100c260` after trimming. -/
noncomputable def KT (R0 : (BitVec 5 → BitVec 64) → Prop) (rr n26 n20 : BitVec 64) (v : BitVec 5 → BitVec 64) : Prop :=
  ∃ v0, R0 v0 ∧ (∀ j : BitVec 5, j ≠ 0#5 → j ≠ 20#5 → j ≠ 25#5 → j ≠ 26#5 → v j = v0 j) ∧
    v 25#5 = rr ∧ v 26#5 = n26 ∧ v 20#5 = n20

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GA22
/-!
# q812 `alloc_slot` (Brief T): trimming for every entry

`trim_of` (GA21) for the four `GrpX … 0x100c408 … trimC` entries (`grpXtrim_of`) and the two
reduced-count entries `GrpT408` (`grpT408_of`): obligations at the `mmap` set-up `0x100c260` with the
trimming outcome `TrimRes`. `grpPre_of_MM` collects every remaining obligation.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd)

noncomputable def uS (p : MArgs) (X : MallocngState) : BitVec 64 := X.usageByClass.getD p.sc 0#64
noncomputable def uP (p : MArgs) (X : MallocngState) : BitVec 64 := X.usageByClass.getD p.sc 0#64 + uN X p.sc

/-- The group size `16·units·cnt` as a 64-bit value. -/
noncomputable def gAv (p : MArgs) (X : MallocngState) : BitVec 64 :=
  BitVec.ofNat 64 (sizeClassUnits p.sc * 16) * BitVec.ofNat 64 (c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat)

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GA23
/-!
# q812 `alloc_slot` (Brief T): the `mmap` arguments, `0x100c260`–`0x100c278`

`mov x1, x26; mov x5, #0; mov w4, #-1; mov w3, #0x22; mov w2, #3; mov x0, #0; bl mmap`: the state at
`mmap`'s entry `0x100d114` with `x30 = 0x100c27c` (`mm_of`, generic). Every `0x100c260` obligation is
lifted to the `mmap` entry (`grpX_mm`, `grpXT_mm`, `grpTT_mm`); `grpPre_of_MMM` collects them.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds
  Q772.ldVal Mem.readSized

/-- Registers at `mmap`'s entry: `R0`'s, with the arguments `(0, len, 3, 0x22, -1, 0)` and the return. -/
noncomputable def MmR (R0 : (BitVec 5 → BitVec 64) → Prop) (len : BitVec 64) (v : BitVec 5 → BitVec 64) : Prop :=
  ∃ v0, R0 v0 ∧ (∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → j ≠ 2#5 → j ≠ 3#5 → j ≠ 4#5 → j ≠ 5#5 → j ≠ 30#5 →
      v j = v0 j) ∧
    v 0#5 = 0#64 ∧ v 1#5 = len ∧ v 2#5 = 3#64 ∧ v 3#5 = 0x22#64 ∧ v 4#5 = 0xffffffff#64 ∧ v 5#5 = 0#64 ∧
    v 30#5 = 0x100c27c#64

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GM1
/-!
# q812 `alloc_slot` (Brief T): the mapped group's set-up, part 1 (`0x100c27c`–`0x100c2c4`)

After `mmap` returned `x0 = base`: `cmn x0, #1; b.eq` (not taken: `base < 2^48`), then the start of
the group's set-up: `x26 = len >> 12` (pages), `x3 = m->flags` word with the pages inserted
(`bfi x3, x26, #12, #52`) stored back, `x1 = (0xff0 / size) - 1` clamped to `[0, cnt - 1]` (the
`active_idx`), `x2 = cnt - 1`, `x28 = sxtw cnt`, `ctx.mmap_counter += 1`.

`segA`: generic in the memory and the registers.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds
  Q772.ldVal Mem.readSized

/-! ## Values -/

/-- `len >> 12`. -/
noncomputable def pgV (len : BitVec 64) : BitVec 64 := len >>> 12

/-- The `meta` flags word with the pages inserted (`bfi x3, x26, #12, #52`). -/
noncomputable def x3aV (y len : BitVec 64) : BitVec 64 := y &&& 4095#64 ||| (pgV len &&& 4503599627370495#64) <<< 12

/-- `w - 1` on 32 bits. -/
noncomputable def sub1V (x : BitVec 64) : BitVec 64 :=
  BitVec.setWidth 64 (AddWithCarry32 (BitVec.setWidth 32 x) 4294967294#32 true).fst

/-- `w + 1` on 32 bits. -/
noncomputable def add1V (x : BitVec 64) : BitVec 64 :=
  BitVec.setWidth 64 (AddWithCarry32 (BitVec.setWidth 32 x) 1#32 false).fst

/-- The flags of `cmp w, w'`. -/
noncomputable def cmpF (x y : BitVec 64) : PState := (AddWithCarry32 (BitVec.setWidth 32 x) (~~~BitVec.setWidth 32 y) true).snd

/-- The flags of `cmp w, #0`. -/
noncomputable def cmp0F (x : BitVec 64) : PState := (AddWithCarry32 (BitVec.setWidth 32 x) 4294967295#32 true).snd

/-- `csel w, wx, wy, lt`. -/
noncomputable def selLT (p : PState) (x y : BitVec 64) : BitVec 64 :=
  BitVec.setWidth 64 (BitVec.setWidth 32 (if p.n = p.v then BitVec.setWidth 64 (BitVec.setWidth 32 y)
    else BitVec.setWidth 64 (BitVec.setWidth 32 x)))

/-- `csel w, wx, wzr, ge`. -/
noncomputable def selGE (p : PState) (x : BitVec 64) : BitVec 64 :=
  BitVec.setWidth 64 (BitVec.setWidth 32 (if p.n = p.v then BitVec.setWidth 64 (BitVec.setWidth 32 x) else 0#64))

/-- `(0xff0 / size) - 1`. -/
noncomputable def w1aV (sz : Nat) : BitVec 64 := sub1V (0xff0#64 / BitVec.ofNat 64 sz)

/-- `active_idx`: `w1aV` clamped below `cnt` and at `0`. -/
noncomputable def aiV (sz c : Nat) : BitVec 64 :=
  selGE (cmp0F (selLT (cmpF (w1aV sz) (BitVec.ofNat 64 c)) (w1aV sz) (sub1V (BitVec.ofNat 64 c))))
    (selLT (cmpF (w1aV sz) (BitVec.ofNat 64 c)) (w1aV sz) (sub1V (BitVec.ofNat 64 c)))

/-- The memory after the flags word and the `mmap_counter` stores. -/
noncomputable def mA2 (m : Memory) (mA len : BitVec 64) (cn : BitVec 32) : Memory :=
  (m.writeSized .X64 (mA + 0x20#64) (x3aV (m.read64 (mA + 0x20#64)) len)).writeSized .W32
    (mallocCtxAddr + 0x0c#64) (add1V (BitVec.setWidth 64 cn))

/-! ## Instructions -/

/-! ## The run -/

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GM2
/-!
# q812 `alloc_slot` (Brief T): the mapped group's set-up, part 2 (`0x100c2c8`–`0x100c348`)

`usage_by_class[sc] += cnt`, `m->avail_mask = (2 << active_idx) - 1`, `m->mem = base`,
`m->freed_mask = (2 << (cnt - 1)) - 1 - avail`, `base->meta = m`, `base->active_idx`,
`m->avail_mask -= 1` (the claim of slot 0), the low half of the flags word (`last_idx`, `freeable`,
`sizeclass`), then `cbz m->next` (taken) to `queue` at `0x100c6f0`.

`segB`: generic in the memory and the registers; `mB` is the memory it leaves.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds
  Q772.ldVal Mem.readSized

/-! ## Values -/

/-- `&usage_by_class[sc]`. -/
noncomputable def uAd (sc : Nat) : BitVec 64 := mallocCtxAddr + BitVec.ofNat 64 (0x1d0 + 8 * sc)

noncomputable def lslv32 (x s : BitVec 64) : BitVec 64 := BitVec.setWidth 64 (BitVec.setWidth 32 x <<< (s.toNat % 32))
noncomputable def and32 (x imm : BitVec 64) : BitVec 64 := BitVec.setWidth 64 (BitVec.setWidth 32 x) &&& imm
noncomputable def orr32 (x imm : BitVec 64) : BitVec 64 := BitVec.setWidth 64 (BitVec.setWidth 32 x) ||| imm
noncomputable def orrL6 (x y : BitVec 64) : BitVec 64 :=
  BitVec.setWidth 64 (BitVec.setWidth 32 x) ||| BitVec.setWidth 64 (BitVec.setWidth 32 y <<< 6)
noncomputable def orr0 (x y : BitVec 64) : BitVec 64 :=
  BitVec.setWidth 64 (BitVec.setWidth 32 x) ||| BitVec.setWidth 64 (BitVec.setWidth 32 y)
noncomputable def mvn32 (x : BitVec 64) : BitVec 64 := BitVec.setWidth 64 (~~~BitVec.setWidth 32 x)
noncomputable def add32 (x y : BitVec 64) : BitVec 64 :=
  BitVec.setWidth 64 (AddWithCarry32 (BitVec.setWidth 32 x) (BitVec.setWidth 32 y) false).fst
noncomputable def bfi5 (x y : BitVec 64) : BitVec 64 :=
  BitVec.setWidth 64 (BitVec.setWidth 32 x) &&& 4294967264#64 ||| BitVec.setWidth 64 (BitVec.setWidth 32 y) &&& 31#64

/-- `avail_mask = (2 << active_idx) - 1`. -/
noncomputable def avV (a1 : BitVec 64) : BitVec 64 := sub1V (lslv32 2#64 a1)
/-- `freed_mask = (2 << (cnt - 1)) + ~avail`. -/
noncomputable def frV (a1 c2 : BitVec 64) : BitVec 64 := add32 (lslv32 2#64 c2) (mvn32 (avV a1))
/-- The group header byte 8 with `active_idx` in its low 5 bits. -/
noncomputable def hdV (hb : BitVec 8) (a1 : BitVec 64) : BitVec 64 := bfi5 (BitVec.setWidth 64 hb) a1
/-- The low half of the flags word. -/
noncomputable def w2V (sc : Nat) (c2 : BitVec 64) (H : BitVec 16) : BitVec 64 :=
  orr0 (orrL6 (orr32 (and32 c2 31#64) 32#64) (and32 (BitVec.ofNat 64 sc) 63#64))
    (and32 (BitVec.setWidth 64 H) 4294963200#64)

/-- The memory after the first six stores of `segB`. -/
noncomputable def mB6 (m : Memory) (mA base : BitVec 64) (sc : Nat) (u x28 a1 c2 : BitVec 64) (hb : BitVec 8) : Memory :=
  (((((m.writeSized .X64 (uAd sc) (u + x28)).writeSized .W32 (mA + 0x18#64) (avV a1)).writeSized .X64
    (mA + 0x10#64) base).writeSized .W32 (mA + 0x1c#64) (frV a1 c2)).writeSized .X64 base mA).writeSized
    .B8 (base + 8#64) (hdV hb a1)

/-- The memory after the eight stores of `segB`. -/
noncomputable def mB (m : Memory) (mA base : BitVec 64) (sc : Nat) (u x28 a1 c2 : BitVec 64) (hb : BitVec 8)
    (H : BitVec 16) : Memory :=
  ((mB6 m mA base sc u x28 a1 c2 hb).writeSized .W32 (mA + 0x18#64) (sub1V (avV a1))).writeSized .H16
    (mA + 0x20#64) (w2V sc c2 H)

/-! ## Facts -/

/-! ## Instructions -/

/-! ## The run -/

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GM3
/-!
# q812 `alloc_slot` (Brief T): `queue` and the return (`0x100c6f0`–`0x100c074`)

`assert(!m->prev)` (`cbz`, taken), the ring `ctx.active[sc]` empty (`cbz`, taken to `0x100c734`):
`m->prev = m->next = m`, `ctx.active[sc] = m`, `x0 = 0`; the restores of `x19`, `x20`, `x27`, `x28`
(`0x100c740`), then `b 0x100c064`: the restores of `x21`–`x26`, `x29`, `x30` and `ret`.

`segC`: generic in the memory and the registers; `mC` is the memory it leaves.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds
  Q772.ldVal Mem.readSized

/-- `&ctx.active[sc]`. -/
noncomputable def aAd (sc : Nat) : BitVec 64 := mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * sc)

/-- The memory after `queue` into an empty ring. -/
noncomputable def mC (m : Memory) (mA : BitVec 64) (sc : Nat) : Memory :=
  ((m.write64 mA mA).write64 (mA + 8#64) mA).writeSized .X64 (aAd sc) mA

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GM4
/-!
# q812 `alloc_slot` (Brief T): the mapped group from `mmap`'s return to `alloc_slot`'s return

`segAC` chains `segA` (`0x100c27c`), `segB` (`0x100c2c8`) and `segC` (`0x100c6f0` to the `ret`), with
every memory hypothesis stated on the memory at `0x100c27c` (the memory `mmap` leaves) and kept through
the stores. `mGF` is the memory at the return.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd)

/-- The low half of the flags word after `segA`'s store. -/
noncomputable def hHV (m : Memory) (mA len : BitVec 64) : BitVec 16 :=
  BitVec.setWidth 16 (x3aV (m.read64 (mA + 0x20#64)) len)

/-- The memory at `alloc_slot`'s return on the mapped-group path: the memory at `0x100c27c` with
`segA`'s, `segB`'s and `segC`'s stores. -/
noncomputable def mGF (m : Memory) (mA x len : BitVec 64) (cn : BitVec 32) (sc c sz : Nat) (u : BitVec 64)
    (hb : BitVec 8) : Memory :=
  mC (mB (mA2 m mA len cn) mA x sc u (sxtwV (BitVec.ofNat 64 c)) (aiV sz c) (sub1V (BitVec.ofNat 64 c)) hb
    (hHV m mA len)) mA sc

/-! ## Keeping bytes through stores -/

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GM6
/-!
# q812 `alloc_slot` (Brief T): the ten `mmap`-entry obligations from one generic proof

`grpM_gen`: every `mmap`-entry obligation of `grpPre_of_MMM` is `mmAC` (`AllocSlot_GM5`) at the memory
`mSq`, the frame base `aB sp`, the registers `MmG` (the `mmap` arguments, `x19 = meta`, `x20 = cnt`,
`x21`–`x24` alloc_meta's return state's, `x26 = len`). The `(cnt, len)` pairs the ten paths can reach are
`GLen`. What `mmAC` needs of the memory and the stack at `mmap`'s entry is `MF` (obligation `GrpMMem`);
what is left at `alloc_slot`'s return is `GrpMRet` (the pure state with the new root group, `SPost`).

`ten_of`: the ten arguments `hAT … hCM` of `grpPre_of_MMM` from `GrpMMem` and `GrpMRet`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd)

/-- `cnt` before any reduction or trimming. -/
noncomputable abbrev cc (p : MArgs) (X : MallocngState) : Nat := c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat

/-- The `(cnt, len)` pairs reaching `mmap` on the ten mapped-group paths. -/
noncomputable def GLen (p : MArgs) (X : MallocngState) (c : Nat) (len : BitVec 64) : Prop :=
  ((cRN cAR p X ∨ cMAC p X ∨ cRN cR p X ∨ cMC p X) ∧ ntrimC p X ∧ c = cc p X ∧ len = rnd (gAv p X)) ∨
  ((cRN cAR p X ∨ cMAC p X) ∧ trimC p X ∧ (c = 1 ∨ c = cc p X) ∧
    TrimRes (rrq p.req) (rnd (gAv p X)) (uP p X) (sizeClassUnits p.sc * 16) (cc p X) len
      (BitVec.ofNat 64 c)) ∨
  ((cRN cR p X ∨ cMC p X) ∧ trimC p X ∧ (c = 1 ∨ c = cc p X) ∧
    TrimRes (rrq p.req) (rnd (gAv p X)) (uS p X) (sizeClassUnits p.sc * 16) (cc p X) len
      (BitVec.ofNat 64 c)) ∨
  (∃ n, newCnt p.sc (gA X p.sc) = some n ∧ (c = 1 ∨ c = n) ∧
    ((cAR p X ∧ TrimRes (rrq p.req)
        (rnd (BitVec.ofNat 64 (sizeClassUnits p.sc * 16) * BitVec.ofNat 64 n)) (uP p X)
        (sizeClassUnits p.sc * 16) n len (BitVec.ofNat 64 c)) ∨
     (cR p X ∧ TrimRes (rrq p.req)
        (rnd (BitVec.ofNat 64 (sizeClassUnits p.sc * 16) * BitVec.ofNat 64 n)) (uS p X)
        (sizeClassUnits p.sc * 16) n len (BitVec.ofNat 64 c))))

/-- The memory and stack facts `mmAC` needs at `mmap`'s entry (`B = aB sp`, memory `mSq`, `mA` the new
`meta`), with `cn` = `ctx.mmap_counter` and `u` = `ctx.usage_by_class[sc]`. -/
structure MF (p : MArgs) (s U : Bool → State) (X : MallocngState) (len : BitVec 64)
    (cn : Bool → BitVec 32) (u : Bool → BitVec 64) : Prop where
  x0e : ∀ b, (U b).regs.read 0 = (U false).regs.read 0
  hal : (aB (s false).sp).toNat % 16 = 0
  hB : 0x40 ≤ (aB (s false).sp).toNat
  hBf : (aB (s false).sp).toNat + 0x60 < 2 ^ 64
  hle : ∀ b, (aB (s false).sp + 0x60#64).toNat ≤ (s b).sp.toNat
  hra : ∀ b, (0x100c074#64 : BitVec 64) ≠ (s b).regs.read 30
  hW : ∀ b a, Win (aB (s false).sp) 0x40 a → IsRw (mSq U X p.sc b) a
  hl0 : len.toNat ≠ 0
  hlB : len.toNat ≤ 0x7ffffffffffffffe
  hsz : BitVec.ofNat 64 (sizeClassUnits p.sc * 16) ≠ 0#64
  hgap : ∀ b, ∃ base, ValidMmapAddr (mSq U X p.sc b) base (pageAlignUp len.toNat)
  hph : ∀ b, pageAlignUp len.toNat ≤ (U b).os.physMemAvail
  hpe : ∀ a, (mSq U X p.sc false).perm a = (mSq U X p.sc true).perm a
  hve : ∀ a, (mSq U X p.sc false).vmMeta a = (mSq U X p.sc true).vmMeta a
  hpo : (U false).os.physMemAvail = (U true).os.physMemAvail
  hA : ((U false).regs.read 0).toNat + 64 < 2 ^ 64
  dMC : ((U false).regs.read 0).toNat + 40 ≤ mallocCtxAddr.toNat ∨
    mallocCtxAddr.toNat + 0x398 ≤ ((U false).regs.read 0).toNat
  dWA : ∀ a, Win (aB (s false).sp) 0x40 a →
    a.toNat < ((U false).regs.read 0).toNat ∨ ((U false).regs.read 0).toNat + 40 ≤ a.toNat
  dWC : ∀ a, Win (aB (s false).sp) 0x40 a → a.toNat < mallocCtxAddr.toNat ∨ mallocCtxAddr.toNat + 0x398 ≤ a.toNat
  hCm : ∀ b i, i < 0x398 → ((mSq U X p.sc b).perm (mallocCtxAddr + BitVec.ofNat 64 i)).isSome
  hrA : ∀ b i, i < 40 → IsRw (mSq U X p.sc b) ((U false).regs.read 0 + BitVec.ofNat 64 i)
  hcn : ∀ b, U32At (mSq U X p.sc b) (mallocCtxAddr + 0x0c#64) (cn b)
  hu : ∀ b, U64At (mSq U X p.sc b) (uAd p.sc) (u b)
  hpv : ∀ b, U64At (mSq U X p.sc b) ((U false).regs.read 0) 0#64
  hnx : ∀ b, U64At (mSq U X p.sc b) ((U false).regs.read 0 + 8#64) 0#64
  hac : ∀ b, U64At (mSq U X p.sc b) (aAd p.sc) 0#64
  hfr : ∀ b o, o + 8 ≤ 0x60 → Q772.RwN (mSq U X p.sc b) (aB (s false).sp + BitVec.ofNat 64 o) 8

/-- The registers at `alloc_slot`'s return: `x0 = 0`, the callee-saved ones restored from the frame. -/
noncomputable def RetR (mm : Memory) (B z : BitVec 64) (r : BitVec 5 → BitVec 64) : Prop :=
  r 0#5 = 0#64 ∧ r 19#5 = mm.read64 (B + 0x10#64) ∧ r 20#5 = mm.read64 (B + 0x10#64 + 8#64) ∧
    r 21#5 = mm.read64 (B + 0x20#64) ∧ r 22#5 = mm.read64 (B + 0x20#64 + 8#64) ∧
    r 23#5 = mm.read64 (B + 0x30#64) ∧ r 24#5 = mm.read64 (B + 0x30#64 + 8#64) ∧
    r 25#5 = mm.read64 (B + 0x40#64) ∧ r 26#5 = mm.read64 (B + 0x40#64 + 8#64) ∧
    r 27#5 = mm.read64 (B + 0x50#64) ∧ r 28#5 = mm.read64 (B + 0x50#64 + 8#64) ∧
    r 29#5 = mm.read64 B ∧ r 30#5 = mm.read64 (B + 8#64) ∧ r 31#5 = z

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GM7
/-!
# q812 `alloc_slot` (Brief T): the ten `mmap`-entry obligations

Each of `grpPre_of_MMM`'s ten mapped-group arguments is `grpM_gen` (`AllocSlot_GM6`) at its `(cnt, len)`
(a `GLen` case) and with its register predicate weakened to `MmG`. `ten_of` packages them;
`grpPre_of_GM` is `grpPre_of_MMM` with the ten replaced by the two residuals `GrpMMem`, `GrpMRet`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd)

/-- `x19 = meta` and `x21`–`x24` alloc_meta's return state's. -/
noncomputable def BG (u : State) (v : BitVec 5 → BitVec 64) : Prop :=
  v 19#5 = u.regs.read 0 ∧ v 21#5 = u.regs.read 21#5 ∧ v 22#5 = u.regs.read 22#5 ∧
    v 23#5 = u.regs.read 23#5 ∧ v 24#5 = u.regs.read 24#5

/-- `BG` and `x20 = cnt`. -/
noncomputable def PB (u : State) (c : Nat) (v : BitVec 5 → BitVec 64) : Prop := BG u v ∧ v 20#5 = BitVec.ofNat 64 c

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GM8
/-!
# q812 `alloc_slot` (Brief T): the `seq` wrap, `0x100c358`–`0x100c378`

`ctx.seq = 255`: `add x1, x3, #0x350; add x3, x3, #0x370`, the loop `strb wzr, [x1], #1; cmp x3, x1; b.ne`
zeroing `ctx.unmap_seq[0..32)` (`wLoop`, the size-class-63 `seqLoop` at these addresses with `x3` the
bound), `add x1, x22, #0x218; mov w3, #1; strb w3, [x1, #0x390]` (`ctx.seq = 1`), `b 0x100c214`.

`grpMW_of`: `GrpMW` from `GrpMSW`, the obligation at `0x100c214` with the wrapped memory `mW` and the
registers `KRW` (`KRB`'s, `x1 = ctx`, `x3 = 1`). `GrpMS` cannot serve: its memory is
`bMem … ⟨seq + 1⟩` and its registers `x1 = seq + 1`, `x3 = ctx`; `GrpMSW` is the variant for the wrap.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd)
open Q812CI (zz )

/-- `&ctx.unmap_seq`. -/
noncomputable def uqA : BitVec 64 := mallocCtxAddr + 0x350#64

/-- The memory after the wrap: `unmap_seq` zeroed, `seq = 1`. -/
noncomputable def mW (m : Memory) : Memory := (zz m uqA 32).writeSized .B8 seqAddr 1#64

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP1
/-!
# q812 `alloc_slot` (Brief T, nested path): the `__malloc_alloc_meta` call on the v4 contract

Namespace `Q812AS.V4`: a variant of the chain `metaCall` (GA3) → `grpA_of` (GA4) whose
continuation also receives the last conjunct of the published `ml2_allocMetaOk_v4` (`Ex`: when a
ready `meta` slot existed, alloc_meta keeps the reservations and `metaAllocShift`).

* `Ex p X w`, `PM` (the old `Q812AS.PM` plus `Ex`), `GrpM` (the old obligation plus `Ex`);
* `metaCall` (copy of `Q812AS.metaCall` with `ml2_allocMetaOk_v4`), `grpA_of`, `grpPre_of_M`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.V4

open Q812CI (fa hgOf ML)
open Q812L2
open Q812C (TR upd)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-- The last conjunct of alloc_meta's v4 post, for the call parameter `pA p _ X`. -/
noncomputable def Ex (p : MArgs) (X : MallocngState) (w : MOut) : Prop :=
  metaShort X 1 = false → w.rs = p.rs ∧ w.st.metaAllocShift = X.metaAllocShift

/-- The result of the `__malloc_alloc_meta` call entered at `T` (v4). -/
structure PM (env : HeapEnv) (p : MArgs) (s : Bool → State) (X : MallocngState) (T : Bool → State)
    (w : MOut) (U : Bool → State) : Prop extends Q812AS.PM env p s X T w U where
  ex : Ex p X w

end Q812AS.V4
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP9
/-!
# q812 `alloc_slot` (Brief T): the strengthened induction (variant of `AllocSlot_D`)

The published contract is too weak as its own induction hypothesis for the nested group: after
`alloc_slot(j)` returns, the outer call needs ring `sc` still empty (its `queue` must make the new
group the head for `ClaimOk`), no second `meta_area` page carved in the chain, and no group
removed. `SPost` states none of these (`ctx` lies in the footprint `MFp`).

`Ext p w`: rings of classes below `p.sc` unchanged; no `meta_area` page carved when `slotDepth p.sc`
metas were ready; the group list does not shrink. `RegNew p w s₀`: the output's regions were regions
or unmapped at entry. `SPostX = SPost ∧ Ext ∧ RegNew`, `QSX`, `CSX`; the path
obligations `FastKX`, `AvKX`, `GrpPreX`, `NestPostX` (as in `AllocSlot_D` with `QSX`, the inner
call's `Ext` available to `NestPostX`); `nestCallX`, `asBodyX`, `cs_allX` (strong induction on
`slotDepth`) and **`allocSlot_ofX NI hF hA hG hN`**, of the published type (`SPostX` weakened
to `SPost` by `treach_mono`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812C (TR upd)
open Q812L2
open Q812CI (fa hgOf avOf fmOf)

/-- What every call keeps besides `SPost` (used by the outer call of a nested group). -/
noncomputable def Ext (p : MArgs) (w : MOut) : Prop :=
  (∀ c, c < p.sc → w.st.activeRings.getD c [] = p.st.activeRings.getD c []) ∧
  (metaShort p.st (slotDepth p.sc) = false → w.st.metaAreas.length = p.st.metaAreas.length) ∧
  p.st.groups.length ≤ w.st.groups.length

/-- Every allocator region of the output was a region at entry or unmapped then (as
alloc_meta's post states; the outer call writes the parent slot inside the inner output's
regions). -/
noncomputable def RegNew (p : MArgs) (w : MOut) (s₀ : State) : Prop :=
  ∀ a, InMRegion w.st w.rs a → InMRegion p.st p.rs a ∨ s₀.mem.perm a = none

/-- The strengthened postcondition. -/
noncomputable def SPostX (env : HeapEnv) (p : MArgs) (w : MOut) (s₀ s : State) : Prop :=
  SPostT env p w s₀ s ∧ Ext p w ∧ RegNew p w s₀

/-- The stop condition with `SPostX`. -/
noncomputable def QSX (env : HeapEnv) (p : MArgs) (s : Bool → State) (S' : Bool → State) : Prop :=
  (∀ b, Arm64Ct.CallStop (s b) (S' b)) ∧ ImageLoaded (S' false) ∧ ImageLoaded (S' true) ∧
    ∃ w, Arm64Ct.LowEq (mSecOut p (fun i => i = 0#5) (s false)) (S' false) (S' true) ∧
      ∀ b, EnvKept (s b) (S' b) ∧ (S' b).dit = (s b).dit ∧ SPostX env p w (s b) (S' b)

/-- The strengthened contract restricted to `slotDepth sc ≤ d`. -/
noncomputable def CSX (k : State → State) (env : HeapEnv) (d : Nat) : Prop :=
  Arm64Ct.CtCallOut ImageLoaded EnvOk EnvKept [0x100ca5c#64, 0x100c510#64] InMain
    (Arm64Ct.kernelProgram k) 0x100be24#64
    (fun (p : MArgs) s => SPre env p s ∧ slotDepth p.sc ≤ d)
    (fun p => p.sec) (fun p _ s₀ _ => mSecOut p (fun i => i = 0#5) s₀) (SPostX env)

/-- What `GrpPreX` may assume of the recursive call. -/
noncomputable def NestContX (k : State → State) (env : HeapEnv) (p : MArgs) (s : Bool → State) (NI : NIT) : Prop :=
  ∀ (p' : MArgs) (T : Bool → State), NestCall env p s p' T → NI env p s p' T →
    TR k s T (QSX env p s)

/-- `alloc_group` from its entry, for `AvKX`. -/
noncomputable def GrpContX (k : State → State) (env : HeapEnv) (p : MArgs) (s : Bool → State) : Prop :=
  ∀ (o : Option GroupDesc) (T : Bool → State), GO p.st p.sc o → GE env p s o T →
    TR k s T (QSX env p s)

noncomputable def FastKX (k : State → State) (env : HeapEnv) : Prop :=
  ∀ p s, SC env p s → activeHeadMeta p.st p.sc ≠ 0#64 → avOf p.st p.sc ≠ 0#32 →
    ∀ T : Bool → State, (∀ b, SV (s b) (T b) 0x100c02c#64 (aB (s false).sp) (aM (s b) (aB (s false).sp))
      (upd (aR (s b) (aB (s false).sp) p.sc p.req (activeHeadMeta p.st p.sc)) 0#5
        (BitVec.setWidth 64 (avOf p.st p.sc))) none (s b).os) → TR k s T (QSX env p s)

noncomputable def AvKX (k : State → State) (env : HeapEnv) : Prop :=
  ∀ p s, SC env p s → activeHeadMeta p.st p.sc ≠ 0#64 → avOf p.st p.sc = 0#32 →
    GrpContX k env p s →
    ∀ T : Bool → State, (∀ b, SV (s b) (T b) 0x100be60#64 (aB (s false).sp) (aM (s b) (aB (s false).sp))
      (upd (aR (s b) (aB (s false).sp) p.sc p.req (activeHeadMeta p.st p.sc)) 0#5 0#64) none
      (s b).os) → TR k s T (QSX env p s)

noncomputable def GrpPreX (k : State → State) (env : HeapEnv) (NI : NIT) : Prop :=
  ∀ p s, SC env p s → ∀ (o : Option GroupDesc) (T : Bool → State), GO p.st p.sc o → GE env p s o T →
    NestContX k env p s NI → TR k s T (QSX env p s)

/-- After the recursive call: the inner call's `SPost` and `Ext` are available. -/
noncomputable def NestPostX (k : State → State) (env : HeapEnv) (NI : NIT) : Prop :=
  ∀ p s, SC env p s → ∀ (p' : MArgs) (T : Bool → State), NestCall env p s p' T → NI env p s p' T →
    ∀ (w : MOut) (U : Bool → State), (∀ b, Arm64Ct.CallStop (T b) (U b)) →
      (∀ b, ImageLoaded (U b)) →
      Arm64Ct.LowEq (mSecOut p' (fun i => i = 0#5) (T false)) (U false) (U true) →
      (∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit ∧ SPostT env p' w (T b) (U b)) →
      Ext p' w → (∀ b, RegNew p' w (T b)) →
      TR k s U (QSX env p s)

/-- q851: the contract with the post `SPostT` (v3's type after `SIT → StateInvTrim`). -/
noncomputable abbrev ASGoal : Prop :=
  ∀ k, Arm64Ct.KernelOk k → ∀ env,
    Arm64Ct.CtCallOut ImageLoaded EnvOk EnvKept [0x100ca5c#64, 0x100c510#64] InMain
      (Arm64Ct.kernelProgram k) 0x100be24#64
      (fun (p : MArgs) s =>
        Mng.StateInv p.st ∧ AvailNotLazy s p.st ∧ MExtraInv p.st ∧ NoEmptyTrimmed p.st ∧
        MBody env p.L p.st p.rs p.fl s ∧ MSecPre env p s ∧
        ¬ p.sec.regs 0 ∧ ¬ p.sec.regs 1 ∧ StackOk p.stackLo (allocSlotStack p.sc) s ∧
        s.regs.read 0 = BitVec.ofNat 64 p.sc ∧ s.regs.read 1 = BitVec.ofNat 64 p.req ∧
        p.sc < 48 ∧ 1 ≤ p.req ∧ p.req + 4 ≤ Mng.sizeClassStride p.sc ∧
        (if metaShort p.st (slotDepth p.sc) then 8192 else 0) + 1081344 ≤ s.physMemAvail ∧
        1081344 ≤ p.B ∧
        (metaShort p.st (slotDepth p.sc) = true → nextReserveBytes p.st ≤ p.B) ∧
        VaRoom s.mem ((if metaShort p.st (slotDepth p.sc) then 1 else 0) + 1) p.B)
      (fun p => p.sec) (fun p _ s₀ _ => mSecOut p (fun i => i = 0#5) s₀)
      (fun p (w : MOut) s₀ s =>
        MCallPost env p.L p.st p.rs p.fl p.stackLo s₀ s ∧
        s.regs.read 0 = BitVec.ofNat 64 w.idx ∧
        StateInvTrim w.st ∧ AvailNotLazy s w.st ∧ MBody env p.L (claimSlot w.st w.gPos w.idx) w.rs p.fl s ∧
        MGrow p.st w.st p.rs w.rs p.fl s₀ s ∧
        ClaimOk p.sc p.req w.st w.gPos w.idx s)

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC1
/-!
# q812 `alloc_slot` (Brief T, integration): the `try_avail` claim tails for `QSX`

`finalSX`/`finalSEX` (`QSX` from `finalS`/`finalSE`'s data, `Ext` and `RegNew`), copies `finSX`, `finSEX`
of `finS` (F) / `finSE` (N) ending in `QSX`, **`fastKX : FastKX k env`** (copy of `fastK`, `w.st = p.st`),
`claimTailX`, `claimTailEX` (copies of `claimTail` (H), `claimTailE` (N) given `ExtS p X`; `RegNew` from
`AvS.reg`). Proofs are the originals' but for the final step.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812C (TR upd)
open Q812L2
open Q812CF4 (Ag)
open Q812CI (fa clM MX hgOf avOf fmOf clS AvB ML)

/-- `Ext` of a `try_avail` state `X` (only `w.st` matters). -/
noncomputable abbrev ExtS (p : MArgs) (X : MallocngState) : Prop := Ext p ⟨X, p.rs, 0, 0⟩

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC2
/-!
# q812 `alloc_slot` (Brief T, integration): `AvSX`, the `try_avail` state with `Ext`

`AvSX env p s X HW M := AvS … ∧ ExtS p X` (rings below `p.sc` as at entry, `meta_area` count and group
count unchanged in the sense of `Ext`). Every `try_avail` step keeps `ExtS`: the ring rotation and the
dequeue touch ring `p.sc` only, activation / `active_idx` extension / `bounces` change no ring, no
`meta_area` and no group count. Wrappers `avS_rotX`, `avS_acX`, `avS_bnX`, `avS_exX`, `avS_dqX` of the
`AvS` step lemmas.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812CI (hgOf)
open Q812NF (cR cA cPv cN QD JCR mDq mD1 mAct)

/-- `AvS` with `Ext`. -/
structure AvSX (env : HeapEnv) (p : MArgs) (s : Bool → State) (X : MallocngState)
    (HW : BitVec 64 → Prop) (M : Bool → Memory) : Prop extends AvS env p s X HW M where
  ext : ExtS p X

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC3
/-!
# q812 `alloc_slot` (Brief T, integration): copy of `AllocSlot_G` for `QSX`

Declarations `AvRot`, `AvDeqN`, `avK_of` of `AllocSlot_G`, renamed with suffix `X`: stop `QSX`, `try_avail` states `AvSX`
(`AvS` with `ExtS`), `GrpContX`. Generated by tools/ic/gen_avk.py; proofs are the originals'.
-/
open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812C (TR upd fsub64)
open Q812L2
open Q812CF4 (Ag )
open Q812CI (fa clM MX hgOf avOf fmOf )

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-- `0x100bec4`: the head group `g` is exhausted but has freed slots: `*pm = m->next` and on. -/
noncomputable def AvRotX (k : State → State) (env : HeapEnv) : Prop :=
  ∀ p s, SC env p s → ∀ g, g ∈ p.st.groups → hgOf p.st p.sc = some g →
    activeHeadMeta p.st p.sc = g.metaAddr → g.availMask = 0#32 → g.freedMask ≠ 0#32 →
    GrpContX k env p s →
    ∀ T : Bool → State, (∀ b, SV (s b) (T b) 0x100bec4#64 (aB (s false).sp) (aM2 (s b) (aB (s false).sp))
      (avR (s b) (aB (s false).sp) p.sc p.req g.metaAddr g.freedMask g.nextMeta) none (s b).os) →
    TR k s T (QSX env p s)

/-- `0x100be74`: the head group `g` is full and not alone on its ring: `dequeue` and on. -/
noncomputable def AvDeqNX (k : State → State) (env : HeapEnv) : Prop :=
  ∀ p s, SC env p s → ∀ g, g ∈ p.st.groups → hgOf p.st p.sc = some g →
    activeHeadMeta p.st p.sc = g.metaAddr → g.availMask = 0#32 → g.freedMask = 0#32 →
    g.nextMeta ≠ g.metaAddr → GrpContX k env p s →
    ∀ T : Bool → State, (∀ b, SV (s b) (T b) 0x100be74#64 (aB (s false).sp) (aM2 (s b) (aB (s false).sp))
      (avR (s b) (aB (s false).sp) p.sc p.req g.metaAddr g.freedMask g.nextMeta) none (s b).os) →
    TR k s T (QSX env p s)

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC4
/-!
# q812 `alloc_slot` (Brief T, integration): copy of `AllocSlot_J` for `QSX`

Declarations `AvAt`, `avRot_of` of `AllocSlot_J`, renamed with suffix `X`: stop `QSX`, `try_avail` states `AvSX`
(`AvS` with `ExtS`), `GrpContX`. Generated by tools/ic/gen_avk.py; proofs are the originals'.
-/
open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812C (TR upd)
open Q812L2
open Q812CF4 (Ag)
open Q812CI (fa hgOf avOf fmOf ML)
open Q812Rq (fmeta)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-- The obligation at `0x100becc`. -/
noncomputable def AvAtX (k : State → State) (env : HeapEnv) : Prop :=
  ∀ p s, SC env p s → ∀ (X : MallocngState) (HW : BitVec 64 → Prop) (M : Bool → Memory)
    (m : GroupDesc) (T : Bool → State),
    AvSX env p s X HW M → m ∈ X.groups → hgOf X p.sc = some m →
    (∀ y ∈ X.groups, y.groupId ∈ X.activeRings.getD p.sc [] →
      y.availMask = 0#32 ∧ y.freedMask ≠ 0#32) →
    (∀ b, FR2 (M b) (s b) (aB (s false).sp)) →
    (∀ b, ∃ w, SV (s b) (T b) 0x100becc#64 (aB (s false).sp) (M b) w none (s b).os ∧
      w 2#5 = m.metaAddr ∧ GR (s b) (aB (s false).sp) p.sc p.req w) →
    TR k s T (QSX env p s)

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC5
/-!
# q812 `alloc_slot` (Brief T, integration): copy of `AllocSlot_L` for `QSX`

Declarations `AvChk`, `avAt_of` of `AllocSlot_L`, renamed with suffix `X`: stop `QSX`, `try_avail` states `AvSX`
(`AvS` with `ExtS`), `GrpContX`. Generated by tools/ic/gen_avk.py; proofs are the originals'.
-/
open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812C (TR upd fsub32 fsub64)
open Q812L2
open Q812CF4 (Ag )
open Q812CI (fa hgOf avOf fmOf ML)
open Q812NF (actM )

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-- The obligation at `0x100beec`. -/
noncomputable def AvChkX (k : State → State) (env : HeapEnv) : Prop :=
  ∀ p s, SC env p s → ∀ (X : MallocngState) (HW : BitVec 64 → Prop) (M : Bool → Memory)
    (m : GroupDesc) (T : Bool → State),
    AvSX env p s X HW M → m ∈ X.groups → hgOf X p.sc = some m → RingEx X p.sc →
    (∀ b, FR2 (M b) (s b) (aB (s false).sp)) →
    (∀ b, ∃ w, SV (s b) (T b) 0x100beec#64 (aB (s false).sp) (M b) w none (s b).os ∧
      w 2#5 = m.metaAddr ∧ w 4#5 = BitVec.setWidth 64 m.freedMask ∧
      GR (s b) (aB (s false).sp) p.sc p.req w) →
    TR k s T (QSX env p s)

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC6
/-!
# q812 `alloc_slot` (Brief T, integration): copy of `AllocSlot_M` for `QSX`

Declarations `AvActv`, `AvExt`, `avChk_of` of `AllocSlot_M`, renamed with suffix `X`: stop `QSX`, `try_avail` states `AvSX`
(`AvS` with `ExtS`), `GrpContX`. Generated by tools/ic/gen_avk.py; proofs are the originals'.
-/
open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812C (TR upd fsub32 fsub64)
open Q812L2
open Q812CF4 (Ag )
open Q812CI (fa hgOf avOf fmOf ML)
open Q812NF (actM )

/-- The obligation at `0x100bf2c` (`activate_group(m)`). -/
noncomputable def AvActvX (k : State → State) (env : HeapEnv) : Prop :=
  ∀ p s, SC env p s → ∀ (X : MallocngState) (HW : BitVec 64 → Prop) (M : Bool → Memory)
    (m : GroupDesc) (T : Bool → State),
    AvSX env p s X HW M → m ∈ X.groups → hgOf X p.sc = some m → RingEx X p.sc →
    actM m.activeIdx &&& m.freedMask ≠ 0#32 →
    (∀ b, FR2 (M b) (s b) (aB (s false).sp)) →
    (∀ b, ∃ w, SV (s b) (T b) 0x100bf2c#64 (aB (s false).sp) (M b) w none (s b).os ∧
      w 2#5 = m.metaAddr ∧ GR (s b) (aB (s false).sp) p.sc p.req w) →
    TR k s T (QSX env p s)

/-- The obligation at `0x100bf74` (the extension of `active_idx` of a lone group). -/
noncomputable def AvExtX (k : State → State) (env : HeapEnv) : Prop :=
  ∀ p s, SC env p s → ∀ (X : MallocngState) (HW : BitVec 64 → Prop) (M : Bool → Memory)
    (m : GroupDesc) (T : Bool → State),
    AvSX env p s X HW M → m ∈ X.groups → hgOf X p.sc = some m → RingEx X p.sc →
    actM m.activeIdx &&& m.freedMask = 0#32 → m.nextMeta = m.metaAddr →
    (∀ b, FR2 (M b) (s b) (aB (s false).sp)) →
    (∀ b, ∃ w, SV (s b) (T b) 0x100bf74#64 (aB (s false).sp) (M b) w none (s b).os ∧
      w 2#5 = m.metaAddr ∧ w 3#5 = BitVec.ofNat 64 m.activeIdx ∧ w 4#5 = m.metaAddr ∧
      w 5#5 = m.groupAddr ∧ GR (s b) (aB (s false).sp) p.sc p.req w) →
    TR k s T (QSX env p s)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP20
/-!
# q812 `alloc_slot` (Brief T): the nested group's set-up (`0x100c6a0`–`0x100c2c8`)

After `enframe` (`x0 = p`, the new group's base inside the parent slot): `m->maplen = 0`
(`flags &= 0xfff`), the slot's header byte gets the nested-group tag (`p[-3] = (p[-3] & 31) | 0xc0`),
the end canaries `p[12 + i * stride] = 0` for `i = 0 .. cnt` (loop `0x100c6c4`–`0x100c6d4`), then
`w2 = w1 = cnt - 1` (`active_idx = cnt - 1`) and `b 0x100c2c8`, the common set-up (`Q812AS.segB`).

`mLp M a st i`: the memory after the first `i` canary stores.
-/

open Arm64 ChachaPolyCt Mng

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812C (TR upd)
open Q812L2

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-- The memory after the first `i` canary stores (`a + j * st`, `j < i`). -/
noncomputable def mLp (M : Memory) (a st : BitVec 64) : Nat → Memory
  | 0 => M
  | i + 1 => (mLp M a st i).writeSized .B8 (a + BitVec.ofNat 64 i * st) 0#64

/-- The nested-group tag in the slot's header byte. -/
noncomputable def hd6 (hb : BitVec 8) : BitVec 64 := orr32 (and32 (BitVec.setWidth 64 hb) 31#64) 4294967232#64

/-- The memory after `maplen = 0` and the tag. -/
noncomputable def mN1 (m : Memory) (mA FM P : BitVec 64) (hb : BitVec 8) : Memory :=
  (m.writeSized .X64 (mA + 0x20#64) (FM &&& 4095#64)).writeSized .B8 (P + 0xfffffffffffffffd#64) (hd6 hb)

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP22
/-!
# q812 `alloc_slot` (Brief T): the nested group's pure insertion, part 1 (`GroupWf`)

The outer call commits slot `idx` of the parent group `g` (returned by the recursive call: free,
`avail_mask` bit set) to `.nestedGroup` of the new child group (`Q812CI.cmG`: bit cleared, slot
set) and appends the child group `niC` (its `meta` `cm`, the slot's block at offset `off` as its
memory, `lastIdx + 1` free slots, all available) onto the empty ring `sc`: `niS`.
Upstream: `Pure.insertNestedGroup_inv` (`AllocSlotNewPure.lean`), there for `idx = ctz avail`.

`NL`: the hypotheses (as `Q812CI.CL` for the user commit). Here: `GroupWf` of every group of `niS`.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2

set_option linter.unusedVariables false

namespace Q812AS

open Q812CI (cmG cmG_len )

/-- The child group. -/
noncomputable def niC (st : MallocngState) (g : GroupDesc) (idx off preq sc lastIdx : Nat) (cm : BitVec 64) : GroupDesc where
  groupId := st.nextGroupId
  metaAddr := cm
  groupAddr := g.slotAddr idx + BitVec.ofNat 64 (16 * off)
  prevMeta := cm
  nextMeta := cm
  availMask := BitVec.ofNat 32 (2 ^ (lastIdx + 1) - 1)
  freedMask := 0#32
  lastIdx := lastIdx
  freeable := true
  sc := sc
  mapPages := 0
  activeIdx := lastIdx
  parentSlot := some (g.groupId, idx)
  nestedBytes := preq
  nestingDepth := g.nestingDepth + 1
  slots := List.replicate (lastIdx + 1) (SlotStatus.free none)

/-- The parent slot's new status. -/
noncomputable def niSl (st : MallocngState) (preq off : Nat) : SlotStatus := .nestedGroup st.nextGroupId preq off

/-- The state after the nested insertion. -/
noncomputable def niS (st : MallocngState) (g : GroupDesc) (idx off preq sc lastIdx : Nat) (cm : BitVec 64) :
    MallocngState :=
  { st with
    groups := st.groups.map (cmG g.groupId idx (niSl st preq off)) ++ [niC st g idx off preq sc lastIdx cm]
    nextGroupId := st.nextGroupId + 1
    activeRings := st.activeRings.set sc [st.nextGroupId] }

/-- The hypotheses of the nested insertion. -/
structure NL (st : MallocngState) (g : GroupDesc) (idx off preq sc lastIdx : Nat) (cm : BitVec 64) :
    Prop where
  hsi : StateInv st
  hg : g ∈ st.groups
  hidx : idx < g.slots.length
  hfree : ∃ h, g.slots[idx] = .free h
  hbit : g.availMask.getLsbD idx = true
  hfit : 16 * off + preq + 4 ≤ g.stride
  hoff : off ≤ 255
  hpsc : g.sc < 48
  hsc : sc < g.sc
  hring : ∀ h : sc < st.activeRings.length, st.activeRings[sc]'h = []
  hcm0 : cm ≠ 0#64
  hcmc : ∃ ma ∈ st.metaAreas, ∃ k < ma.carvedSlots, cm = ma.base + BitVec.ofNat 64 (24 + 40 * k)
  hcmf : cm ∉ st.freeMetaRing
  hcmg : cm ∉ st.groups.map GroupDesc.metaAddr
  hlast : lastIdx < 32
  hnz : g.slotAddr idx + BitVec.ofNat 64 (16 * off) ≠ 0#64
  hal : (g.slotAddr idx + BitVec.ofNat 64 (16 * off)).toNat % 16 = 0
  hva : (g.slotAddr idx + BitVec.ofNat 64 (16 * off)).toNat + preq < PURE_USER_VA_LIMIT
  hsmall : (lastIdx + 1) * sizeClassStride sc ≤ 0xfffff
  hcfit : 12 + (lastIdx + 1) * sizeClassStride sc ≤ preq

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP26
/-!
# q812 `alloc_slot` (Brief T): from the recursive call's return to the nested path's data

`NestPostX`'s hypotheses unpacked:
- `nestEntry`: the state at `0x100c510` as an `SV` (pc = the outer `bl`'s return, sp = the outer
  frame base `aB (s false).sp`), `x0 = idx` (the inner result), and the callee-saved registers
  carried from the outer state before the call (`KR4`: `x19` = alloc_meta's `meta`, `x20 = x28 =`
  the slot count, `x25` = the inner class, `x21..x29` otherwise those of alloc_meta's return).
- `claim_facts`: the inner call's `ClaimOk` as the parent-group data of `NL`.
- `inner_flight`: the inner call's `MBody` (on the claimed state) gives `FlightOk w.st fl`;
  `cm_facts`: the in-flight `meta` (alloc_meta's result, last of `p'.fl`) meets `NL`'s `cm` fields.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd)

namespace V4
/-- `NIv` without the inner secrets (`p'.sec`), which `nestEntry`/`nestRegs` do not read
(G6: `NIvK` now carries `secN2`, so it no longer gives `NIv`). -/
noncomputable def NIw : NIT := fun env p s p' V =>
  ∃ (X : MallocngState) (HW : BitVec 64 → Prop) (M : Bool → Memory) (T : Bool → State) (w : MOut)
    (U : Bool → State),
    GS env p s X HW M ∧
    (∀ b, ∃ v, SV (s b) (T b) 0x100bb2c#64 (aB (s false).sp) (M b) v none (s b).os ∧
      GRM (s b) (aB (s false).sp) p.sc p.req v) ∧
    PM env p s X T w U ∧
    16 * (sizeClassUnits p.sc * c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) + 16 ≤ 2048 ∧
    (∀ b, ∃ v, SV (U b) (V b) 0x100be24#64 (aB (s false).sp) (U b).mem v none (U b).os ∧
      KR4 (U b) p.sc (c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) v ∧ v 30#5 = 0x100c510#64) ∧
    p'.sc = sizeToClassFromQ (sizeClassUnits p.sc * c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) ∧
    p'.req = 16 * (sizeClassUnits p.sc * c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) + 12 ∧
    p'.stackLo = p.stackLo ∧ p'.st = w.st ∧ p'.rs = w.rs ∧ p'.L = p.L ∧
    p'.fl = p.fl ++ [(U false).regs.read 0]
end V4

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP27
/-!
# q812 `alloc_slot` (Brief T): `GSK`, the state at `alloc_group`'s entry with the other rings kept

Gap G5 (found 15:20 CET): `GS` (AllocSlot_GA2) allows any rings `ar` in `X = stM p.st f ar`
(`gm`). Its two constructions keep every ring other than `p.sc` (`gs_none`: `X = p.st`;
`gs_some`: `X = stD p.st g 0`, ring `g.sc = p.sc` changed), but no consumer can tell. The
strengthened contract's `Ext` (rings below `p.sc` unchanged) needs it on both group paths (mapped
and nested), so the chain from `GrpA` to the nested call is re-run with

`GSK env p s X HW M := GS env p s X HW M ∧ ∀ c ≠ p.sc, X.activeRings.getD c [] = p.st.activeRings.getD c []`

(VARIANT of `GS`; `GS` itself is unchanged): `gsk_none`, `gsk_some`. The variant chain is
`AllocSlot_NP28` (namespace `Q812AS.V4.K`) and `AllocSlot_NP29`..`AllocSlot_NP36` (namespace
`Q812AS.VK`), generated by tools/np/genk.py from NP7 and NP10..NP17.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

/-- `GS` with the rings other than `p.sc` as at `alloc_slot`'s entry. -/
structure GSK (env : HeapEnv) (p : MArgs) (s : Bool → State) (X : MallocngState)
    (HW : BitVec 64 → Prop) (M : Bool → Memory) : Prop extends GS env p s X HW M where
  keep : ∀ c, c ≠ p.sc → X.activeRings.getD c [] = p.st.activeRings.getD c []

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP28
/-!
# q812 `alloc_slot` (Brief T, nested path): copy of `AllocSlot_GA10`'s reductions on the v4 chain

Variant with `GSK` (AllocSlot_NP27) for `GS`, in namespace `Q812AS.V4.K`, of `AllocSlot_NP7`'s copy, of `GrpIn`, `grpNC_of`, `GrpChoose`–`GrpChoose7` and their
reductions from `AllocSlot_GA10` (alloc_meta's result a `V4.PM`; the helper lemmas `nestCall_mk`,
`stk_V`, `m_pub`, `inner_phys`, `inner_va` are the originals, applied to `P.toPM`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.V4.K

open Q812L2
open Q812C (TR upd)

section
variable {k : State → State} {env : HeapEnv} {NI : NIT}
/-- What remains of the nested path: at the inner entry, a parameter `p'` for the inner call (class
`sizeToClassFromQ (units * c2)`) with the inner precondition in both runs, the low equivalence of
its secrets, and the outer data `NI`. -/
noncomputable def GrpChoose (env : HeapEnv) (NI : NIT) : Prop :=
  ∀ p s, SC env p s → ∀ (X : MallocngState) (HW : BitVec 64 → Prop) (M : Bool → Memory)
    (T : Bool → State), GSK env p s X HW M →
    (∀ b, ∃ w, SV (s b) (T b) 0x100bb2c#64 (aB (s false).sp) (M b) w none (s b).os ∧
      GRM (s b) (aB (s false).sp) p.sc p.req w) →
    ∀ (w : MOut) (U : Bool → State), PM env p s X T w U →
    16 * (sizeClassUnits p.sc * c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) + 16 ≤ 2048 →
    ∀ V : Bool → State, (∀ b, ∃ v, SV (U b) (V b) 0x100be24#64 (aB (s false).sp) (U b).mem v none (U b).os ∧
      KR4 (U b) p.sc (c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) v ∧ v 30#5 = 0x100c510#64 ∧
        v 31#5 = (U b).regs.read 31#5) →
    ∃ p' : MArgs, p'.sc = sizeToClassFromQ (sizeClassUnits p.sc * c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) ∧
      (∀ b, SPre env p' (V b)) ∧ Arm64Ct.LowEq p'.sec (V false) (V true) ∧ NI env p s p' V

end
/-- `GrpChoose` with the inner class, request (`size * c2 + 12`) and stack floor fixed. -/
noncomputable def GrpChoose2 (env : HeapEnv) (NI : NIT) : Prop :=
  ∀ p s, SC env p s → ∀ (X : MallocngState) (HW : BitVec 64 → Prop) (M : Bool → Memory)
    (T : Bool → State), GSK env p s X HW M →
    (∀ b, ∃ w, SV (s b) (T b) 0x100bb2c#64 (aB (s false).sp) (M b) w none (s b).os ∧
      GRM (s b) (aB (s false).sp) p.sc p.req w) →
    ∀ (w : MOut) (U : Bool → State), PM env p s X T w U →
    16 * (sizeClassUnits p.sc * c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) + 16 ≤ 2048 →
    ∀ V : Bool → State, (∀ b, ∃ v, SV (U b) (V b) 0x100be24#64 (aB (s false).sp) (U b).mem v none (U b).os ∧
      KR4 (U b) p.sc (c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) v ∧ v 30#5 = 0x100c510#64 ∧
        v 31#5 = (U b).regs.read 31#5) →
    ∃ p' : MArgs, p'.sc = sizeToClassFromQ (sizeClassUnits p.sc * c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) ∧
      p'.req = 16 * (sizeClassUnits p.sc * c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) + 12 ∧
      p'.stackLo = p.stackLo ∧
      (∀ b, SPreRest env p' (V b)) ∧ Arm64Ct.LowEq p'.sec (V false) (V true) ∧ NI env p s p' V

/-- `GrpChoose2` with `SPreRest2`. -/
noncomputable def GrpChoose3 (env : HeapEnv) (NI : NIT) : Prop :=
  ∀ p s, SC env p s → ∀ (X : MallocngState) (HW : BitVec 64 → Prop) (M : Bool → Memory)
    (T : Bool → State), GSK env p s X HW M →
    (∀ b, ∃ w, SV (s b) (T b) 0x100bb2c#64 (aB (s false).sp) (M b) w none (s b).os ∧
      GRM (s b) (aB (s false).sp) p.sc p.req w) →
    ∀ (w : MOut) (U : Bool → State), PM env p s X T w U →
    16 * (sizeClassUnits p.sc * c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) + 16 ≤ 2048 →
    ∀ V : Bool → State, (∀ b, ∃ v, SV (U b) (V b) 0x100be24#64 (aB (s false).sp) (U b).mem v none (U b).os ∧
      KR4 (U b) p.sc (c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) v ∧ v 30#5 = 0x100c510#64 ∧
        v 31#5 = (U b).regs.read 31#5) →
    ∃ p' : MArgs, p'.sc = sizeToClassFromQ (sizeClassUnits p.sc * c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) ∧
      p'.req = 16 * (sizeClassUnits p.sc * c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) + 12 ∧
      p'.stackLo = p.stackLo ∧
      (∀ b, SPreRest2 env p' (V b)) ∧ Arm64Ct.LowEq p'.sec (V false) (V true) ∧ NI env p s p' V

/-- `GrpChoose3` with the inner state, reservations, live set and in-flight metas fixed to
alloc_meta's output (`w.st`, `w.rs`, `p.L`, `p.fl ++ [m]`). -/
noncomputable def GrpChoose4 (env : HeapEnv) (NI : NIT) : Prop :=
  ∀ p s, SC env p s → ∀ (X : MallocngState) (HW : BitVec 64 → Prop) (M : Bool → Memory)
    (T : Bool → State), GSK env p s X HW M →
    (∀ b, ∃ w, SV (s b) (T b) 0x100bb2c#64 (aB (s false).sp) (M b) w none (s b).os ∧
      GRM (s b) (aB (s false).sp) p.sc p.req w) →
    ∀ (w : MOut) (U : Bool → State), PM env p s X T w U →
    16 * (sizeClassUnits p.sc * c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) + 16 ≤ 2048 →
    ∀ V : Bool → State, (∀ b, ∃ v, SV (U b) (V b) 0x100be24#64 (aB (s false).sp) (U b).mem v none (U b).os ∧
      KR4 (U b) p.sc (c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) v ∧ v 30#5 = 0x100c510#64 ∧
        v 31#5 = (U b).regs.read 31#5) →
    ∃ p' : MArgs, p'.sc = sizeToClassFromQ (sizeClassUnits p.sc * c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) ∧
      p'.req = 16 * (sizeClassUnits p.sc * c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) + 12 ∧
      p'.stackLo = p.stackLo ∧ p'.st = w.st ∧ p'.rs = w.rs ∧ p'.L = p.L ∧
      p'.fl = p.fl ++ [(U false).regs.read 0] ∧
      (∀ b, SPreRest3 env p' (V b)) ∧ Arm64Ct.LowEq p'.sec (V false) (V true) ∧ NI env p s p' V

/-- The inner call's secrets (gap G6): as `secN`, but `x31` is secret only when the outer call's
`x31` is (as `Q812CF.secNF` for `free`): the outer return keeps the inner return's `x31`, and the
inner contract's `LowEq` must cover it. -/
noncomputable def secN2 (p : MArgs) (s T : Bool → State) (X : MallocngState) : Secrets where
  regs i := i ≠ 0#5 ∧ i ≠ 1#5 ∧ i ≠ 30#5 ∧ (i = 31#5 → p.sec.regs 31#5)
  vlo _ := True
  vhi _ := True
  flags := True
  mem a := (mSecOut (pA p (s false) X) (fun i => i = 0#5) (T false)).mem a

/-- `GrpChoose4` with the secrets fixed to `secN`: what remains is `p'.B`, the budgets and `NI`. -/
noncomputable def GrpChoose5 (env : HeapEnv) (NI : NIT) : Prop :=
  ∀ p s, SC env p s → ∀ (X : MallocngState) (HW : BitVec 64 → Prop) (M : Bool → Memory)
    (T : Bool → State), GSK env p s X HW M →
    (∀ b, ∃ w, SV (s b) (T b) 0x100bb2c#64 (aB (s false).sp) (M b) w none (s b).os ∧
      GRM (s b) (aB (s false).sp) p.sc p.req w) →
    ∀ (w : MOut) (U : Bool → State), PM env p s X T w U →
    16 * (sizeClassUnits p.sc * c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) + 16 ≤ 2048 →
    ∀ V : Bool → State, (∀ b, ∃ v, SV (U b) (V b) 0x100be24#64 (aB (s false).sp) (U b).mem v none (U b).os ∧
      KR4 (U b) p.sc (c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) v ∧ v 30#5 = 0x100c510#64 ∧
        v 31#5 = (U b).regs.read 31#5) →
    ∃ p' : MArgs, p'.sc = sizeToClassFromQ (sizeClassUnits p.sc * c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) ∧
      p'.req = 16 * (sizeClassUnits p.sc * c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) + 12 ∧
      p'.stackLo = p.stackLo ∧ p'.st = w.st ∧ p'.rs = w.rs ∧ p'.L = p.L ∧
      p'.fl = p.fl ++ [(U false).regs.read 0] ∧ p'.sec = secN2 p s T X ∧
      (∀ b, SPreRest4 p' (V b)) ∧ NI env p s p' V

/-- `GrpChoose5` with `p'.B = p.B`: what remains is the reserve bound, `VaRoom` and `NI`. -/
noncomputable def GrpChoose6 (env : HeapEnv) (NI : NIT) : Prop :=
  ∀ p s, SC env p s → ∀ (X : MallocngState) (HW : BitVec 64 → Prop) (M : Bool → Memory)
    (T : Bool → State), GSK env p s X HW M →
    (∀ b, ∃ w, SV (s b) (T b) 0x100bb2c#64 (aB (s false).sp) (M b) w none (s b).os ∧
      GRM (s b) (aB (s false).sp) p.sc p.req w) →
    ∀ (w : MOut) (U : Bool → State), PM env p s X T w U →
    16 * (sizeClassUnits p.sc * c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) + 16 ≤ 2048 →
    ∀ V : Bool → State, (∀ b, ∃ v, SV (U b) (V b) 0x100be24#64 (aB (s false).sp) (U b).mem v none (U b).os ∧
      KR4 (U b) p.sc (c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) v ∧ v 30#5 = 0x100c510#64 ∧
        v 31#5 = (U b).regs.read 31#5) →
    ∃ p' : MArgs, p'.sc = sizeToClassFromQ (sizeClassUnits p.sc * c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) ∧
      p'.req = 16 * (sizeClassUnits p.sc * c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) + 12 ∧
      p'.stackLo = p.stackLo ∧ p'.st = w.st ∧ p'.rs = w.rs ∧ p'.L = p.L ∧
      p'.fl = p.fl ++ [(U false).regs.read 0] ∧ p'.sec = secN2 p s T X ∧ p'.B = p.B ∧
      (∀ b, SPreRest5 p' (V b)) ∧ NI env p s p' V

/-- `GrpChoose6` without `VaRoom` (`inner_va`): what remains is the reserve bound
`metaShort w.st (slotDepth j) → nextReserveBytes w.st ≤ p.B` and `NI`. -/
noncomputable def GrpChoose7 (env : HeapEnv) (NI : NIT) : Prop :=
  ∀ p s, SC env p s → ∀ (X : MallocngState) (HW : BitVec 64 → Prop) (M : Bool → Memory)
    (T : Bool → State), GSK env p s X HW M →
    (∀ b, ∃ w, SV (s b) (T b) 0x100bb2c#64 (aB (s false).sp) (M b) w none (s b).os ∧
      GRM (s b) (aB (s false).sp) p.sc p.req w) →
    ∀ (w : MOut) (U : Bool → State), PM env p s X T w U →
    16 * (sizeClassUnits p.sc * c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) + 16 ≤ 2048 →
    ∀ V : Bool → State, (∀ b, ∃ v, SV (U b) (V b) 0x100be24#64 (aB (s false).sp) (U b).mem v none (U b).os ∧
      KR4 (U b) p.sc (c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) v ∧ v 30#5 = 0x100c510#64 ∧
        v 31#5 = (U b).regs.read 31#5) →
    ∃ p' : MArgs, p'.sc = sizeToClassFromQ (sizeClassUnits p.sc * c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) ∧
      p'.req = 16 * (sizeClassUnits p.sc * c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) + 12 ∧
      p'.stackLo = p.stackLo ∧ p'.st = w.st ∧ p'.rs = w.rs ∧ p'.L = p.L ∧
      p'.fl = p.fl ++ [(U false).regs.read 0] ∧ p'.sec = secN2 p s T X ∧ p'.B = p.B ∧
      (metaShort w.st (slotDepth p'.sc) = true → nextReserveBytes w.st ≤ p.B) ∧ NI env p s p' V

section
variable {env : HeapEnv}

/-- The outer data kept across the recursive call (`NIv` with `GSK`). -/
noncomputable def NIvK : NIT := fun env p s p' V =>
  ∃ (X : MallocngState) (HW : BitVec 64 → Prop) (M : Bool → Memory) (T : Bool → State) (w : MOut)
    (U : Bool → State),
    GSK env p s X HW M ∧
    (∀ b, ∃ v, SV (s b) (T b) 0x100bb2c#64 (aB (s false).sp) (M b) v none (s b).os ∧
      GRM (s b) (aB (s false).sp) p.sc p.req v) ∧
    PM env p s X T w U ∧
    16 * (sizeClassUnits p.sc * c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) + 16 ≤ 2048 ∧
    (∀ b, ∃ v, SV (U b) (V b) 0x100be24#64 (aB (s false).sp) (U b).mem v none (U b).os ∧
      KR4 (U b) p.sc (c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) v ∧ v 30#5 = 0x100c510#64 ∧
        v 31#5 = (U b).regs.read 31#5) ∧
    p'.sc = sizeToClassFromQ (sizeClassUnits p.sc * c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) ∧
    p'.req = 16 * (sizeClassUnits p.sc * c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) + 12 ∧
    p'.stackLo = p.stackLo ∧ p'.st = w.st ∧ p'.rs = w.rs ∧ p'.L = p.L ∧
    p'.fl = p.fl ++ [(U false).regs.read 0] ∧ p'.sec = secN2 p s T X ∧ p'.B = p.B

end

end Q812AS.V4.K
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP29
/-!
# q812 `alloc_slot` (Brief T, nested path, `GSK` variant of AllocSlot_NP10): the v4 chain with a generic stop predicate

Namespace `Q812AS.VQ`: the obligations of `alloc_group` up to the nested call (`NestCont`,
`GrpPre`, `GrpA`, `GrpM`, …) take the stop predicate `Q : QT` as a parameter, so that the chain
serves the published contract's stop `QS env` and the strengthened `QSX env` (`AllocSlot_NP9`)
alike. This file: `QT`, `NestCont`, `GrpPre`, `GrpA`, `grpPre_of` (copy of GA2's), `GrpM` (v4),
`metaCall` (on `ml2_allocMetaOk_v4`), `grpA_of`, `grpPre_of_M`. The proofs are the originals'.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VK

open Q812CI (fa hgOf ML)
open Q812L2
open Q812C (TR upd)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-- A stop predicate (`QS env` or `QSX env`). -/
noncomputable abbrev QT : Type := MArgs → (Bool → State) → (Bool → State) → Prop

/-- What `GrpPre` may assume of the recursive call (generic stop). -/
noncomputable def NestCont (k : State → State) (env : HeapEnv) (p : MArgs) (s : Bool → State) (NI : NIT) (Q : QT) : Prop :=
  ∀ (p' : MArgs) (T : Bool → State), NestCall env p s p' T → NI env p s p' T → TR k s T (Q p s)

/-- `0x100c0a4` (generic stop). -/
noncomputable def GrpPre (k : State → State) (env : HeapEnv) (NI : NIT) (Q : QT) : Prop :=
  ∀ p s, SC env p s → ∀ (o : Option GroupDesc) (T : Bool → State), GO p.st p.sc o → GE env p s o T →
    NestCont k env p s NI Q → TR k s T (Q p s)

/-- `alloc_group`'s entry in the uniform shape `GS` (generic stop). -/
noncomputable def GrpA (k : State → State) (env : HeapEnv) (NI : NIT) (Q : QT) : Prop :=
  ∀ p s, SC env p s → ∀ (X : MallocngState) (HW : BitVec 64 → Prop) (M : Bool → Memory)
    (T : Bool → State), GSK env p s X HW M →
    (∀ b, ∃ w, SV (s b) (T b) 0x100c0a4#64 (aB (s false).sp) (M b) w none (s b).os ∧
      GR (s b) (aB (s false).sp) p.sc p.req w) →
    NestCont k env p s NI Q → TR k s T (Q p s)

/-- After `__malloc_alloc_meta` returns to `0x100c0bc` (v4). -/
noncomputable def GrpM (k : State → State) (env : HeapEnv) (NI : NIT) (Q : QT) : Prop :=
  ∀ p s, SC env p s → ∀ (X : MallocngState) (HW : BitVec 64 → Prop) (M : Bool → Memory)
    (T : Bool → State), GSK env p s X HW M →
    (∀ b, ∃ w, SV (s b) (T b) 0x100bb2c#64 (aB (s false).sp) (M b) w none (s b).os ∧
      GRM (s b) (aB (s false).sp) p.sc p.req w) →
    NestCont k env p s NI Q →
    ∀ (w : MOut) (U : Bool → State), (∀ b, Arm64Ct.CallStop (T b) (U b)) →
      (∀ b, ImageLoaded (U b)) →
      Arm64Ct.LowEq (mSecOut (pA p (s false) X) (fun i => i = 0#5) (T false)) (U false) (U true) →
      (∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit ∧
        Q812AM3.APost env (pA p (s false) X) w (T b) (U b)) →
      V4.Ex p X w →
      TR k s U (Q p s)

end Q812AS.VK
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP30
/-!
# q812 `alloc_slot` (Brief T, nested path, `GSK` variant of AllocSlot_NP11): copy of `AllocSlot_GA5` on the v4 chain

Generic-stop copy (stop predicate `Q`), in namespace `Q812AS.VQ`, of the `Q812AS.V4` copy, of `GrpAt`, `GrpS`, `GrpD`, `grpM_of` from `AllocSlot_GA5`: alloc_meta's result is now a `V4.PM`
(the old `PM` plus the v4 conjunct `Ex`). Proofs are the originals'.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VK

open Q812L2
open Q812C (TR upd fsub32)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-- The data every obligation after the call shares. -/
noncomputable def GrpAt (k : State → State) (env : HeapEnv) (NI : NIT) (Q : QT) (pc : BitVec 64) (side : Nat → Prop) : Prop :=
  ∀ p s, SC env p s → ∀ (X : MallocngState) (HW : BitVec 64 → Prop) (M : Bool → Memory)
    (T : Bool → State), GSK env p s X HW M →
    (∀ b, ∃ w, SV (s b) (T b) 0x100bb2c#64 (aB (s false).sp) (M b) w none (s b).os ∧
      GRM (s b) (aB (s false).sp) p.sc p.req w) →
    NestCont k env p s NI Q →
    ∀ (w : MOut) (U : Bool → State), V4.PM env p s X T w U → side p.sc →
    ∀ V : Bool → State, (∀ b, ∃ v, SV (U b) (V b) pc (aB (s false).sp) (U b).mem v none (U b).os ∧
      KR (U b) X p.sc v ∧ v 31#5 = (U b).regs.read 31#5) → TR k s V (Q p s)

/-- The small classes, at `0x100c0e0`. -/
noncomputable abbrev GrpS (k : State → State) (env : HeapEnv) (NI : NIT) (Q : QT) : Prop :=
  GrpAt k env NI Q 0x100c0e0#64 (fun sc => sc ≤ 8)

/-- The medium classes, at `0x100c118`. -/
noncomputable abbrev GrpD (k : State → State) (env : HeapEnv) (NI : NIT) (Q : QT) : Prop :=
  GrpAt k env NI Q 0x100c118#64 (fun sc => 8 < sc)

end Q812AS.VK
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP31
/-!
# q812 `alloc_slot` (Brief T, nested path, `GSK` variant of AllocSlot_NP12): copy of `AllocSlot_GA6` on the v4 chain

Generic-stop copy (stop predicate `Q`), in namespace `Q812AS.VQ`, of the `Q812AS.V4` copy, of `GrpK`, `grpS_of` from `AllocSlot_GA6`: alloc_meta's result is now a `V4.PM`
(the old `PM` plus the v4 conjunct `Ex`). Proofs are the originals'.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VK

open Q812L2
open Q812C (TR upd fsub64)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-- At `0x100c158` with the count chosen. -/
noncomputable def GrpK (k : State → State) (env : HeapEnv) (NI : NIT) (Q : QT) : Prop :=
  ∀ p s, SC env p s → ∀ (X : MallocngState) (HW : BitVec 64 → Prop) (M : Bool → Memory)
    (T : Bool → State), GSK env p s X HW M →
    (∀ b, ∃ w, SV (s b) (T b) 0x100bb2c#64 (aB (s false).sp) (M b) w none (s b).os ∧
      GRM (s b) (aB (s false).sp) p.sc p.req w) →
    NestCont k env p s NI Q →
    ∀ (w : MOut) (U : Bool → State), V4.PM env p s X T w U →
    ∀ V : Bool → State, (∀ b, ∃ v, SV (U b) (V b) 0x100c158#64 (aB (s false).sp) (U b).mem v none (U b).os ∧
      KR2 (U b) X p.sc (cntOf p.sc (X.usageByClass.getD p.sc 0#64).toNat) v ∧ v 31#5 = (U b).regs.read 31#5) →
      TR k s V (Q p s)

end Q812AS.VK
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP33
/-!
# q812 `alloc_slot` (Brief T, nested path, `GSK` variant of AllocSlot_NP14): copy of `AllocSlot_GA8` on the v4 chain

Generic-stop copy (stop predicate `Q`), in namespace `Q812AS.VQ`, of the `Q812AS.V4` copy, of `GrpAt3`, `GrpMap`, `GrpNst`, `grpK_of`, `grpPre_of_MN` from `AllocSlot_GA8`: alloc_meta's result is now a `V4.PM`
(the old `PM` plus the v4 conjunct `Ex`). Proofs are the originals'.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VK

open Q812L2
open Q812C (TR upd fsub32 fsub64)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds
  Q772.ldVal Mem.readSized

/-- The obligations after the size test. -/
noncomputable def GrpAt3 (k : State → State) (env : HeapEnv) (NI : NIT) (Q : QT) (pc : BitVec 64)
    (side : Nat → Nat → Prop) (ex : Nat → Nat → State → (BitVec 5 → BitVec 64) → Prop) : Prop :=
  ∀ p s, SC env p s → ∀ (X : MallocngState) (HW : BitVec 64 → Prop) (M : Bool → Memory)
    (T : Bool → State), GSK env p s X HW M →
    (∀ b, ∃ w, SV (s b) (T b) 0x100bb2c#64 (aB (s false).sp) (M b) w none (s b).os ∧
      GRM (s b) (aB (s false).sp) p.sc p.req w) →
    NestCont k env p s NI Q →
    ∀ (w : MOut) (U : Bool → State), V4.PM env p s X T w U →
    side p.sc (c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) →
    ∀ V : Bool → State, (∀ b, ∃ v, SV (U b) (V b) pc (aB (s false).sp) (U b).mem v none (U b).os ∧
      KR3 (U b) X p.sc (c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) v ∧
      ex p.sc (c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) (U b) v) → TR k s V (Q p s)

/-- The nested group, at `0x100c488` (`x3 = size * cnt + 16`). -/
noncomputable abbrev GrpNst (k : State → State) (env : HeapEnv) (NI : NIT) (Q : QT) : Prop :=
  GrpAt3 k env NI Q 0x100c488#64 (fun sc c => sizeClassUnits sc * 16 * c + 16 ≤ 2048)
    (fun sc c u v => v 3#5 = BitVec.ofNat 64 (sizeClassUnits sc * 16 * c + 16) ∧ v 31#5 = u.regs.read 31#5)

end Q812AS.VK
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP34
/-!
# q812 `alloc_slot` (Brief T, nested path, `GSK` variant of AllocSlot_NP15): copy of `AllocSlot_GA9` on the v4 chain

Generic-stop copy (stop predicate `Q`), in namespace `Q812AS.VQ`, of the `Q812AS.V4` copy, of `GrpNC`, `grpNst_of`, `grpPre_of_MC` from `AllocSlot_GA9`: alloc_meta's result is now a `V4.PM`
(the old `PM` plus the v4 conjunct `Ex`). Proofs are the originals'.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VK

open Q812L2
open Q812C (TR upd fsub64)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-- The obligation at the nested `bl 0x100be24` (`0x100c50c`). -/
noncomputable def GrpNC (k : State → State) (env : HeapEnv) (NI : NIT) (Q : QT) : Prop :=
  ∀ p s, SC env p s → ∀ (X : MallocngState) (HW : BitVec 64 → Prop) (M : Bool → Memory)
    (T : Bool → State), GSK env p s X HW M →
    (∀ b, ∃ w, SV (s b) (T b) 0x100bb2c#64 (aB (s false).sp) (M b) w none (s b).os ∧
      GRM (s b) (aB (s false).sp) p.sc p.req w) →
    NestCont k env p s NI Q →
    ∀ (w : MOut) (U : Bool → State), V4.PM env p s X T w U →
    16 * (sizeClassUnits p.sc * c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) + 16 ≤ 2048 →
    ∀ V : Bool → State, (∀ b, ∃ v, SV (U b) (V b) 0x100c50c#64 (aB (s false).sp) (U b).mem v none (U b).os ∧
      KR4 (U b) p.sc (c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) v ∧ v 31#5 = (U b).regs.read 31#5) →
      TR k s V (Q p s)


end Q812AS.VK
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP35
/-!
# q812 `alloc_slot` (Brief T, nested path, `GSK` variant of AllocSlot_NP16): copy of `AllocSlot_GA10`'s reductions on the v4 chain

Generic-stop copy (stop predicate `Q`), in namespace `Q812AS.VQ`, of the `Q812AS.V4` copy, of `GrpIn`, `grpNC_of`, `V4.K.GrpChoose`–`V4.K.GrpChoose7` and their
reductions from `AllocSlot_GA10` (alloc_meta's result a `V4.PM`; the helper lemmas `nestCall_mk`,
`stk_V`, `m_pub`, `inner_phys`, `inner_va` are the originals, applied to `P.toPM`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VK

open Q812L2
open Q812C (TR upd)

/-- At the inner entry `0x100be24` after `bl alloc_slot` (`KR4` and `x30 = 0x100c510`). -/
noncomputable def GrpIn (k : State → State) (env : HeapEnv) (NI : NIT) (Q : QT) : Prop :=
  ∀ p s, SC env p s → ∀ (X : MallocngState) (HW : BitVec 64 → Prop) (M : Bool → Memory)
    (T : Bool → State), GSK env p s X HW M →
    (∀ b, ∃ w, SV (s b) (T b) 0x100bb2c#64 (aB (s false).sp) (M b) w none (s b).os ∧
      GRM (s b) (aB (s false).sp) p.sc p.req w) →
    NestCont k env p s NI Q →
    ∀ (w : MOut) (U : Bool → State), V4.PM env p s X T w U →
    16 * (sizeClassUnits p.sc * c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) + 16 ≤ 2048 →
    ∀ V : Bool → State, (∀ b, ∃ v, SV (U b) (V b) 0x100be24#64 (aB (s false).sp) (U b).mem v none (U b).os ∧
      KR4 (U b) p.sc (c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) v ∧ v 30#5 = 0x100c510#64 ∧
        v 31#5 = (U b).regs.read 31#5) →
    TR k s V (Q p s)

end Q812AS.VK
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP38
/-!
# q812 `alloc_slot` (Brief T): `NestPostX` from `nestRun` and one code-free residual `NestBridge`

`NestMem`: `nestRun`'s (NP21) memory and value hypotheses at `0x100c510`, as a structure;
`NestK`: its continuation (the state at `alloc_slot`'s `ret`). The registers, the frame and the
`SV` at `0x100c510` come from `nestEntry`/`nestRegs` (NP26).

**`NestBridge k env`** (the residual, no instruction left): at the recursive call's return, for the
slot count `cnt ≤ 127` in `x20`, the parameters with `x19 = mA` in both runs, `NestMem` on the return
memory, and the continuation `NestK` into `QSX env p s` (the state after `ret`).

**`nestPostX_of : NestBridge k env → NestPostX k env V4.K.NIvK`**, and the published statement's
type from the four residuals: **`allocSlot_dev hF hA hP hB`** (`FastKX`, `AvKX`, the mapped
group's `VK.GrpMap … (QSX env)`, `NestBridge`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812C (TR upd)
open Q812L2
open Q812CI (tA tO enM )

/-- `nestRun`'s memory and value hypotheses. -/
structure NestMem (m : Bool → Memory) (B MT F G FM st x28 mA P : BitVec 64) (F8 B3 hb : BitVec 8)
    (F16 U' H16 : BitVec 16) (Cw : BitVec 32) (idx j cnt sc Z n off : Nat)
    (u : Bool → BitVec 64) (hb2 : Bool → BitVec 8) (H : Bool → BitVec 16) : Prop where
  hidx : idx < 32
  hj : j < 48
  hsc : sc < 48
  hc1 : 1 ≤ cnt
  hcnt : cnt + 1 < 2 ^ 31
  eZ : Z = Q812Re.strN F F8 U'
  en : n = 16 * sizeClassUnits j - 4
  eoff : off = tO B3 H16 (BitVec.setWidth 64 Cw) Z n
  eP : P = tA G Z idx (4 + 16 * off)
  hro : ∀ b, Q812C.RoData (m b)
  hC : ∀ b, U32At (m b) (mallocCtxAddr + 0xc#64) Cw
  hA : ∀ b, U64At (m b) (aAd j) MT
  hr8 : ∀ b, (m b).read8 (MT + 0x20#64) = F8 ∧ (m b).canRead (MT + 0x20#64) 1 = true
  hr16 : ∀ b, (m b).read16 (MT + 0x20#64) = F16 ∧ (m b).canRead (MT + 0x20#64) 2 = true
  hF : ∀ b, U64At (m b) (MT + 0x20#64) F
  ht : ¬ (F.toNat / 4096 ≠ 0 ∧ F8.toNat % 32 = 0) → ∀ b,
      (m b).read16 (0x10004d8#64 + BitVec.ofNat 64 (2 * (F16.toNat / 64 % 64))) = U' ∧
      (m b).canRead (0x10004d8#64 + BitVec.ofNat 64 (2 * (F16.toNat / 64 % 64))) 2 = true
  hG : ∀ b, U64At (m b) (MT + 0x10#64) G
  hz : ∀ b, (m b).read8 (tA G Z idx 0) = 0#8
  hb3 : ∀ b, (m b).read8 (tA G Z idx 1) = B3
  hh : B3 ≠ 0#8 → ∀ b, (m b).read16 (tA G Z idx 2) = H16
  hrw : ∀ b c, c < Z → IsRw (m b) (tA G Z idx c)
  hZ16 : Z % 16 = 0
  hreq : n + 4 ≤ Z
  hZ : Z < 2 ^ 60
  hrem : Z - 4 - n < 2 ^ 31
  hGb : G.toNat + 12 + idx * Z + Z < 2 ^ 64
  hMT : ∀ c, c < Z → ∀ y, y < 8 → MT + 0x10#64 + BitVec.ofNat 64 y ≠ tA G Z idx c
  hFM : ∀ b, U64At (enM G Z idx n off (m b)) (mA + 0x20#64) FM
  hhb : ∀ b, (enM G Z idx n off (m b)).read8 (P + 0xfffffffffffffffd#64) = hb
  hrb : ∀ b, Q772.RwN (enM G Z idx n off (m b)) (P + 0xfffffffffffffffd#64) 1
  hdj : ∀ j, j < 8 → P + 0xfffffffffffffffd#64 ≠ mA + 0x20#64 + BitVec.ofNat 64 j
  hr : ∀ b i, i ≤ cnt → Q772.RwN (enM G Z idx n off (m b)) (P + 0xc#64 + BitVec.ofNat 64 i * st) 1
  hAm : mA.toNat + 64 < 2 ^ 64
  hBs : P.toNat + 16 < 2 ^ 64
  dMB : mA.toNat + 40 ≤ P.toNat ∨ P.toNat + 16 ≤ mA.toNat
  dMC : mA.toNat + 40 ≤ mallocCtxAddr.toNat ∨ mallocCtxAddr.toNat + 0x398 ≤ mA.toNat
  dBC : P.toNat + 16 ≤ mallocCtxAddr.toNat ∨ mallocCtxAddr.toNat + 0x398 ≤ P.toNat
  hrA : ∀ b i, i < 40 → IsRw (mLp (mN1 (enM G Z idx n off (m b)) mA FM P hb) (P + 0xc#64) st (cnt + 1))
      (mA + BitVec.ofNat 64 i)
  hrB : ∀ b i, i < 16 → IsRw (mLp (mN1 (enM G Z idx n off (m b)) mA FM P hb) (P + 0xc#64) st (cnt + 1))
      (P + BitVec.ofNat 64 i)
  hu : ∀ b, U64At (mLp (mN1 (enM G Z idx n off (m b)) mA FM P hb) (P + 0xc#64) st (cnt + 1)) (uAd sc) (u b)
  hnx : ∀ b, U64At (mLp (mN1 (enM G Z idx n off (m b)) mA FM P hb) (P + 0xc#64) st (cnt + 1))
      (mA + 8#64) 0#64
  hhb2 : ∀ b, (mLp (mN1 (enM G Z idx n off (m b)) mA FM P hb) (P + 0xc#64) st (cnt + 1)).read8
      (P + 8#64) = hb2 b
  hH : ∀ b, BytesAt (mLp (mN1 (enM G Z idx n off (m b)) mA FM P hb) (P + 0xc#64) st (cnt + 1))
      (mA + 0x20#64) (leBytes16 (H b))
  hpv : ∀ b, U64At (mB (mLp (mN1 (enM G Z idx n off (m b)) mA FM P hb) (P + 0xc#64) st (cnt + 1)) mA P sc
      (u b) x28 (BitVec.ofNat 64 (cnt - 1)) (BitVec.ofNat 64 (cnt - 1)) (hb2 b) (H b)) mA 0#64
  hnx' : ∀ b, Q772.RwN (mB (mLp (mN1 (enM G Z idx n off (m b)) mA FM P hb) (P + 0xc#64) st (cnt + 1)) mA P sc
      (u b) x28 (BitVec.ofNat 64 (cnt - 1)) (BitVec.ofNat 64 (cnt - 1)) (hb2 b) (H b)) (mA + 8#64) 8
  hac : ∀ b, U64At (mB (mLp (mN1 (enM G Z idx n off (m b)) mA FM P hb) (P + 0xc#64) st (cnt + 1)) mA P sc
      (u b) x28 (BitVec.ofNat 64 (cnt - 1)) (BitVec.ofNat 64 (cnt - 1)) (hb2 b) (H b)) (aAd sc) 0#64
  hfr : ∀ b o, o + 8 ≤ 0x60 → Q772.RwN (mB (mLp (mN1 (enM G Z idx n off (m b)) mA FM P hb) (P + 0xc#64) st
      (cnt + 1)) mA P sc (u b) x28 (BitVec.ofNat 64 (cnt - 1)) (BitVec.ofNat 64 (cnt - 1)) (hb2 b) (H b))
      (B + BitVec.ofNat 64 o) 8

/-- `nestRun`'s continuation. -/
noncomputable def NestK (k : State → State) (s : Bool → State) (Q : (Bool → State) → Prop) (E : Bool → State)
    (B : BitVec 64) (m : Bool → Memory) (v : Bool → BitVec 5 → BitVec 64) (O : Bool → LinuxOsState)
    (G st x28 mA P FM : BitVec 64) (hb : BitVec 8) (idx cnt sc Z n off : Nat)
    (u : Bool → BitVec 64) (hb2 : Bool → BitVec 8) (H : Bool → BitVec 16) : Prop :=
  ∀ T : Bool → State, (∀ b, ∃ r : BitVec 5 → BitVec 64,
    SV (E b) (T b) ((mC (mB (mLp (mN1 (enM G Z idx n off (m b)) mA FM P hb) (P + 0xc#64) st (cnt + 1)) mA P sc
      (u b) x28 (BitVec.ofNat 64 (cnt - 1)) (BitVec.ofNat 64 (cnt - 1)) (hb2 b) (H b)) mA sc).read64
        (B + 8#64)) (B + 0x60#64)
      (mC (mB (mLp (mN1 (enM G Z idx n off (m b)) mA FM P hb) (P + 0xc#64) st (cnt + 1)) mA P sc
        (u b) x28 (BitVec.ofNat 64 (cnt - 1)) (BitVec.ofNat 64 (cnt - 1)) (hb2 b) (H b)) mA sc) r none (O b) ∧
    r 0#5 = 0#64 ∧
    (let M' := mC (mB (mLp (mN1 (enM G Z idx n off (m b)) mA FM P hb) (P + 0xc#64) st (cnt + 1)) mA P sc
        (u b) x28 (BitVec.ofNat 64 (cnt - 1)) (BitVec.ofNat 64 (cnt - 1)) (hb2 b) (H b)) mA sc
     r 19#5 = M'.read64 (B + 0x10#64) ∧ r 20#5 = M'.read64 (B + 0x10#64 + 8#64) ∧
     r 21#5 = M'.read64 (B + 0x20#64) ∧ r 22#5 = M'.read64 (B + 0x20#64 + 8#64) ∧
     r 23#5 = M'.read64 (B + 0x30#64) ∧ r 24#5 = M'.read64 (B + 0x30#64 + 8#64) ∧
     r 25#5 = M'.read64 (B + 0x40#64) ∧ r 26#5 = M'.read64 (B + 0x40#64 + 8#64) ∧
     r 27#5 = M'.read64 (B + 0x50#64) ∧ r 28#5 = M'.read64 (B + 0x50#64 + 8#64) ∧
     r 29#5 = M'.read64 B ∧ r 30#5 = M'.read64 (B + 8#64)) ∧
    r 31#5 = v b 31#5) → TR k s T Q

/-- The residual of the nested path after the recursive call (no instruction left): the
parameters of `nestRun`, its memory hypotheses on the return memory, and its continuation into
`QSX env p s`. `x20` holds the slot count `cnt`; `x19` alloc_meta's `meta`. -/
noncomputable def NestBridge (k : State → State) (env : HeapEnv) : Prop :=
  ∀ p s, SC env p s → ∀ (p' : MArgs) (T : Bool → State), NestCall env p s p' T → V4.K.NIvK env p s p' T →
    ∀ (w : MOut) (U : Bool → State), (∀ b, Arm64Ct.CallStop (T b) (U b)) → (∀ b, ImageLoaded (U b)) →
      Arm64Ct.LowEq (mSecOut p' (fun i => i = 0#5) (T false)) (U false) (U true) →
      (∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit ∧ SPost env p' w (T b) (U b)) →
      Ext p' w → (∀ b, RegNew p' w (T b)) →
      ∀ cnt : Nat, cnt ≤ 127 → (∀ b, (U b).regs.read 20#5 = BitVec.ofNat 64 cnt) →
      ∃ (MT F G FM mA P : BitVec 64) (F8 B3 hb : BitVec 8) (F16 U' H16 : BitVec 16) (Cw : BitVec 32)
        (Z n off : Nat) (u : Bool → BitVec 64) (hb2 : Bool → BitVec 8) (H : Bool → BitVec 16),
        (∀ b, (U b).regs.read 19#5 = mA) ∧
        NestMem (fun b => (U b).mem) (aB (s false).sp) MT F G FM (BitVec.ofNat 64 (sizeClassUnits p.sc * 16))
          (BitVec.ofNat 64 cnt) mA P F8 B3 hb F16 U' H16 Cw w.idx p'.sc cnt p.sc Z n off u hb2 H ∧
        NestK k s (QSX env p s) U (aB (s false).sp) (fun b => (U b).mem) (fun b j => (U b).regs.read j)
          (fun b => (U b).os) G (BitVec.ofNat 64 (sizeClassUnits p.sc * 16)) (BitVec.ofNat 64 cnt) mA P FM hb
          w.idx cnt p.sc Z n off u hb2 H

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP51
/-!
# q812 `alloc_slot` (Brief T): the write footprint of `nestRun`'s stores

`nestRun` stores into (`Wrote`):
- `enM`, the tag byte `P - 3`, the child slot headers `mLp`, `segB`'s `P` and `P + 8`: bytes of the
  parent's slot or just past it, in a group mapping (`slot_top`);
- the child `meta` `mA`'s fields at `mA + 16 .. mA + 40` (`mN1`, `segB`);
- `ctx.usage[sc]` (`segB`, the set `WB`).
`WL` (through `mLp`) and `WB` (through `mB`) are these sets; `wrote_nestL`, **`wrote_nestB`**.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812CI (GF tA clS enM RegA )

noncomputable def WL (st : MallocngState) (mA a : BitVec 64) : Prop :=
  InTopGroup st a ∨ ∃ j, 16 ≤ j ∧ j < 40 ∧ a = mA + BitVec.ofNat 64 j

noncomputable def WB (st : MallocngState) (mA : BitVec 64) (sc : Nat) (a : BitVec 64) : Prop :=
  WL st mA a ∨ ∃ j, j < 8 ∧ a = uAd sc + BitVec.ofNat 64 j

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP54
/-!
# q812 `alloc_slot` (Brief T): `NestMem` at the recursive call's return (**`nestMem_ok`**)

Every field of `NestMem` (the memory and value hypotheses of `nestRun`), with the parameters:
the parent group `g` of the inner claim (`w.st.groups[w.gPos]`), `MT = g.metaAddr`,
`G = g.groupAddr`, `Z = g.stride`, the flags `zF`/`zF8`/`zF16`/`zU g`, `Cw` the `mmap_counter`,
`B3`/`H16` the slot's header byte 1 / half-word 2 (`false` run), `n = 16 * size_classes[j] - 4`,
`off = tO ..`, `P = tA G Z idx (4 + 16 off)`, `hb` the tag byte `enframe` writes, `mA` the new
`meta` (`p'.fl = p.fl ++ [mA]`), `FM` its word at `+0x20`, `u = usage[sc]`, `hb2`/`H` the bytes
read after `mLp`. Assembled from `nestPreMem`, `nest_b3h`, `hreq_nest`, `nestCnt`, `nestMeta`,
`nestDisj`, `nestRw`, `hr_nest`, `hhb_nest`, `fm_nest`, `wrote_nestL`/`B`, `nestVals`, `frame_rw`, `head0`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812CI (GF tA tO tRem enM clS )

/-- The parameters of `nestRun` after the recursive call. -/
noncomputable def nB3 (U : Bool → State) (g : GroupDesc) (idx : Nat) : BitVec 8 :=
  (U false).mem.read8 (tA g.groupAddr g.stride idx 1)
noncomputable def nH16 (U : Bool → State) (g : GroupDesc) (idx : Nat) : BitVec 16 :=
  (U false).mem.read16 (tA g.groupAddr g.stride idx 2)
noncomputable def nN (j : Nat) : Nat := 16 * sizeClassUnits j - 4
noncomputable def nCw (w : MOut) : BitVec 32 := BitVec.ofNat 32 w.st.mmapCounter
noncomputable def nOff (U : Bool → State) (g : GroupDesc) (w : MOut) (j : Nat) : Nat :=
  tO (nB3 U g w.idx) (nH16 U g w.idx) (BitVec.setWidth 64 (nCw w)) g.stride (nN j)
noncomputable def nP (U : Bool → State) (g : GroupDesc) (w : MOut) (j : Nat) : BitVec 64 :=
  tA g.groupAddr g.stride w.idx (4 + 16 * nOff U g w j)
noncomputable def nHb (U : Bool → State) (g : GroupDesc) (w : MOut) (j : Nat) : BitVec 8 :=
  (BitVec.ofNat 64 (32 * ibHdrTag5 (tRem g.stride (nN j) (nOff U g w j)) + w.idx)).extractLsb' 0 8
noncomputable def nML (U : Bool → State) (g : GroupDesc) (w : MOut) (j : Nat) (mA FM : BitVec 64) (S cnt : Nat)
    (b : Bool) : Memory :=
  mLp (mN1 (enM g.groupAddr g.stride w.idx (nN j) (nOff U g w j) (U b).mem) mA FM (nP U g w j) (nHb U g w j))
    (nP U g w j + 0xc#64) (BitVec.ofNat 64 S) (cnt + 1)

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP55
/-!
# q812 `alloc_slot` (Brief T): `NestBridge` reduced to `nestRun`'s continuation (`NestBridgeK`)

With `nestMem_ok` every memory hypothesis of `nestRun` is discharged. What is left of the nested
path is **`NestBridgeK`**: `nestRun`'s continuation `NestK` into `QSX env p s` for the concrete
parameters (`nP`, `nHb`, `nN`, `nOff`, `nML`; the parent group `g = w.st.groups[w.gPos]`, the new
`meta` `mA`, `FM` its word at `+0x20`). `nestBridge_of : NestBridgeK → NestBridge`;
**`allocSlot_dev2`**: the published statement from `FastKX`, `AvKX`, `VK.GrpMap (QSX)` and
`NestBridgeK`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

/-- The nested path's residual: `nestRun`'s continuation for the concrete parameters. -/
noncomputable def NestBridgeK (k : State → State) (env : HeapEnv) : Prop :=
  ∀ p s, SC env p s → ∀ (p' : MArgs) (T : Bool → State), NestCall env p s p' T → V4.K.NIvK env p s p' T →
    ∀ (w : MOut) (U : Bool → State), (∀ b, Arm64Ct.CallStop (T b) (U b)) → (∀ b, ImageLoaded (U b)) →
      Arm64Ct.LowEq (mSecOut p' (fun i => i = 0#5) (T false)) (U false) (U true) →
      (∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit ∧ SPost env p' w (T b) (U b)) →
      Ext p' w → (∀ b, RegNew p' w (T b)) →
      ∀ cnt : Nat, cnt ≤ 127 → (∀ b, (U b).regs.read 20#5 = BitVec.ofNat 64 cnt) →
      ∀ g : GroupDesc, w.st.groups[w.gPos]? = some g →
      ∀ mA : BitVec 64, p'.fl = p.fl ++ [mA] → (∀ b, (U b).regs.read 19#5 = mA) →
      ∀ FM : BitVec 64, (∀ b, U64At (U b).mem (mA + 0x20#64) FM) →
        NestK k s (QSX env p s) U (aB (s false).sp) (fun b => (U b).mem) (fun b j => (U b).regs.read j)
          (fun b => (U b).os) g.groupAddr (BitVec.ofNat 64 (sizeClassUnits p.sc * 16)) (BitVec.ofNat 64 cnt)
          mA (nP U g w p'.sc) FM (nHb U g w p'.sc) w.idx cnt p.sc g.stride (nN p'.sc) (nOff U g w p'.sc)
          (fun _ => w.st.usageByClass.getD p.sc 0#64)
          (fun b => (nML U g w p'.sc mA FM (sizeClassUnits p.sc * 16) cnt b).read8 (nP U g w p'.sc + 8#64))
          (fun b => (nML U g w p'.sc mA FM (sizeClassUnits p.sc * 16) cnt b).read16 (mA + 0x20#64))

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP57
/-!
# q812 `alloc_slot` (Brief T): the outer frame at the end of the nested path

After `nestRun`'s stores (`mB`, then `queue`'s `mC`: `mA->prev = mA->next = mA`,
`ctx.active[sc] = mA`) the frame still holds the entry's callee-saved registers and `x30`:
frame bytes are `others` and outside the image, so in no group mapping, no `meta` slot, and not
`ctx` (`nWB_frame`). **`frame_final`**: `FR` and `FR2` on the final memory of the nested path.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812CI (GF tA tO tRem enM clS fa)

/-- `queue`'s stores. -/
noncomputable def WC (mA : BitVec 64) (sc : Nat) (a : BitVec 64) : Prop :=
  (∃ j, j < 16 ∧ a = mA + BitVec.ofNat 64 j) ∨ ∃ j, j < 8 ∧ a = aAd sc + BitVec.ofNat 64 j

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP58
/-!
# q812 `alloc_slot` (Brief T): `QS` at the nested path's return, from a base state after calls

`finalSU`: a variant of `finalSE` (AllocSlot_N) for a final `SV` relative to a state `E b` that
is the return of calls (on the nested path, `U b`, the recursive call's return):
- `vregs`: only the low halves of `v8`–`v15` are asked, equal to the entry's (`AbiReturn` of the
  calls); the other halves are secret after the outer call (`afterCall`);
- the image stays loaded and keeps its permissions and frozen bytes (asked of `M` directly: the
  calls may write `errno`, so `finalSE`'s `himg` is too strong here);
- `tpidr_el0` equal to the entry's (`EnvKept` of the calls); `fpsr` and `exclFails` equal in the two
  runs (`LowEq` at `E`);
- the restored registers `x19`–`x30` are the entry's; `x31` (the raw register file's index 31) is
  only asked to agree in the two runs when the outer caller keeps it public (G6, `secN2`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812CF4 (Ag)

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

/-- q851: `QS` with any post `P` in place of `SPost env p`. -/
noncomputable def QSP (P : MOut → State → State → Prop) (p : MArgs) (s : Bool → State) (S' : Bool → State) : Prop :=
  (∀ b, Arm64Ct.CallStop (s b) (S' b)) ∧ ImageLoaded (S' false) ∧ ImageLoaded (S' true) ∧
    ∃ w, Arm64Ct.LowEq (mSecOut p (fun i => i = 0#5) (s false)) (S' false) (S' true) ∧
      ∀ b, EnvKept (s b) (S' b) ∧ (S' b).dit = (s b).dit ∧ P w (s b) (S' b)

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP61
/-!
# q812 `alloc_slot` (Brief T): `NestBridgeK` reduced to the final memory's obligations (`NestFin`)

At the nested path's return (`NestK`'s final `SV`, based at the recursive call's return `U b`):
the stop, the restored registers (`frame_final` + `restore`), the return address and `sp`,
`tpidr_el0`, `v8`–`v15`, `fpsr`, `exclFails`, `x31` (`nestE`), the `os` fields
(`nestOs`) and `AbiReturn` are discharged here. What is left, **`NestFin`**, is about the
final memory `nMF` only: the claim `w'` of the child group (`idx = 0`), `Ext`, `RegNew`, the
image (loaded, permissions, frozen bytes) and low-equivalence facts of `finalSU`, and `SPost`'s memory clauses (`MemFrame`,
`PermKept`, `StateInv`, `AvailNotLazy`, `MBody`, `MGrow`, `ClaimOk`) for any final state with that
memory. **`nestBridgeK_of : NestFin env → NestBridgeK k env`**.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812CF4 (Ag)
open Q812CI (fa)

/-- The nested path's final memory (`NestK`'s `M'` for `NestBridgeK`'s parameters). -/
noncomputable def nMF (U : Bool → State) (g : GroupDesc) (w : MOut) (j sc : Nat) (mA FM : BitVec 64) (cnt : Nat)
    (b : Bool) : Memory :=
  mC (mB (nML U g w j mA FM (sizeClassUnits sc * 16) cnt b) mA (nP U g w j) sc
    (w.st.usageByClass.getD sc 0#64) (BitVec.ofNat 64 cnt) (BitVec.ofNat 64 (cnt - 1))
    (BitVec.ofNat 64 (cnt - 1)) ((nML U g w j mA FM (sizeClassUnits sc * 16) cnt b).read8 (nP U g w j + 8#64))
    ((nML U g w j mA FM (sizeClassUnits sc * 16) cnt b).read16 (mA + 0x20#64))) mA sc

/-- The residual of the nested path: the final memory's obligations. -/
noncomputable def NestFin (env : HeapEnv) : Prop :=
  ∀ p s, SC env p s → ∀ (p' : MArgs) (T : Bool → State), NestCall env p s p' T → V4.K.NIvK env p s p' T →
    ∀ (w : MOut) (U : Bool → State), (∀ b, Arm64Ct.CallStop (T b) (U b)) → (∀ b, ImageLoaded (U b)) →
      Arm64Ct.LowEq (mSecOut p' (fun i => i = 0#5) (T false)) (U false) (U true) →
      (∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit ∧ SPost env p' w (T b) (U b)) →
      Ext p' w → (∀ b, RegNew p' w (T b)) →
      ∀ cnt : Nat, cnt ≤ 127 → (∀ b, (U b).regs.read 20#5 = BitVec.ofNat 64 cnt) →
      ∀ g : GroupDesc, w.st.groups[w.gPos]? = some g →
      ∀ mA : BitVec 64, p'.fl = p.fl ++ [mA] → (∀ b, (U b).regs.read 19#5 = mA) →
      ∀ FM : BitVec 64, (∀ b, U64At (U b).mem (mA + 0x20#64) FM) →
      ∃ w' : MOut, w'.idx = 0 ∧ Ext p w' ∧ (∀ b, RegNew p w' (s b)) ∧
        (∀ b (u : State), u.mem = nMF U g w p'.sc p.sc mA FM cnt b → ImageLoaded u) ∧
        (∀ b a, InImage a → (nMF U g w p'.sc p.sc mA FM cnt b).perm a = (s b).mem.perm a ∧
          (nMF U g w p'.sc p.sc mA FM cnt b).vmMeta a = (s b).mem.vmMeta a) ∧
        (∀ b a, FrozenStatic a → (nMF U g w p'.sc p.sc mA FM cnt b).read8 a = (s b).mem.read8 a) ∧
        (∀ a, (nMF U g w p'.sc p.sc mA FM cnt false).perm a = (nMF U g w p'.sc p.sc mA FM cnt true).perm a) ∧
        (∀ a, (nMF U g w p'.sc p.sc mA FM cnt false).vmMeta a =
          (nMF U g w p'.sc p.sc mA FM cnt true).vmMeta a) ∧
        (∀ a, ¬ (mSecOut p (fun i => i = 0#5) (s false)).mem a →
          (nMF U g w p'.sc p.sc mA FM cnt false).read8 a = (nMF U g w p'.sc p.sc mA FM cnt true).read8 a) ∧
        ∀ T' : Bool → State, (∀ b, (T' b).mem = nMF U g w p'.sc p.sc mA FM cnt b) →
          (∀ b, (T' b).regs.read 0 = 0#64) → (∀ b, (T' b).os = (U b).os) →
          (∀ b, Arm64Ct.AbiReturn (s b) (T' b)) → ∀ b,
          Arm64Ct.MemFrame (MFp p.L p.st p.rs p.fl p.stackLo (s b)) (s b) (T' b) ∧
          Arm64Ct.PermKept env.others (s b) (T' b) ∧
          Mng.StateInv w'.st ∧ AvailNotLazy (T' b) w'.st ∧
          MBody env p.L (claimSlot w'.st w'.gPos w'.idx) w'.rs p.fl (T' b) ∧
          MGrow p.st w'.st p.rs w'.rs p.fl (s b) (T' b) ∧ ClaimOk p.sc p.req w'.st w'.gPos w'.idx (T' b)

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP63
/-!
# q812 `alloc_slot` (Brief T): `NestFin` without its image clauses (`NestFin2`)

`nestImg` (NP62) discharges `NestFin`'s image and permission clauses. **`NestFin2`** is what is
left: the child claim `w'` (`idx = 0`), `Ext`, `RegNew`, the low equivalence of the final memory's
bytes (`hML`), and `SPost`'s memory clauses. `nestFin_of : NestFin2 env → NestFin env`;
**`allocSlot_dev4`**: the published statement from `FastKX`, `AvKX`, `VK.GrpMap (QSX)` and `NestFin2`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2

/-- The residual of the nested path after `nestImg`. -/
noncomputable def NestFin2 (env : HeapEnv) : Prop :=
  ∀ p s, SC env p s → ∀ (p' : MArgs) (T : Bool → State), NestCall env p s p' T → V4.K.NIvK env p s p' T →
    ∀ (w : MOut) (U : Bool → State), (∀ b, Arm64Ct.CallStop (T b) (U b)) → (∀ b, ImageLoaded (U b)) →
      Arm64Ct.LowEq (mSecOut p' (fun i => i = 0#5) (T false)) (U false) (U true) →
      (∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit ∧ SPost env p' w (T b) (U b)) →
      Ext p' w → (∀ b, RegNew p' w (T b)) →
      ∀ cnt : Nat, cnt ≤ 127 → (∀ b, (U b).regs.read 20#5 = BitVec.ofNat 64 cnt) →
      ∀ g : GroupDesc, w.st.groups[w.gPos]? = some g →
      ∀ mA : BitVec 64, p'.fl = p.fl ++ [mA] → (∀ b, (U b).regs.read 19#5 = mA) →
      ∀ FM : BitVec 64, (∀ b, U64At (U b).mem (mA + 0x20#64) FM) →
      ∃ w' : MOut, w'.idx = 0 ∧ Ext p w' ∧ (∀ b, RegNew p w' (s b)) ∧
        (∀ a, ¬ (mSecOut p (fun i => i = 0#5) (s false)).mem a →
          (nMF U g w p'.sc p.sc mA FM cnt false).read8 a = (nMF U g w p'.sc p.sc mA FM cnt true).read8 a) ∧
        ∀ T' : Bool → State, (∀ b, (T' b).mem = nMF U g w p'.sc p.sc mA FM cnt b) →
          (∀ b, (T' b).regs.read 0 = 0#64) → (∀ b, (T' b).os = (U b).os) →
          (∀ b, Arm64Ct.AbiReturn (s b) (T' b)) → ∀ b,
          Arm64Ct.MemFrame (MFp p.L p.st p.rs p.fl p.stackLo (s b)) (s b) (T' b) ∧
          Arm64Ct.PermKept env.others (s b) (T' b) ∧
          Mng.StateInv w'.st ∧ AvailNotLazy (T' b) w'.st ∧
          MBody env p.L (claimSlot w'.st w'.gPos w'.idx) w'.rs p.fl (T' b) ∧
          MGrow p.st w'.st p.rs w'.rs p.fl (s b) (T' b) ∧ ClaimOk p.sc p.req w'.st w'.gPos w'.idx (T' b)

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP65
/-!
# q812 `alloc_slot` (Brief T): `NestFin3`, the nested path's residual after `nestImg` and `nestML`

**`NestFin3`**: the child claim `w'` (`idx = 0`) with `Ext p w'`, `RegNew p w' (s b)`, and `SPost`'s
memory clauses (`MemFrame`, `PermKept`, `StateInv`, `AvailNotLazy`, `MBody`, `MGrow`, `ClaimOk`) at
any final state whose memory is `nMF`. `nestFin2_of : NestFin3 env → NestFin2 env`;
**`allocSlot_dev5`**: the published statement from `FastKX`, `AvKX`, `VK.GrpMap (QSX)` and `NestFin3`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2

/-- The residual of the nested path after `nestImg` and `nestML`. -/
noncomputable def NestFin3 (env : HeapEnv) : Prop :=
  ∀ p s, SC env p s → ∀ (p' : MArgs) (T : Bool → State), NestCall env p s p' T → V4.K.NIvK env p s p' T →
    ∀ (w : MOut) (U : Bool → State), (∀ b, Arm64Ct.CallStop (T b) (U b)) → (∀ b, ImageLoaded (U b)) →
      Arm64Ct.LowEq (mSecOut p' (fun i => i = 0#5) (T false)) (U false) (U true) →
      (∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit ∧ SPost env p' w (T b) (U b)) →
      Ext p' w → (∀ b, RegNew p' w (T b)) →
      ∀ cnt : Nat, cnt ≤ 127 → (∀ b, (U b).regs.read 20#5 = BitVec.ofNat 64 cnt) →
      ∀ g : GroupDesc, w.st.groups[w.gPos]? = some g →
      ∀ mA : BitVec 64, p'.fl = p.fl ++ [mA] → (∀ b, (U b).regs.read 19#5 = mA) →
      ∀ FM : BitVec 64, (∀ b, U64At (U b).mem (mA + 0x20#64) FM) →
      ∃ w' : MOut, w'.idx = 0 ∧ Ext p w' ∧ (∀ b, RegNew p w' (s b)) ∧
        ∀ T' : Bool → State, (∀ b, (T' b).mem = nMF U g w p'.sc p.sc mA FM cnt b) →
          (∀ b, (T' b).regs.read 0 = 0#64) → (∀ b, (T' b).os = (U b).os) →
          (∀ b, Arm64Ct.AbiReturn (s b) (T' b)) → ∀ b,
          Arm64Ct.MemFrame (MFp p.L p.st p.rs p.fl p.stackLo (s b)) (s b) (T' b) ∧
          Arm64Ct.PermKept env.others (s b) (T' b) ∧
          Mng.StateInv w'.st ∧ AvailNotLazy (T' b) w'.st ∧
          MBody env p.L (claimSlot w'.st w'.gPos w'.idx) w'.rs p.fl (T' b) ∧
          MGrow p.st w'.st p.rs w'.rs p.fl (s b) (T' b) ∧ ClaimOk p.sc p.req w'.st w'.gPos w'.idx (T' b)

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP67
/-!
# q812 `alloc_slot` (Brief T): the nested path's claim `nW` and the residual `NestFin4`

`nW`: the outer call's output on the nested path: the state `niS` after the nested insertion
(child group in the parent's slot `w.idx`, ring `p.sc` = the child), the inner call's
reservations, the child's position (last group) and slot `0`. With `nestNL`, `ext_nest`,
`stateInv_ni` and `claimOk_ni`, **`NestFin4`** is left: `RegNew` and `SPost`'s clauses
`MemFrame`, `PermKept`, `AvailNotLazy`, `MBody`, `MGrow` at any final state with memory `nMF`.
`nestFin3_of : NestFin4 env → NestFin3 env`; **`allocSlot_dev6`**.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2

/-- The nested path's output. -/
noncomputable def nW (U : Bool → State) (g : GroupDesc) (w : MOut) (j sc : Nat) (mA : BitVec 64) (cnt : Nat) : MOut :=
  ⟨niS w.st g w.idx (nOff U g w j) (nN j) sc (cnt - 1) mA, w.rs, w.st.groups.length, 0⟩

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP71
/-!
# q812 `alloc_slot` (Brief T): the nested path's stores with an exact footprint

`WS`: the bytes the nested path stores: the parent slot's bytes `tA G Z idx c` for `c ≤ Z`, the
new `meta`'s `40` bytes, `ctx.usage_by_class[sc]` and `ctx.active[sc]`. (`WB`/`WC` used the whole
group mapping; `MemFrame` needs the exact bytes.)
- **`wrote_fineL`**, **`wrote_fine`**: `Wrote WS` from the return memory to `nMF`'s shape;
- `nix_hdr`; `slot_noLive`: no parent-slot byte `c < Z` is live;
- **`meta_noFlight`**: no byte of a `meta` appended to the flight list is in flight before
  (carved `meta`s of `4096`-aligned pages are `40` bytes apart).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812CI (GF tA enM RegA)

/-- The bytes the nested path stores. -/
noncomputable def WS (G : BitVec 64) (Z idx : Nat) (mA : BitVec 64) (sc : Nat) (a : BitVec 64) : Prop :=
  (∃ c, c ≤ Z ∧ a = tA G Z idx c) ∨ (∃ j, j < 40 ∧ a = mA + BitVec.ofNat 64 j) ∨
    (∃ j, j < 8 ∧ a = uAd sc + BitVec.ofNat 64 j) ∨ (∃ j, j < 8 ∧ a = aAd sc + BitVec.ofNat 64 j)

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP74
/-!
# q812 `alloc_slot` (Brief T): `MBody` on the nested path, apart from `MRep` and `MAbs`

The final pure state `S2 = claimSlot (niS st g idx off preq sc lastIdx cm) st.groups.length 0`
keeps every field of `st` but the groups, the next group id and the active rings; its groups are
`st`'s (parent slot now nested, fields `groupId`/`mapPages`/`groupAddr`/`metaAddr` kept) and the
child (`mapPages = 0`, `metaAddr = cm`).
- `mem_s2`, `len_s2`: membership and length;
- **`mbody_nest`**: `MBody` of `S2` with `fl` in flight, from the inner call's `MBody` (of its
  claimed state, `fl ++ [cm]` in flight) and a store footprint off `libc`'s first `0x68` bytes,
  given `MRep` and `MAbs`;
- **`NestFin10`** (residual: `MRep` and `MAbs`), `nestFin9_of`, **`allocSlot_dev12`**.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812CI (GF tA clS cmG)

/-- Groups of the final state: the child, or one of `st`'s with the same key fields. -/
noncomputable def KeyOf (st : MallocngState) (cm : BitVec 64) (y : GroupDesc) : Prop :=
  (y.mapPages = 0 ∧ y.metaAddr = cm) ∨
    ∃ x ∈ st.groups, x.groupId = y.groupId ∧ x.mapPages = y.mapPages ∧ x.groupAddr = y.groupAddr ∧
      x.metaAddr = y.metaAddr

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP76
/-!
# q812 `alloc_slot` (Brief T): the nested path's output with `usage_by_class` updated

`alloc_group` adds the new group's slot count to `ctx.usage_by_class[sc]`: the final memory `nMF`
holds `usageByClass[sc] + cnt` there. The output `nW` (NP67) kept `usageByClass`, so its `MRep`
(`CtxRep`) was false; `nWu` updates it. Every clause but `MRep` reads no `usageByClass` (`StateInv`
only its length), so the earlier lemmas for `nW` carry over.
- `uU`, **`nWu`**: the corrected output; `stateInv_u`;
- **`mbody_nest_u`**: `MBody` of `nWu`'s claimed state apart from `MRep`;
- **`NestFin12`** (residual: `MRep` of `nWu`'s claimed state), **`nestFin3_of_u`** (straight to
  `NestFin3`, bypassing `NestFin4`..`NestFin11`, which are stated for `nW`), **`allocSlot_dev14`**.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812CI (GF tA clS cmG)

/-- `usage_by_class` after `alloc_group` adds `cnt` slots of class `sc`. -/
noncomputable def uU (w : MOut) (sc cnt : Nat) : List (BitVec 64) :=
  w.st.usageByClass.set sc (w.st.usageByClass.getD sc 0#64 + BitVec.ofNat 64 cnt)

/-- The nested path's output. -/
noncomputable def nWu (U : Bool → State) (g : GroupDesc) (w : MOut) (j sc : Nat) (mA : BitVec 64) (cnt : Nat) : MOut :=
  ⟨{ niS w.st g w.idx (nOff U g w j) (nN j) sc (cnt - 1) mA with usageByClass := uU w sc cnt },
    w.rs, w.st.groups.length, 0⟩

/-- The residual of the nested path: `MRep` of the corrected output's claimed state. -/
noncomputable def NestFin12 (env : HeapEnv) : Prop :=
  ∀ p s, SC env p s → ∀ (p' : MArgs) (T : Bool → State), NestCall env p s p' T → V4.K.NIvK env p s p' T →
    ∀ (w : MOut) (U : Bool → State), (∀ b, Arm64Ct.CallStop (T b) (U b)) → (∀ b, ImageLoaded (U b)) →
      Arm64Ct.LowEq (mSecOut p' (fun i => i = 0#5) (T false)) (U false) (U true) →
      (∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit ∧ SPost env p' w (T b) (U b)) →
      Ext p' w → (∀ b, RegNew p' w (T b)) →
      ∀ cnt : Nat, cnt ≤ 127 → (∀ b, (U b).regs.read 20#5 = BitVec.ofNat 64 cnt) →
      ∀ g : GroupDesc, w.st.groups[w.gPos]? = some g →
      ∀ mA : BitVec 64, p'.fl = p.fl ++ [mA] → (∀ b, (U b).regs.read 19#5 = mA) →
      ∀ FM : BitVec 64, (∀ b, U64At (U b).mem (mA + 0x20#64) FM) →
      ∀ T' : Bool → State, (∀ b, (T' b).mem = nMF U g w p'.sc p.sc mA FM cnt b) →
        (∀ b, (T' b).regs.read 0 = 0#64) → (∀ b, (T' b).os = (U b).os) →
        (∀ b, Arm64Ct.AbiReturn (s b) (T' b)) → ∀ b,
        MRep (T' b) (claimSlot (nWu U g w p'.sc p.sc mA cnt).st (nWu U g w p'.sc p.sc mA cnt).gPos
          (nWu U g w p'.sc p.sc mA cnt).idx)

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP77
/-!
# q812 `alloc_slot` (Brief T): `MRep` on the nested path, apart from the context and the groups

The nested path's stores `WS` miss every byte `MRep` reads of the `meta_area` page headers and of
the free `meta`s: those lie in `meta_area` pages (off every top group and the image), outside the
new `meta`'s `40` bytes (carved `meta`s of `4096`-aligned pages are `40` bytes apart, page headers
take the first `24` bytes).
- `hdr_ne_meta`, `meta_eq_of`: arithmetic; `ws_meta_area`;
- `metaRep_nest`, `freeRep_nest`, **`mrep_nest`**: `MRep` of the final state from the inner call's,
  given `CtxRep` and every `GroupRep`;
- **`NestFin13`** (residual: `CtxRep` and `GroupRep` of every group of the final state),
  `nestFin12_of`, **`allocSlot_dev15`**.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812CI (GF tA clS cmG)

/-- The residual of the nested path: the context and the groups of the final state. -/
noncomputable def NestFin13 (env : HeapEnv) : Prop :=
  ∀ p s, SC env p s → ∀ (p' : MArgs) (T : Bool → State), NestCall env p s p' T → V4.K.NIvK env p s p' T →
    ∀ (w : MOut) (U : Bool → State), (∀ b, Arm64Ct.CallStop (T b) (U b)) → (∀ b, ImageLoaded (U b)) →
      Arm64Ct.LowEq (mSecOut p' (fun i => i = 0#5) (T false)) (U false) (U true) →
      (∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit ∧ SPost env p' w (T b) (U b)) →
      Ext p' w → (∀ b, RegNew p' w (T b)) →
      ∀ cnt : Nat, cnt ≤ 127 → (∀ b, (U b).regs.read 20#5 = BitVec.ofNat 64 cnt) →
      ∀ g : GroupDesc, w.st.groups[w.gPos]? = some g →
      ∀ mA : BitVec 64, p'.fl = p.fl ++ [mA] → (∀ b, (U b).regs.read 19#5 = mA) →
      ∀ FM : BitVec 64, (∀ b, U64At (U b).mem (mA + 0x20#64) FM) →
      ∀ T' : Bool → State, (∀ b, (T' b).mem = nMF U g w p'.sc p.sc mA FM cnt b) →
        (∀ b, (T' b).regs.read 0 = 0#64) → (∀ b, (T' b).os = (U b).os) →
        (∀ b, Arm64Ct.AbiReturn (s b) (T' b)) → ∀ b,
        CtxRep (T' b).mem (claimSlot (nWu U g w p'.sc p.sc mA cnt).st (nWu U g w p'.sc p.sc mA cnt).gPos
          (nWu U g w p'.sc p.sc mA cnt).idx) ∧
        ∀ y ∈ (claimSlot (nWu U g w p'.sc p.sc mA cnt).st (nWu U g w p'.sc p.sc mA cnt).gPos
          (nWu U g w p'.sc p.sc mA cnt).idx).groups, GroupRep (T' b).mem y

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP79
/-!
# q812 `alloc_slot` (Brief T): the context words on the nested path (`NestFin13`'s `CtxRep`)

- `WSx`: the stores after `usage_by_class[sc]` (slot bytes, the new `meta`, `active[sc]`);
  **`wrote_tail`**: the store chain from just after the `usage_by_class[sc]` store;
- **`nest_ctx_mem`**: the final memory holds `usage_by_class[sc] + cnt` at `uAd sc` and the new
  `meta` at `aAd sc`; `ctx_hs`: every other static byte is the inner call's;
- **`NestFin14`** (residual: `GroupRep` of every group of the final state), `nestFin13_of`,
  **`allocSlot_dev16`**.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812CI (GF tA clS cmG clG)

/-- The stores after `usage_by_class[sc]`. -/
noncomputable def WSx (G : BitVec 64) (Z idx : Nat) (mA : BitVec 64) (sc : Nat) (a : BitVec 64) : Prop :=
  (∃ c, c ≤ Z ∧ a = tA G Z idx c) ∨ (∃ j, j < 40 ∧ a = mA + BitVec.ofNat 64 j) ∨
    (∃ j, j < 8 ∧ a = aAd sc + BitVec.ofNat 64 j)

/-- The residual of the nested path: `GroupRep` of every group of the final state. -/
noncomputable def NestFin14 (env : HeapEnv) : Prop :=
  ∀ p s, SC env p s → ∀ (p' : MArgs) (T : Bool → State), NestCall env p s p' T → V4.K.NIvK env p s p' T →
    ∀ (w : MOut) (U : Bool → State), (∀ b, Arm64Ct.CallStop (T b) (U b)) → (∀ b, ImageLoaded (U b)) →
      Arm64Ct.LowEq (mSecOut p' (fun i => i = 0#5) (T false)) (U false) (U true) →
      (∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit ∧ SPost env p' w (T b) (U b)) →
      Ext p' w → (∀ b, RegNew p' w (T b)) →
      ∀ cnt : Nat, cnt ≤ 127 → (∀ b, (U b).regs.read 20#5 = BitVec.ofNat 64 cnt) →
      ∀ g : GroupDesc, w.st.groups[w.gPos]? = some g →
      ∀ mA : BitVec 64, p'.fl = p.fl ++ [mA] → (∀ b, (U b).regs.read 19#5 = mA) →
      ∀ FM : BitVec 64, (∀ b, U64At (U b).mem (mA + 0x20#64) FM) →
      ∀ T' : Bool → State, (∀ b, (T' b).mem = nMF U g w p'.sc p.sc mA FM cnt b) →
        (∀ b, (T' b).regs.read 0 = 0#64) → (∀ b, (T' b).os = (U b).os) →
        (∀ b, Arm64Ct.AbiReturn (s b) (T' b)) → ∀ b,
        ∀ y ∈ (claimSlot (nWu U g w p'.sc p.sc mA cnt).st (nWu U g w p'.sc p.sc mA cnt).gPos
          (nWu U g w p'.sc p.sc mA cnt).idx).groups, GroupRep (T' b).mem y

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP80
/-!
# q812 `alloc_slot` (Brief T): the other groups on the nested path

- **`nix_disj`**: footprint bytes outside slot interiors (`NIX`) of two distinct groups differ;
- **`grp_other_nest`**: every group of the inner call's state but the parent keeps its `GroupRep`
  through the nested path's stores when the parent slot's end byte `tA G Z idx Z` (written, as `0`,
  only when the child fills the parent slot) lies inside the parent's footprint;
- **`NestFin15`** (residual: `GroupRep` of the parent with its slot nested, `GroupRep` of the child,
  and, in the boundary case where that byte is the parent's own end, inside an ancestor, the other
  groups' `GroupRep`: a value-based condition there could be false, the byte may be a free slot's
  stale header byte), `nestFin14_of`, **`allocSlot_dev17`**.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812CI (GF tA clS cmG clG)

/-- The residual of the nested path: the parent's and the child's `GroupRep`, and the parent slot's
end byte. -/
noncomputable def NestFin15 (env : HeapEnv) : Prop :=
  ∀ p s, SC env p s → ∀ (p' : MArgs) (T : Bool → State), NestCall env p s p' T → V4.K.NIvK env p s p' T →
    ∀ (w : MOut) (U : Bool → State), (∀ b, Arm64Ct.CallStop (T b) (U b)) → (∀ b, ImageLoaded (U b)) →
      Arm64Ct.LowEq (mSecOut p' (fun i => i = 0#5) (T false)) (U false) (U true) →
      (∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit ∧ SPost env p' w (T b) (U b)) →
      Ext p' w → (∀ b, RegNew p' w (T b)) →
      ∀ cnt : Nat, cnt ≤ 127 → (∀ b, (U b).regs.read 20#5 = BitVec.ofNat 64 cnt) →
      ∀ g : GroupDesc, w.st.groups[w.gPos]? = some g →
      ∀ mA : BitVec 64, p'.fl = p.fl ++ [mA] → (∀ b, (U b).regs.read 19#5 = mA) →
      ∀ FM : BitVec 64, (∀ b, U64At (U b).mem (mA + 0x20#64) FM) →
      ∀ T' : Bool → State, (∀ b, (T' b).mem = nMF U g w p'.sc p.sc mA FM cnt b) →
        (∀ b, (T' b).regs.read 0 = 0#64) → (∀ b, (T' b).os = (U b).os) →
        (∀ b, Arm64Ct.AbiReturn (s b) (T' b)) → ∀ b,
        GroupRep (T' b).mem (cmG g.groupId w.idx (niSl w.st (nN p'.sc) (nOff U g w p'.sc)) g) ∧
        GroupRep (T' b).mem
          { niC w.st g w.idx (nOff U g w p'.sc) (nN p'.sc) p.sc (cnt - 1) mA with
            availMask := (niC w.st g w.idx (nOff U g w p'.sc) (nN p'.sc) p.sc (cnt - 1) mA).availMask &&&
              ~~~(1#32 <<< 0) } ∧
        (fpLen g ≤ 12 + (w.idx + 1) * g.stride → ∀ x ∈ w.st.groups, x ≠ g →
          GroupRep (U b).mem x → GroupRep (T' b).mem x)

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP81
/-!
# q812 `alloc_slot` (Brief T): the parent group on the nested path

The parent slot's end byte `B = tA G Z idx Z` is the next slot's header byte `slot - 4` or the
parent's end canary (or, past a parent that its slots fill, a byte of an ancestor of the same kind):
`SlotRep` asks `0` there for every slot status, `GroupRep` asks `0` of the canary, and the child's
end marker, the only store that can reach `B`, writes `0`. So `B` keeps its value; we take that as
a residual (`R1`) and finish the parent and the other groups from it.
- **`grp_parent_nest`**: the parent's `GroupRep` with slot `idx` nested, from the inner call's,
  `R1` and the new slot's `SlotRep` (`R2`);
- **`grp_other_B`**: every other group's `GroupRep` from `R1`;
- **`NestFin16`** (residual: `R1`, `R2`, the child's `GroupRep`), `nestFin15_of`,
  **`allocSlot_dev18`**.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812CI (GF tA clS cmG clG)

/-- The residual of the nested path: `B` keeps its value, the nested slot's `SlotRep`, the child's
`GroupRep`. -/
noncomputable def NestFin16 (env : HeapEnv) : Prop :=
  ∀ p s, SC env p s → ∀ (p' : MArgs) (T : Bool → State), NestCall env p s p' T → V4.K.NIvK env p s p' T →
    ∀ (w : MOut) (U : Bool → State), (∀ b, Arm64Ct.CallStop (T b) (U b)) → (∀ b, ImageLoaded (U b)) →
      Arm64Ct.LowEq (mSecOut p' (fun i => i = 0#5) (T false)) (U false) (U true) →
      (∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit ∧ SPost env p' w (T b) (U b)) →
      Ext p' w → (∀ b, RegNew p' w (T b)) →
      ∀ cnt : Nat, cnt ≤ 127 → (∀ b, (U b).regs.read 20#5 = BitVec.ofNat 64 cnt) →
      ∀ g : GroupDesc, w.st.groups[w.gPos]? = some g →
      ∀ mA : BitVec 64, p'.fl = p.fl ++ [mA] → (∀ b, (U b).regs.read 19#5 = mA) →
      ∀ FM : BitVec 64, (∀ b, U64At (U b).mem (mA + 0x20#64) FM) →
      ∀ T' : Bool → State, (∀ b, (T' b).mem = nMF U g w p'.sc p.sc mA FM cnt b) →
        (∀ b, (T' b).regs.read 0 = 0#64) → (∀ b, (T' b).os = (U b).os) →
        (∀ b, Arm64Ct.AbiReturn (s b) (T' b)) → ∀ b,
        (T' b).mem.read8 (tA g.groupAddr g.stride w.idx g.stride) =
            (U b).mem.read8 (tA g.groupAddr g.stride w.idx g.stride) ∧
        SlotRep (T' b).mem g (niSl w.st (nN p'.sc) (nOff U g w p'.sc)) w.idx ∧
        GroupRep (T' b).mem
          { niC w.st g w.idx (nOff U g w p'.sc) (nN p'.sc) p.sc (cnt - 1) mA with
            availMask := (niC w.st g w.idx (nOff U g w p'.sc) (nN p'.sc) p.sc (cnt - 1) mA).availMask &&&
              ~~~(1#32 <<< 0) }

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP82
/-!
# q812 `alloc_slot` (Brief T): slot-boundary bytes are zero

Under `GroupRep`, the byte at offset `12 + j * stride` of a group, `1 ≤ j ≤ lastIdx + 1`, is `0`:
for `j ≤ lastIdx` it is slot `j`'s `slot - 4` byte (`SlotRep` asks `0` there for every status); for
`j = lastIdx + 1` it is the end canary (`0` when `GroupRep` asks for it), or, past a nested group its
slots fill, the `pEnd` byte of its parent slot (`0` when the slack is positive) or, with no slack,
the parent's next boundary byte (induction on the nesting depth).
- `GParts`, `gparts_cl`; `slot_m4_zero`; `bnd_step`, **`bnd_zero`**.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812CI (GF tA clS cmG clG)

/-- The slot and end-canary clauses of `GroupRep`. -/
structure GParts (m : Memory) (h : GroupDesc) : Prop where
  slot : ∀ k (hk : k < h.slots.length), SlotRep m h (h.slots[k]) k
  top : 0 < h.mapPages → BytesAt m (h.groupAddr + BitVec.ofNat 64 (12 + (h.lastIdx + 1) * h.stride)) [0#8]
  nest : h.mapPages = 0 → 12 + (h.lastIdx + 1) * h.stride < h.nestedBytes →
    BytesAt m (h.groupAddr + BitVec.ofNat 64 (12 + (h.lastIdx + 1) * h.stride)) [0#8]

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP83
/-!
# q812 `alloc_slot` (Brief T): the parent slot's end byte stays `0`

`B = tA G Z idx Z`. Every store of the nested path other than the child's end markers (`mLp`,
`B8` stores of `0`) misses `B`: `WSB` is `WS` without `B`. So a `0` at `B` stays `0`.
- `tA_ne_Z`, `WSB`, `insSB`, `insMB`; `mLp_zero`;
- **`zero_fine`**: `read8 B = 0` from the return memory to `nMF`'s shape.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812CI (GF tA enM RegA)

/-- `WS` without the parent slot's end byte. -/
noncomputable def WSB (G : BitVec 64) (Z idx : Nat) (mA : BitVec 64) (sc : Nat) (a : BitVec 64) : Prop :=
  WS G Z idx mA sc a ∧ a ≠ tA G Z idx Z

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP84
/-!
# q812 `alloc_slot` (Brief T): residual `R1` discharged

- **`zero_fineF`**: the parent slot's end byte `B` is `0` in the return memory (`bnd_zero`) and
  in `nMF`'s (`zero_fine`; `B` is in the top-level group, so off the new `meta` and the context);
- **`NestFin17`** (residual: `R2`, the child's `GroupRep`), `nestFin16_of`, **`allocSlot_dev19`**.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812CI (GF tA clS cmG clG)

/-- The residual of the nested path: the nested slot's `SlotRep` (`R2`) and the child's `GroupRep`. -/
noncomputable def NestFin17 (env : HeapEnv) : Prop :=
  ∀ p s, SC env p s → ∀ (p' : MArgs) (T : Bool → State), NestCall env p s p' T → V4.K.NIvK env p s p' T →
    ∀ (w : MOut) (U : Bool → State), (∀ b, Arm64Ct.CallStop (T b) (U b)) → (∀ b, ImageLoaded (U b)) →
      Arm64Ct.LowEq (mSecOut p' (fun i => i = 0#5) (T false)) (U false) (U true) →
      (∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit ∧ SPost env p' w (T b) (U b)) →
      Ext p' w → (∀ b, RegNew p' w (T b)) →
      ∀ cnt : Nat, cnt ≤ 127 → (∀ b, (U b).regs.read 20#5 = BitVec.ofNat 64 cnt) →
      ∀ g : GroupDesc, w.st.groups[w.gPos]? = some g →
      ∀ mA : BitVec 64, p'.fl = p.fl ++ [mA] → (∀ b, (U b).regs.read 19#5 = mA) →
      ∀ FM : BitVec 64, (∀ b, U64At (U b).mem (mA + 0x20#64) FM) →
      ∀ T' : Bool → State, (∀ b, (T' b).mem = nMF U g w p'.sc p.sc mA FM cnt b) →
        (∀ b, (T' b).regs.read 0 = 0#64) → (∀ b, (T' b).os = (U b).os) →
        (∀ b, Arm64Ct.AbiReturn (s b) (T' b)) → ∀ b,
        SlotRep (T' b).mem g (niSl w.st (nN p'.sc) (nOff U g w p'.sc)) w.idx ∧
        GroupRep (T' b).mem
          { niC w.st g w.idx (nOff U g w p'.sc) (nN p'.sc) p.sc (cnt - 1) mA with
            availMask := (niC w.st g w.idx (nOff U g w p'.sc) (nN p'.sc) p.sc (cnt - 1) mA).availMask &&&
              ~~~(1#32 <<< 0) }

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP85
/-!
# q812 `alloc_slot` (Brief T): the parent slot's bytes in the final memory

With `o = 16 * off + 4` (the child's base in the parent slot) and `n` the child's size, the stores
after `enframe` (`mN1`, the child's markers `mLp`, `mB`, `mC`) leave every parent-slot byte `e < Z`
outside the child (`e < o`, `e ≠ o - 3`, or `o + n ≤ e`) as `enframe` left it; byte `o - 3` holds
the nested tag `hd6 hb`.
- `tA_ne`, `WSE`, `insSE`, `insME`, `mLp_keep`, `post_keep`, `mN1_keep`;
- **`keep_fine`**, **`hdr_fine`**; `hd6_lo`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812CI (GF tA enM RegA tRem)

/-- `WS` without the byte `E`. -/
noncomputable def WSE (G : BitVec 64) (Z idx : Nat) (mA : BitVec 64) (sc : Nat) (E a : BitVec 64) : Prop :=
  WS G Z idx mA sc a ∧ a ≠ E

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP87
/-!
# q812 `alloc_slot` (Brief T): residual `R2` discharged

- **`slot_fineF`**: the nested slot's `SlotRep` in `nMF`'s memory (`enM_slotRep`, `keep_fine`,
  `hdr_fine`, `nest_slotRep`);
- **`NestFin18`** (residual: the child's `GroupRep`), `nestFin17_of`, **`allocSlot_dev20`**.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812CI (GF tA clS cmG clG)

/-- The residual of the nested path: the child's `GroupRep`. -/
noncomputable def NestFin18 (env : HeapEnv) : Prop :=
  ∀ p s, SC env p s → ∀ (p' : MArgs) (T : Bool → State), NestCall env p s p' T → V4.K.NIvK env p s p' T →
    ∀ (w : MOut) (U : Bool → State), (∀ b, Arm64Ct.CallStop (T b) (U b)) → (∀ b, ImageLoaded (U b)) →
      Arm64Ct.LowEq (mSecOut p' (fun i => i = 0#5) (T false)) (U false) (U true) →
      (∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit ∧ SPost env p' w (T b) (U b)) →
      Ext p' w → (∀ b, RegNew p' w (T b)) →
      ∀ cnt : Nat, cnt ≤ 127 → (∀ b, (U b).regs.read 20#5 = BitVec.ofNat 64 cnt) →
      ∀ g : GroupDesc, w.st.groups[w.gPos]? = some g →
      ∀ mA : BitVec 64, p'.fl = p.fl ++ [mA] → (∀ b, (U b).regs.read 19#5 = mA) →
      ∀ FM : BitVec 64, (∀ b, U64At (U b).mem (mA + 0x20#64) FM) →
      ∀ T' : Bool → State, (∀ b, (T' b).mem = nMF U g w p'.sc p.sc mA FM cnt b) →
        (∀ b, (T' b).regs.read 0 = 0#64) → (∀ b, (T' b).os = (U b).os) →
        (∀ b, Arm64Ct.AbiReturn (s b) (T' b)) → ∀ b,
        GroupRep (T' b).mem
          { niC w.st g w.idx (nOff U g w p'.sc) (nN p'.sc) p.sc (cnt - 1) mA with
            availMask := (niC w.st g w.idx (nOff U g w p'.sc) (nN p'.sc) p.sc (cnt - 1) mA).availMask &&&
              ~~~(1#32 <<< 0) }

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP89
/-!
# q812 `alloc_slot` (Brief T): the child's `meta` fields and header after `segB`/`segC`

Each field is established by one store and kept through the later ones (`bytes_wS`, `bytes_w64`:
a store off the field's bytes keeps them). Addresses are put in a normal form (`addk`, `tA_add`)
and told apart by `CH`'s separation facts.
- `CH`; `bytes_wS`, `bytes_w64`, `rd1_wS`;
- **`ch_prev`**, **`ch_next`**, **`ch_mem`**, **`ch_avail`**, **`ch_freed`**, **`ch_flags_lo`**,
  **`ch_flags_hi`**, **`ch_hdr`**, **`ch_hb`**.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812CI (GF tA enM )

/-- The separation facts the child's stores need. -/
structure CH (M2 : Memory) (G : BitVec 64) (Z idx o : Nat) (mA : BitVec 64) (sc : Nat) : Prop where
  hZ : Z < 2 ^ 64
  ho : o + 16 ≤ Z
  rS : ∀ c, c ≤ Z → IsRw M2 (tA G Z idx c)
  rM : ∀ i, i < 40 → IsRw M2 (mA + BitVec.ofNat 64 i)
  MS : ∀ e, e ≤ Z → ∀ j, j < 40 → mA + BitVec.ofNat 64 j ≠ tA G Z idx e
  US : ∀ e, e ≤ Z → ∀ j, j < 8 → uAd sc + BitVec.ofNat 64 j ≠ tA G Z idx e
  AS : ∀ e, e ≤ Z → ∀ j, j < 8 → aAd sc + BitVec.ofNat 64 j ≠ tA G Z idx e
  MU : ∀ j, j < 40 → ∀ i, i < 8 → mA + BitVec.ofNat 64 j ≠ uAd sc + BitVec.ofNat 64 i
  MA : ∀ j, j < 40 → ∀ i, i < 8 → mA + BitVec.ofNat 64 j ≠ aAd sc + BitVec.ofNat 64 i

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC13
/-!
# q812 `alloc_slot` (Brief T, integration): `AllocSlot_GA12` for any stop, `GSK`, v4 `PM`

Copies in namespace `Q812AS.VM` of `GrpMH`, `GrpMS`, `GrpMW`, `grpMB_of` (the declarations of `AllocSlot_GA12` that depend on the stop
predicate, `NI`, `GS` or alloc_meta's result): stop `Q : VK.QT` for `QS env`, `GSK` for `GS`, `V4.PM` for
`PM`, `VK.NestCont`/`VK.GrpMap`. Generated by tools/ic/gen_vm.py; proofs are the originals'.
-/
open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VM

open Q812L2
open Q812C (TR upd fsub32 fsub64)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds
  Q772.ldVal Mem.readSized

/-- Common hypotheses of the `step_seq` obligations. -/
noncomputable def GrpMH (k : State → State) (env : HeapEnv) (NI : NIT) (Q : VK.QT) (p : MArgs) (s : Bool → State)
    (X : MallocngState) (w : MOut) (U : Bool → State) : Prop :=
  SC env p s ∧ ∃ (HW : BitVec 64 → Prop) (M : Bool → Memory) (T : Bool → State), GSK env p s X HW M ∧
    (∀ b, ∃ w, SV (s b) (T b) 0x100bb2c#64 (aB (s false).sp) (M b) w none (s b).os ∧
      GRM (s b) (aB (s false).sp) p.sc p.req w) ∧
    VK.NestCont k env p s NI Q ∧ V4.PM env p s X T w U ∧
    2048 < sizeClassUnits p.sc * 16 * c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat + 16

end Q812AS.VM
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC17
/-!
# q812 `alloc_slot` (Brief T, integration): `AllocSlot_GA16` for any stop, `GSK`, v4 `PM`

Copies in namespace `Q812AS.VM` of `RAt`, `red_of` (the declarations of `AllocSlot_GA16` that depend on the stop
predicate, `NI`, `GS` or alloc_meta's result): stop `Q : VK.QT` for `QS env`, `GSK` for `GS`, `V4.PM` for
`PM`, `VK.NestCont`/`VK.GrpMap`. Generated by tools/ic/gen_vm.py; proofs are the originals'.
-/
open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VM

open Q812L2
open Q812C (TR upd fsub32 fsub64)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds
  Q772.ldVal Mem.readSized

/-- Continuation at `pc` with memory `m` and registers `R`. -/
noncomputable def RAt (k : State → State) (env : HeapEnv) (Q : VK.QT) (p : MArgs) (s U : Bool → State) (pc : BitVec 64)
    (m : Bool → Memory) (R : Bool → (BitVec 5 → BitVec 64) → Prop) : Prop :=
  ∀ V : Bool → State, (∀ b, ∃ v, SV (U b) (V b) pc (aB (s false).sp) (m b) v none (U b).os ∧ R b v) →
    TR k s V (Q p s)

end Q812AS.VM
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC18
/-!
# q812 `alloc_slot` (Brief T, integration): `AllocSlot_GA17` for any stop, `GSK`, v4 `PM`

Copies in namespace `Q812AS.VM` of `GrpRedN`, `GrpRedS`, `grpMR_of`, `grpMAR_of` (the declarations of `AllocSlot_GA17` that depend on the stop
predicate, `NI`, `GS` or alloc_meta's result): stop `Q : VK.QT` for `QS env`, `GSK` for `GS`, `V4.PM` for
`PM`, `VK.NestCont`/`VK.GrpMap`. Generated by tools/ic/gen_vm.py; proofs are the originals'.
-/
open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VM

open Q812L2
open Q812C (TR upd)

/-- Count-reduction exits for the register predicate `R`, under the side condition `C`. -/
noncomputable def GrpRedN (k : State → State) (env : HeapEnv) (NI : NIT) (Q : VK.QT) (C : MArgs → MallocngState → Prop)
    (R : State → MallocngState → Nat → Nat → (BitVec 5 → BitVec 64) → Prop) : Prop :=
  ∀ p s X w U, GrpMH k env NI Q p s X w U → X.seq ≠ 0xff#8 → C p X → newCnt p.sc (gA X p.sc) = none →
    RAt k env Q p s U 0x100c230#64 (mSq U X p.sc)
      (fun b v => ∃ v0, R (U b) X p.sc (c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) v0 ∧
        ∀ j : BitVec 5, j ≠ 1#5 → v j = v0 j)

noncomputable def GrpRedS (k : State → State) (env : HeapEnv) (NI : NIT) (Q : VK.QT) (C : MArgs → MallocngState → Prop)
    (R : State → MallocngState → Nat → Nat → (BitVec 5 → BitVec 64) → Prop) : Prop :=
  ∀ p s X w U, GrpMH k env NI Q p s X w U → X.seq ≠ 0xff#8 → C p X → ∀ n, newCnt p.sc (gA X p.sc) = some n →
    RAt k env Q p s U 0x100c3ec#64 (mSq U X p.sc)
      (fun b v => ∃ v0, R (U b) X p.sc (c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) v0 ∧
        (∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → j ≠ 20#5 → v j = v0 j) ∧
        v 0#5 = BitVec.ofNat 64 n ∧ v 20#5 = BitVec.ofNat 64 n)

end Q812AS.VM
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC19
/-!
# q812 `alloc_slot` (Brief T, integration): `AllocSlot_GA18` for any stop, `GSK`, v4 `PM`

Copies in namespace `Q812AS.VM` of `t3ec_of`, `GrpT408`, `Keeps24`, `grpRedS_of`, `keeps24_KRT`, `keeps24_KRA` (the declarations of `AllocSlot_GA18` that depend on the stop
predicate, `NI`, `GS` or alloc_meta's result): stop `Q : VK.QT` for `QS env`, `GSK` for `GS`, `V4.PM` for
`PM`, `VK.NestCont`/`VK.GrpMap`. Generated by tools/ic/gen_vm.py; proofs are the originals'.
-/
open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VM

open Q812L2
open Q812C (TR upd)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds
  Q772.ldVal Mem.readSized

section
variable {k : State → State} {env : HeapEnv} {NI : NIT} {Q : VK.QT}

/-- The trimming entry after a count reduction. -/
noncomputable def GrpT408 (k : State → State) (env : HeapEnv) (NI : NIT) (Q : VK.QT) (C : MArgs → MallocngState → Prop)
    (R : State → MallocngState → Nat → Nat → (BitVec 5 → BitVec 64) → Prop) : Prop :=
  ∀ p s X w U, GrpMH k env NI Q p s X w U → X.seq ≠ 0xff#8 → C p X → ∀ n, newCnt p.sc (gA X p.sc) = some n →
    RAt k env Q p s U 0x100c408#64 (mSq U X p.sc)
      (fun b v => K408 (fun v1 => ∃ v0, R (U b) X p.sc (c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) v0 ∧
        (∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → j ≠ 20#5 → v1 j = v0 j) ∧
        v1 0#5 = BitVec.ofNat 64 n ∧ v1 20#5 = BitVec.ofNat 64 n)
        (BitVec.ofNat 64 (sizeClassUnits p.sc * 16) * BitVec.ofNat 64 n) v)

/-- A register predicate keeping `x24 = 16·units` and `x4 = 4096`. -/
noncomputable def Keeps24 (k : State → State) (env : HeapEnv) (NI : NIT) (Q : VK.QT)
    (R : State → MallocngState → Nat → Nat → (BitVec 5 → BitVec 64) → Prop) : Prop :=
  ∀ p s X w U, GrpMH k env NI Q p s X w U → ∀ b v, R (U b) X p.sc (c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) v →
    v 24#5 = BitVec.ofNat 64 (sizeClassUnits p.sc * 16) ∧ v 4#5 = 4096#64

end

end Q812AS.VM
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC21
/-!
# q812 `alloc_slot` (Brief T, integration): `AllocSlot_GA20` for any stop, `GSK`, v4 `PM`

Copies in namespace `Q812AS.VM` of `GrpX`, `Keeps230`, `e230_of`, `keeps230_KRT`, `keeps230_KRA`, `keeps230_RF1`, `grpMC_of`, `grpMAC_of`, `grpRedN_of` (the declarations of `AllocSlot_GA20` that depend on the stop
predicate, `NI`, `GS` or alloc_meta's result): stop `Q : VK.QT` for `QS env`, `GSK` for `GS`, `V4.PM` for
`PM`, `VK.NestCont`/`VK.GrpMap`. Generated by tools/ic/gen_vm.py; proofs are the originals'.
-/
open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VM

open Q812L2
open Q812C (TR upd)

/-- The mapped group after the size computation, at `pc`, for entry condition `C`, entry registers `R`
and branch condition `D`. -/
noncomputable def GrpX (k : State → State) (env : HeapEnv) (NI : NIT) (Q : VK.QT) (pc : BitVec 64) (C : MArgs → MallocngState → Prop)
    (R : State → MallocngState → Nat → Nat → (BitVec 5 → BitVec 64) → Prop)
    (D : MArgs → MallocngState → Prop) : Prop :=
  ∀ p s X w U, GrpMH k env NI Q p s X w U → X.seq ≠ 0xff#8 → C p X → D p X →
    RAt k env Q p s U pc (mSq U X p.sc)
      (fun b v => K230 (R (U b) X p.sc (c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat))
        (BitVec.ofNat 64 (sizeClassUnits p.sc * 16) *
          BitVec.ofNat 64 (c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat)) v)

noncomputable def Keeps230 (k : State → State) (env : HeapEnv) (NI : NIT) (Q : VK.QT)
    (R : State → MallocngState → Nat → Nat → (BitVec 5 → BitVec 64) → Prop) : Prop :=
  ∀ p s X w U, GrpMH k env NI Q p s X w U → ∀ b v,
    R (U b) X p.sc (c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) v →
    v 27#5 = BitVec.ofNat 64 (sizeClassUnits p.sc * 16) ∧
    v 20#5 = BitVec.ofNat 64 (c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) ∧ v 4#5 = 4096#64 ∧
    v 5#5 = (if isBnc X p.sc = true then 1#64 else 0#64)

end Q812AS.VM
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC23
/-!
# q812 `alloc_slot` (Brief T, integration): `AllocSlot_GA22` for any stop, `GSK`, v4 `PM`

Copies in namespace `Q812AS.VM` of `Keeps2`, `GrpXT`, `RN`, `GrpTT`, `keeps2_KRT`, `keeps2_KRA`, `keeps2_RF1`, `keeps24_RF1`, `grpXtrim_of`, `grpT408_of` (the declarations of `AllocSlot_GA22` that depend on the stop
predicate, `NI`, `GS` or alloc_meta's result): stop `Q : VK.QT` for `QS env`, `GSK` for `GS`, `V4.PM` for
`PM`, `VK.NestCont`/`VK.GrpMap`. Generated by tools/ic/gen_vm.py; proofs are the originals'.
-/
open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VM

open Q812L2
open Q812C (TR upd)

/-- An entry predicate's `x25 = req` and `x2`. -/
noncomputable def Keeps2 (k : State → State) (env : HeapEnv) (NI : NIT) (Q : VK.QT)
    (R : State → MallocngState → Nat → Nat → (BitVec 5 → BitVec 64) → Prop)
    (x2f : MArgs → MallocngState → BitVec 64) : Prop :=
  ∀ p s X w U, GrpMH k env NI Q p s X w U → ∀ b v,
    R (U b) X p.sc (c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) v →
    v 25#5 = BitVec.ofNat 64 p.req ∧ v 2#5 = x2f p X

/-- The `mmap` set-up after trimming, from a `GrpX` entry. -/
noncomputable def GrpXT (k : State → State) (env : HeapEnv) (NI : NIT) (Q : VK.QT) (C : MArgs → MallocngState → Prop)
    (R : State → MallocngState → Nat → Nat → (BitVec 5 → BitVec 64) → Prop)
    (x2f : MArgs → MallocngState → BitVec 64) : Prop :=
  ∀ p s X w U, GrpMH k env NI Q p s X w U → X.seq ≠ 0xff#8 → C p X → trimC p X → ∀ n26 n20,
    TrimRes (rrq p.req) (rnd (gAv p X)) (x2f p X) (sizeClassUnits p.sc * 16)
      (c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) n26 n20 →
    RAt k env Q p s U 0x100c260#64 (mSq U X p.sc)
      (fun b v => KT (K230 (R (U b) X p.sc (c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat)) (gAv p X))
        (rrq p.req) n26 n20 v)

/-- The inner predicate of `GrpT408` (new count `n`). -/
noncomputable def RN (R : State → MallocngState → Nat → Nat → (BitVec 5 → BitVec 64) → Prop) (u : State) (X : MallocngState)
    (sc c n : Nat) (v1 : BitVec 5 → BitVec 64) : Prop :=
  ∃ v0, R u X sc c v0 ∧ (∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → j ≠ 20#5 → v1 j = v0 j) ∧
    v1 0#5 = BitVec.ofNat 64 n ∧ v1 20#5 = BitVec.ofNat 64 n

/-- The `mmap` set-up after trimming, from a reduced count `n`. -/
noncomputable def GrpTT (k : State → State) (env : HeapEnv) (NI : NIT) (Q : VK.QT) (C : MArgs → MallocngState → Prop)
    (R : State → MallocngState → Nat → Nat → (BitVec 5 → BitVec 64) → Prop)
    (x2f : MArgs → MallocngState → BitVec 64) : Prop :=
  ∀ p s X w U, GrpMH k env NI Q p s X w U → X.seq ≠ 0xff#8 → C p X → ∀ n, newCnt p.sc (gA X p.sc) = some n →
    ∀ n26 n20, TrimRes (rrq p.req)
      (rnd (BitVec.ofNat 64 (sizeClassUnits p.sc * 16) * BitVec.ofNat 64 n)) (x2f p X)
      (sizeClassUnits p.sc * 16) n n26 n20 →
    RAt k env Q p s U 0x100c260#64 (mSq U X p.sc)
      (fun b v => KT (K408 (RN R (U b) X p.sc (c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) n)
        (BitVec.ofNat 64 (sizeClassUnits p.sc * 16) * BitVec.ofNat 64 n)) (rrq p.req) n26 n20 v)

end Q812AS.VM
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC24
/-!
# q812 `alloc_slot` (Brief T, integration): `AllocSlot_GA23` for any stop, `GSK`, v4 `PM`

Copies in namespace `Q812AS.VM` of `mm_of`, `GrpXM`, `GrpXTM`, `GrpTTM`, `hlt_of`, `grpX_mm`, `grpXT_mm`, `grpTT_mm` (the declarations of `AllocSlot_GA23` that depend on the stop
predicate, `NI`, `GS` or alloc_meta's result): stop `Q : VK.QT` for `QS env`, `GSK` for `GS`, `V4.PM` for
`PM`, `VK.NestCont`/`VK.GrpMap`. Generated by tools/ic/gen_vm.py; proofs are the originals'.
-/
open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VM

open Q812L2
open Q812C (TR upd)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds
  Q772.ldVal Mem.readSized

section
variable {k : State → State} {env : HeapEnv} {NI : NIT} {Q : VK.QT}

/-- `GrpX` at the `mmap` entry. -/
noncomputable def GrpXM (k : State → State) (env : HeapEnv) (NI : NIT) (Q : VK.QT) (C : MArgs → MallocngState → Prop)
    (R : State → MallocngState → Nat → Nat → (BitVec 5 → BitVec 64) → Prop) : Prop :=
  ∀ p s X w U, GrpMH k env NI Q p s X w U → X.seq ≠ 0xff#8 → C p X → ntrimC p X →
    RAt k env Q p s U 0x100d114#64 (mSq U X p.sc)
      (fun b v => MmR (K230 (R (U b) X p.sc (c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat)) (gAv p X))
        (rnd (gAv p X)) v)

/-- `GrpXT` at the `mmap` entry. -/
noncomputable def GrpXTM (k : State → State) (env : HeapEnv) (NI : NIT) (Q : VK.QT) (C : MArgs → MallocngState → Prop)
    (R : State → MallocngState → Nat → Nat → (BitVec 5 → BitVec 64) → Prop)
    (x2f : MArgs → MallocngState → BitVec 64) : Prop :=
  ∀ p s X w U, GrpMH k env NI Q p s X w U → X.seq ≠ 0xff#8 → C p X → trimC p X → ∀ n26 n20,
    TrimRes (rrq p.req) (rnd (gAv p X)) (x2f p X) (sizeClassUnits p.sc * 16)
      (c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) n26 n20 →
    RAt k env Q p s U 0x100d114#64 (mSq U X p.sc)
      (fun b v => MmR (KT (K230 (R (U b) X p.sc (c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat)) (gAv p X))
        (rrq p.req) n26 n20) n26 v)

/-- `GrpTT` at the `mmap` entry. -/
noncomputable def GrpTTM (k : State → State) (env : HeapEnv) (NI : NIT) (Q : VK.QT) (C : MArgs → MallocngState → Prop)
    (R : State → MallocngState → Nat → Nat → (BitVec 5 → BitVec 64) → Prop)
    (x2f : MArgs → MallocngState → BitVec 64) : Prop :=
  ∀ p s X w U, GrpMH k env NI Q p s X w U → X.seq ≠ 0xff#8 → C p X → ∀ n, newCnt p.sc (gA X p.sc) = some n →
    ∀ n26 n20, TrimRes (rrq p.req)
      (rnd (BitVec.ofNat 64 (sizeClassUnits p.sc * 16) * BitVec.ofNat 64 n)) (x2f p X)
      (sizeClassUnits p.sc * 16) n n26 n20 →
    RAt k env Q p s U 0x100d114#64 (mSq U X p.sc)
      (fun b v => MmR (KT (K408 (RN R (U b) X p.sc (c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) n)
        (BitVec.ofNat 64 (sizeClassUnits p.sc * 16) * BitVec.ofNat 64 n)) (rrq p.req) n26 n20) n26 v)

end

end Q812AS.VM
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC25
/-!
# q812 `alloc_slot` (Brief T, integration): `AllocSlot_GM6` for any stop, `GSK`, v4 `PM`

Copies in namespace `Q812AS.VM` of `GrpMMem`, `GrpMRet`, `uRegs`, `grpM_gen`, `rat_mono` (the declarations of `AllocSlot_GM6` that depend on the stop
predicate, `NI`, `GS` or alloc_meta's result): stop `Q : VK.QT` for `QS env`, `GSK` for `GS`, `V4.PM` for
`PM`, `VK.NestCont`/`VK.GrpMap`. Generated by tools/ic/gen_vm.py; proofs are the originals'.
-/
open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VM

open Q812L2
open Q812C (TR upd)

/-- **Residual (memory).** The facts `MF` hold at `mmap`'s entry on every mapped-group path. -/
noncomputable def GrpMMem (k : State → State) (env : HeapEnv) (NI : NIT) (Q : VK.QT) : Prop :=
  ∀ p s X w U, GrpMH k env NI Q p s X w U → X.seq ≠ 0xff#8 → ∀ c len, GLen p X c len →
    ∃ cn u, MF p s U X len cn u

end Q812AS.VM
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC28
/-!
# q812 `alloc_slot` (Brief T, integration): `AllocSlot_GM9` for any stop, `GSK`, v4 `PM`

Copies in namespace `Q812AS.VM` of `MF2`, `GrpMMem2`, `mf_of2`, `mmem_of2` (the declarations of `AllocSlot_GM9` that depend on the stop
predicate, `NI`, `GS` or alloc_meta's result): stop `Q : VK.QT` for `QS env`, `GSK` for `GS`, `V4.PM` for
`PM`, `VK.NestCont`/`VK.GrpMap`. Generated by tools/ic/gen_vm.py; proofs are the originals'.
-/
open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VM

open Q812L2
open Q812C (TR upd)

/-- `MF` without the facts `GrpMH` gives (`x0e`, `hal`, `hB`, `hBf`, `hle`, `hra`, `hsz`,
`hpe`, `hve`, `hpo`). -/
structure MF2 (p : MArgs) (s U : Bool → State) (X : MallocngState) (len : BitVec 64)
    (cn : Bool → BitVec 32) (u : Bool → BitVec 64) : Prop where
  hW : ∀ b a, Win (aB (s false).sp) 0x40 a → IsRw (mSq U X p.sc b) a
  hl0 : len.toNat ≠ 0
  hlB : len.toNat ≤ 0x7ffffffffffffffe
  hgap : ∀ b, ∃ base, ValidMmapAddr (mSq U X p.sc b) base (pageAlignUp len.toNat)
  hph : ∀ b, pageAlignUp len.toNat ≤ (U b).os.physMemAvail
  hA : ((U false).regs.read 0).toNat + 64 < 2 ^ 64
  dMC : ((U false).regs.read 0).toNat + 40 ≤ mallocCtxAddr.toNat ∨
    mallocCtxAddr.toNat + 0x398 ≤ ((U false).regs.read 0).toNat
  dWA : ∀ a, Win (aB (s false).sp) 0x40 a →
    a.toNat < ((U false).regs.read 0).toNat ∨ ((U false).regs.read 0).toNat + 40 ≤ a.toNat
  dWC : ∀ a, Win (aB (s false).sp) 0x40 a → a.toNat < mallocCtxAddr.toNat ∨ mallocCtxAddr.toNat + 0x398 ≤ a.toNat
  hCm : ∀ b i, i < 0x398 → ((mSq U X p.sc b).perm (mallocCtxAddr + BitVec.ofNat 64 i)).isSome
  hrA : ∀ b i, i < 40 → IsRw (mSq U X p.sc b) ((U false).regs.read 0 + BitVec.ofNat 64 i)
  hcn : ∀ b, U32At (mSq U X p.sc b) (mallocCtxAddr + 0x0c#64) (cn b)
  hu : ∀ b, U64At (mSq U X p.sc b) (uAd p.sc) (u b)
  hpv : ∀ b, U64At (mSq U X p.sc b) ((U false).regs.read 0) 0#64
  hnx : ∀ b, U64At (mSq U X p.sc b) ((U false).regs.read 0 + 8#64) 0#64
  hac : ∀ b, U64At (mSq U X p.sc b) (aAd p.sc) 0#64
  hfr : ∀ b o, o + 8 ≤ 0x60 → Q772.RwN (mSq U X p.sc b) (aB (s false).sp + BitVec.ofNat 64 o) 8

/-- **Residual (memory), reduced.** `MF2` at `mmap`'s entry on every mapped-group path. -/
noncomputable def GrpMMem2 (k : State → State) (env : HeapEnv) (NI : NIT) (Q : VK.QT) : Prop :=
  ∀ p s X w U, GrpMH k env NI Q p s X w U → X.seq ≠ 0xff#8 → ∀ c len, GLen p X c len →
    ∃ cn u, MF2 p s U X len cn u

end Q812AS.VM
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC29
/-!
# q812 `alloc_slot` (Brief T, integration): `AllocSlot_GM10` for any stop, `GSK`, v4 `PM`

Copies in namespace `Q812AS.VM` of `MF3`, `GrpMMem3`, `mf_of3`, `mmem_of3` (the declarations of `AllocSlot_GM10` that depend on the stop
predicate, `NI`, `GS` or alloc_meta's result): stop `Q : VK.QT` for `QS env`, `GSK` for `GS`, `V4.PM` for
`PM`, `VK.NestCont`/`VK.GrpMap`. Generated by tools/ic/gen_vm.py; proofs are the originals'.
-/
open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VM

open Q812L2
open Q812C (TR upd)

/-- `MF2` without `hCm`, `hcn`, `hu`, `hac`, `hpv`, `hnx`. -/
structure MF3 (p : MArgs) (s U : Bool → State) (X : MallocngState) (len : BitVec 64) : Prop where
  hW : ∀ b a, Win (aB (s false).sp) 0x40 a → IsRw (mSq U X p.sc b) a
  hl0 : len.toNat ≠ 0
  hlB : len.toNat ≤ 0x7ffffffffffffffe
  hgap : ∀ b, ∃ base, ValidMmapAddr (mSq U X p.sc b) base (pageAlignUp len.toNat)
  hph : ∀ b, pageAlignUp len.toNat ≤ (U b).os.physMemAvail
  hA : ((U false).regs.read 0).toNat + 64 < 2 ^ 64
  dMC : ((U false).regs.read 0).toNat + 40 ≤ mallocCtxAddr.toNat ∨
    mallocCtxAddr.toNat + 0x398 ≤ ((U false).regs.read 0).toNat
  dWA : ∀ a, Win (aB (s false).sp) 0x40 a →
    a.toNat < ((U false).regs.read 0).toNat ∨ ((U false).regs.read 0).toNat + 40 ≤ a.toNat
  dWC : ∀ a, Win (aB (s false).sp) 0x40 a → a.toNat < mallocCtxAddr.toNat ∨ mallocCtxAddr.toNat + 0x398 ≤ a.toNat
  hrA : ∀ b i, i < 40 → IsRw (mSq U X p.sc b) ((U false).regs.read 0 + BitVec.ofNat 64 i)
  hfr : ∀ b o, o + 8 ≤ 0x60 → Q772.RwN (mSq U X p.sc b) (aB (s false).sp + BitVec.ofNat 64 o) 8

/-- **Residual (memory), reduced again.** `MF3` at `mmap`'s entry on every mapped-group path. -/
noncomputable def GrpMMem3 (k : State → State) (env : HeapEnv) (NI : NIT) (Q : VK.QT) : Prop :=
  ∀ p s X w U, GrpMH k env NI Q p s X w U → X.seq ≠ 0xff#8 → ∀ c len, GLen p X c len → MF3 p s U X len

end Q812AS.VM
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC31
/-!
# q812 `alloc_slot` (Brief T, integration): the mapped group's length bounds

Every `(cnt, len)` of `GLen` has `len` a positive multiple of `4096` of at most `1081344` bytes (264
pages): the group size `size · cnt` is at most `0xfffff` for every class and usage (`gA_le`: small
classes by the table, medium ones by the halving loops), the reduced counts are at most `5`, and a
trimmed group is `round_up(req + 20, 4096)` with `req + 4 ≤ stride`. `glen_len`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

namespace Q812AS

/-- A length of the form `round_up(a + 16, 4096)` / `round_up(r + 20, 4096)` is good. -/
noncomputable def LenOk (len : BitVec 64) : Prop := 0 < len.toNat ∧ len.toNat % 4096 = 0 ∧ len.toNat ≤ 1081344

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC33
/-!
# q812 `alloc_slot` (Brief T, integration): the memory after the `seq` wrap

`mSqW U X sc b = mW (bMem (U b).mem X sc)`: the bounce byte, then `unmap_seq` zeroed and `seq = 1`
(the wrap's analogue of `mSq`). Its permissions are `U b`'s (`mSqW_perm`), its VM metadata too when
the context is mapped read-write (`mSqW_vm`), read-write bytes stay read-write (`isRw_mSqW`), and
bytes off the three stores keep their values (`mSqW_keep`). Used by the replayed chain
(`AllocSlot_IC34`…, namespace `Q812AS.VM.VW`).
-/
open Arm64 ChachaPolyCt Mng Q812Fr2

set_option linter.unusedVariables false

namespace Q812AS.VM.VW

open Q812L2
open Q812CI (zz )

noncomputable def mSqW (U : Bool → State) (X : MallocngState) (sc : Nat) (b : Bool) : Memory :=
  mW (bMem (U b).mem X sc)

end Q812AS.VM.VW
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC39
/-!
# q812 `alloc_slot` (Brief T, integration): TB's mapped obligation with `x31` (`GrpMapX`)

`VK.GrpMap` (the mapped group at `0x100c180`) carries no fact on the raw register `x31`, but the
return's `LowEq` needs `x31` equal in the two runs when the caller keeps it public: from `VK.GrpMap`
alone that is not provable. `GrpMapX` adds `v 31 = u.regs.read 31` (alloc_meta's return, as
`VK.GrpNst` has). Copies in namespace `Q812AS.VK.X` of TB's threading from the mapped obligation
(`grpK_of` .. `grpPreX_nest`, `AllocSlot_NP33`..`NP36`) with `GrpMapX` for `GrpMap` (tools/ic/gen_vkx.py);
in `grpK_of` the mapped branch passes `x31` as the nested branch does.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VK.X

open Q812L2
open Q812C (TR upd fsub32 fsub64)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds
  Q772.ldVal Mem.readSized

/-- The mapped group, at `0x100c180` (`x6 = 4 * cnt`), with `x31` alloc_meta's return's. -/
noncomputable abbrev GrpMapX (k : State → State) (env : HeapEnv) (NI : NIT) (Q : QT) : Prop :=
  GrpAt3 k env NI Q 0x100c180#64 (fun sc c => 2048 < sizeClassUnits sc * 16 * c + 16)
    (fun _ c u v => v 6#5 = BitVec.ofNat 64 (4 * c) ∧ v 31#5 = u.regs.read 31#5)

end Q812AS.VK.X
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC40
/-!
# q812 `alloc_slot` (Brief T, integration): the mapped chain with `x31` tracked (1)

Replay in namespace `Q812AS.VM.VX` of the mapped-group chain (`AllocSlot_GA11`.., their `Q812AS.VM` copies)
with the raw register `x31` tracked from alloc_meta's return: `KRB`'s callee-saved clause covers `j = 31`,
`MmG` has `v 31`, `GrpMRet` gets `z b = (U b).regs.read 31`; the chain starts from `VK.X.GrpMapX`. Generated by tools/ic/gen_vx.py.
-/
open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VM.VX

open Q812L2
open Q812C (TR upd fsub32 fsub64)
open Q812CI (zz hgOf)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds
  Q772.ldVal Mem.readSized

section
variable {k : State → State} {env : HeapEnv} {NI : NIT} {Q : VK.QT}

/-- The registers at `0x100c200`: `KR3` but `x1 = seq`, `x5 = is_bouncing`, `x7 = !is_bouncing`
(`x3`, `x8`, `x9` scratch), and `x6 = 4 * cnt`. -/
noncomputable def KRB (u : State) (X : MallocngState) (sc c : Nat) (v : BitVec 5 → BitVec 64) : Prop :=
  v 19#5 = u.regs.read 0 ∧ v 2#5 = X.usageByClass.getD sc 0#64 ∧ v 4#5 = 4096#64 ∧
    v 20#5 = BitVec.ofNat 64 c ∧ v 28#5 = BitVec.ofNat 64 c ∧
    v 0#5 = BitVec.ofNat 64 (sizeClassUnits sc * 16 * c) ∧ v 6#5 = BitVec.ofNat 64 (4 * c) ∧
    v 1#5 = BitVec.setWidth 64 X.seq ∧
    v 5#5 = (if isBnc X sc then 1#64 else 0#64) ∧ v 7#5 = (if isBnc X sc then 0#64 else 1#64) ∧
    ∀ j : BitVec 5, 21 ≤ j.toNat → (j.toNat ≤ 29 ∨ j.toNat = 31) → j ≠ 28#5 → v j = u.regs.read j


/-- The mapped group at `0x100c200`, after the bounce accounting. -/
noncomputable def GrpMB (k : State → State) (env : HeapEnv) (NI : NIT) (Q : VK.QT) : Prop :=
  ∀ p s, SC env p s → ∀ (X : MallocngState) (HW : BitVec 64 → Prop) (M : Bool → Memory)
    (T : Bool → State), GSK env p s X HW M →
    (∀ b, ∃ w, SV (s b) (T b) 0x100bb2c#64 (aB (s false).sp) (M b) w none (s b).os ∧
      GRM (s b) (aB (s false).sp) p.sc p.req w) →
    VK.NestCont k env p s NI Q →
    ∀ (w : MOut) (U : Bool → State), V4.PM env p s X T w U →
    2048 < sizeClassUnits p.sc * 16 * c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat + 16 →
    ∀ V : Bool → State, (∀ b, ∃ v, SV (U b) (V b) 0x100c200#64 (aB (s false).sp)
      (bMem (U b).mem X p.sc) v none (U b).os ∧
      KRB (U b) X p.sc (c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) v) → TR k s V (Q p s)


/-- The registers after `step_seq`'s first instructions: `KRB`'s, but `x3 = ctx` and `x1 = x1'`. -/
noncomputable def KRS (u : State) (X : MallocngState) (sc c : Nat) (x1 : BitVec 64) (v : BitVec 5 → BitVec 64) : Prop :=
  (∃ v0, KRB u X sc c v0 ∧ ∀ j : BitVec 5, j ≠ 1#5 → j ≠ 3#5 → v j = v0 j) ∧
    v 1#5 = x1 ∧ v 3#5 = 0x1011218#64


/-- The mapped group at `0x100c214`, `seq` stepped without wrapping. -/
noncomputable def GrpMS (k : State → State) (env : HeapEnv) (NI : NIT) (Q : VK.QT) : Prop :=
  ∀ p s X w U, GrpMH k env NI Q p s X w U → X.seq ≠ 0xff#8 →
    ∀ V : Bool → State, (∀ b, ∃ v, SV (U b) (V b) 0x100c214#64 (aB (s false).sp)
      ((bMem (U b).mem X p.sc).writeSized .B8 seqAddr (BitVec.ofNat 64 (X.seq.toNat + 1))) v none (U b).os ∧
      KRS (U b) X p.sc (c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat)
        (BitVec.ofNat 64 (X.seq.toNat + 1)) v) → TR k s V (Q p s)


/-- The mapped group at `0x100c358`: `seq` wraps (`unmap_seq` reset loop). -/
noncomputable def GrpMW (k : State → State) (env : HeapEnv) (NI : NIT) (Q : VK.QT) : Prop :=
  ∀ p s X w U, GrpMH k env NI Q p s X w U → X.seq = 0xff#8 →
    ∀ V : Bool → State, (∀ b, ∃ v, SV (U b) (V b) 0x100c358#64 (aB (s false).sp)
      (bMem (U b).mem X p.sc) v none (U b).os ∧
      KRS (U b) X p.sc (c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) (BitVec.setWidth 64 X.seq) v) →
      TR k s V (Q p s)


end

end Q812AS.VM.VX
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC41
/-!
# q812 `alloc_slot` (Brief T, integration): the mapped chain with `x31` tracked (2)

Replay in namespace `Q812AS.VM.VX` of the mapped-group chain (`AllocSlot_GA11`.., their `Q812AS.VM` copies)
with the raw register `x31` tracked from alloc_meta's return: `KRB`'s callee-saved clause covers `j = 31`,
`MmG` has `v 31`, `GrpMRet` gets `z b = (U b).regs.read 31`; the chain starts from `VK.X.GrpMapX`. Generated by tools/ic/gen_vx.py.
-/
open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VM.VX

open Q812L2
open Q812C (TR upd fsub32 fsub64)
open Q812CI (zz hgOf)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds
  Q772.ldVal Mem.readSized

section
variable {k : State → State} {env : HeapEnv} {NI : NIT} {Q : VK.QT}

/-- The registers after the tests: `KRS`'s (with `x1 = seq + 1`), but `x1 = leV sc`. -/
noncomputable def KRT (u : State) (X : MallocngState) (sc c : Nat) (v : BitVec 5 → BitVec 64) : Prop :=
  ∃ v0, KRS u X sc c (BitVec.ofNat 64 (X.seq.toNat + 1)) v0 ∧ (∀ j : BitVec 5, j ≠ 1#5 → v j = v0 j) ∧
    v 1#5 = leV sc


/-- The mapped group at `pc` after `step_seq` and the tests, under the side condition `C`. -/
noncomputable def GrpMSAt (k : State → State) (env : HeapEnv) (NI : NIT) (Q : VK.QT) (pc : BitVec 64)
    (C : MArgs → MallocngState → Prop) : Prop :=
  ∀ p s X w U, GrpMH k env NI Q p s X w U → X.seq ≠ 0xff#8 → C p X →
    ∀ V : Bool → State, (∀ b, ∃ v, SV (U b) (V b) pc (aB (s false).sp)
      ((bMem (U b).mem X p.sc).writeSized .B8 seqAddr (BitVec.ofNat 64 (X.seq.toNat + 1))) v none (U b).os ∧
      KRT (U b) X p.sc (c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) v) → TR k s V (Q p s)


noncomputable def GrpMA (k : State → State) (env : HeapEnv) (NI : NIT) (Q : VK.QT) : Prop :=
  GrpMSAt k env NI Q 0x100c37c#64 (fun p _ => p.sc ≤ 31 ∧ p.sc % 2 = 0)

noncomputable def GrpMR (k : State → State) (env : HeapEnv) (NI : NIT) (Q : VK.QT) : Prop :=
  GrpMSAt k env NI Q 0x100c394#64 (fun p X => ¬ (p.sc ≤ 31 ∧ p.sc % 2 = 0) ∧ redC p X)

noncomputable def GrpMC (k : State → State) (env : HeapEnv) (NI : NIT) (Q : VK.QT) : Prop :=
  GrpMSAt k env NI Q 0x100c230#64 (fun p X => ¬ (p.sc ≤ 31 ∧ p.sc % 2 = 0) ∧ ¬ redC p X)


/-- The registers back at `0x100c224`: `KRT`'s, but `x1 = uN`, `x2 = usage + uN`, `x3 = ctx`. -/
noncomputable def KRA (u : State) (X : MallocngState) (sc c : Nat) (v : BitVec 5 → BitVec 64) : Prop :=
  ∃ v0, KRT u X sc c v0 ∧ (∀ j : BitVec 5, j ≠ 1#5 → j ≠ 2#5 → j ≠ 3#5 → v j = v0 j) ∧
    v 1#5 = uN X sc ∧ v 2#5 = X.usageByClass.getD sc 0#64 + uN X sc ∧ v 3#5 = 0x1011218#64


/-- The even small class back at `0x100c224` with the paired usage in `x2`. -/
noncomputable def GrpMAJ (k : State → State) (env : HeapEnv) (NI : NIT) (Q : VK.QT) : Prop :=
  ∀ p s X w U, GrpMH k env NI Q p s X w U → X.seq ≠ 0xff#8 → p.sc ≤ 31 ∧ p.sc % 2 = 0 →
    ∀ V : Bool → State, (∀ b, ∃ v, SV (U b) (V b) 0x100c224#64 (aB (s false).sp)
      ((bMem (U b).mem X p.sc).writeSized .B8 seqAddr (BitVec.ofNat 64 (X.seq.toNat + 1))) v none (U b).os ∧
      KRA (U b) X p.sc (c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) v) → TR k s V (Q p s)


/-- The even small class at `pc` after the second test, under `C`. -/
noncomputable def GrpMAAt (k : State → State) (env : HeapEnv) (NI : NIT) (Q : VK.QT) (pc : BitVec 64)
    (C : MArgs → MallocngState → Prop) : Prop :=
  ∀ p s X w U, GrpMH k env NI Q p s X w U → X.seq ≠ 0xff#8 → p.sc ≤ 31 ∧ p.sc % 2 = 0 → C p X →
    ∀ V : Bool → State, (∀ b, ∃ v, SV (U b) (V b) pc (aB (s false).sp)
      ((bMem (U b).mem X p.sc).writeSized .B8 seqAddr (BitVec.ofNat 64 (X.seq.toNat + 1))) v none (U b).os ∧
      KRA (U b) X p.sc (c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) v) → TR k s V (Q p s)


noncomputable def GrpMAR (k : State → State) (env : HeapEnv) (NI : NIT) (Q : VK.QT) : Prop := GrpMAAt k env NI Q 0x100c394#64 redC2

noncomputable def GrpMAC (k : State → State) (env : HeapEnv) (NI : NIT) (Q : VK.QT) : Prop :=
  GrpMAAt k env NI Q 0x100c230#64 (fun p X => ¬ redC2 p X)


end

end Q812AS.VM.VX
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC42
/-!
# q812 `alloc_slot` (Brief T, integration): the mapped chain with `x31` tracked (3)

Replay in namespace `Q812AS.VM.VX` of the mapped-group chain (`AllocSlot_GA11`.., their `Q812AS.VM` copies)
with the raw register `x31` tracked from alloc_meta's return: `KRB`'s callee-saved clause covers `j = 31`,
`MmG` has `v 31`, `GrpMRet` gets `z b = (U b).regs.read 31`; the chain starts from `VK.X.GrpMapX`. Generated by tools/ic/gen_vx.py.
-/
open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VM.VX

open Q812L2
open Q812C (TR upd fsub32 fsub64)
open Q812CI (zz hgOf)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds
  Q772.ldVal Mem.readSized

section
variable {k : State → State} {env : HeapEnv} {NI : NIT} {Q : VK.QT}


/-- The registers at `mmap`'s entry on every mapped-group path. -/
noncomputable def MmG (u : State) (c : Nat) (len : BitVec 64) (v : BitVec 5 → BitVec 64) : Prop :=
  v 0#5 = 0#64 ∧ v 1#5 = len ∧ v 2#5 = 3#64 ∧ v 3#5 = 0x22#64 ∧ v 4#5 = 0xffffffff#64 ∧ v 5#5 = 0#64 ∧
    v 30#5 = 0x100c27c#64 ∧ v 19#5 = u.regs.read 0 ∧ v 20#5 = BitVec.ofNat 64 c ∧
    v 21#5 = u.regs.read 21#5 ∧ v 22#5 = u.regs.read 22#5 ∧ v 23#5 = u.regs.read 23#5 ∧
    v 24#5 = u.regs.read 24#5 ∧ v 26#5 = len ∧ v 31#5 = u.regs.read 31#5


/-- **Residual (semantics).** At `alloc_slot`'s return after the mapped group (the `mmap` placed at `x`
over `mSq` with the wrapper's window writes, then `mGF`'s stores), `QS` holds. -/
noncomputable def GrpMRet (k : State → State) (env : HeapEnv) (NI : NIT) (Q : VK.QT) : Prop :=
  ∀ p s X w U, GrpMH k env NI Q p s X w U → X.seq ≠ 0xff#8 → ∀ c len, GLen p X c len →
    ∀ cn u, MF p s U X len cn u → ∀ (z : Bool → BitVec 64), (∀ b, z b = (U b).regs.read 31#5) →
    ∀ (Y : Bool → State) (M : Bool → Memory) (x : BitVec 64),
    (∀ b, Q772.Wrote (Win (aB (s false).sp) 0x40) (mSq U X p.sc b) (Y b).mem) → (∀ b, (Y b).os = (U b).os) →
    (∀ b, ValidMmapAddr (Y b).mem x (pageAlignUp len.toNat) ∧
      k (Y b) = execMmapAt (Y b) x (pageAlignUp len.toNat) MMAP_PROT_RW) →
    (∀ b, Q772.Wrote (Win (aB (s false).sp) 0x40) ((Y b).mem.mapZero x (pageAlignUp len.toNat)) (M b)) →
    ∀ T : Bool → State, (∀ b, ∃ r : BitVec 5 → BitVec 64,
      SV (U b) (T b) ((mGF (M b) ((U false).regs.read 0) x len (cn b) p.sc c (sizeClassUnits p.sc * 16) (u b)
          0#8).read64 (aB (s false).sp + 8#64)) (aB (s false).sp + 0x60#64)
        (mGF (M b) ((U false).regs.read 0) x len (cn b) p.sc c (sizeClassUnits p.sc * 16) (u b) 0#8) r none
        (k (Y b)).os ∧
      RetR (mGF (M b) ((U false).regs.read 0) x len (cn b) p.sc c (sizeClassUnits p.sc * 16) (u b) 0#8)
        (aB (s false).sp) (z b) r) →
    TR k s T (Q p s)


end

end Q812AS.VM.VX
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC43
/-!
# q812 `alloc_slot` (Brief T, integration): the mapped chain with `x31` tracked (4)

Replay in namespace `Q812AS.VM.VX` of the mapped-group chain (`AllocSlot_GA11`.., their `Q812AS.VM` copies)
with the raw register `x31` tracked from alloc_meta's return: `KRB`'s callee-saved clause covers `j = 31`,
`MmG` has `v 31`, `GrpMRet` gets `z b = (U b).regs.read 31`; the chain starts from `VK.X.GrpMapX`. Generated by tools/ic/gen_vx.py.
-/
open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VM.VX

open Q812L2
open Q812C (TR upd fsub32 fsub64)
open Q812CI (zz hgOf)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds
  Q772.ldVal Mem.readSized

section
variable {k : State → State} {env : HeapEnv} {NI : NIT} {Q : VK.QT}

/-- The registers at `0x100c214` after the wrap: `KRB`'s, but `x1 = ctx`, `x3 = 1`. -/
noncomputable def KRW (u : State) (X : MallocngState) (sc c : Nat) (v : BitVec 5 → BitVec 64) : Prop :=
  (∃ v0, KRB u X sc c v0 ∧ ∀ j : BitVec 5, j ≠ 1#5 → j ≠ 3#5 → v j = v0 j) ∧
    v 1#5 = mallocCtxAddr ∧ v 3#5 = 1#64


/-- **Residual (variant of `GrpMS` for the wrap).** The mapped group at `0x100c214` after the `seq` wrap. -/
noncomputable def GrpMSW (k : State → State) (env : HeapEnv) (NI : NIT) (Q : VK.QT) : Prop :=
  ∀ p s X w U, GrpMH k env NI Q p s X w U → X.seq = 0xff#8 →
    ∀ V : Bool → State, (∀ b, ∃ v, SV (U b) (V b) 0x100c214#64 (aB (s false).sp)
      (mW (bMem (U b).mem X p.sc)) v none (U b).os ∧ KRW (U b) X p.sc (cc p X) v) →
      TR k s V (Q p s)


end

end Q812AS.VM.VX
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC45
/-!
# q812 `alloc_slot` (Brief T, integration): the `x31` chain after the `seq` wrap (1)

Replay in namespace `Q812AS.VM.VX.W` of the `x31` chain (`Q812AS.VM.VX`) for the wrap: memory `mSqW`
(`mW (bMem ..)`) for `mSq`, registers `VX.KRW` for `KRS`, `X.seq = 0xff`. Generated by tools/ic/gen_vxw.py.
-/
open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VM.VX.W

open Q812L2
open Q812C (TR upd fsub32 fsub64)
open Q812CI (zz hgOf)
open Q812AS.VM.VW (mSqW )

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds
  Q772.ldVal Mem.readSized

section
variable {k : State → State} {env : HeapEnv} {NI : NIT} {Q : VK.QT}

/-- The mapped group at `0x100c214`, `seq` stepped without wrapping. -/
noncomputable def GrpMS (k : State → State) (env : HeapEnv) (NI : NIT) (Q : VK.QT) : Prop :=
  ∀ p s X w U, GrpMH k env NI Q p s X w U → X.seq = 0xff#8 →
    ∀ V : Bool → State, (∀ b, ∃ v, SV (U b) (V b) 0x100c214#64 (aB (s false).sp)
      (mSqW U X p.sc b) v none (U b).os ∧
      KRW (U b) X p.sc (c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) v) → TR k s V (Q p s)



/-- The registers after the tests: `KRS`'s (with `x1 = seq + 1`), but `x1 = leV sc`. -/
noncomputable def KRT (u : State) (X : MallocngState) (sc c : Nat) (v : BitVec 5 → BitVec 64) : Prop :=
  ∃ v0, KRW u X sc c v0 ∧ (∀ j : BitVec 5, j ≠ 1#5 → v j = v0 j) ∧
    v 1#5 = leV sc



/-- The mapped group at `pc` after `step_seq` and the tests, under the side condition `C`. -/
noncomputable def GrpMSAt (k : State → State) (env : HeapEnv) (NI : NIT) (Q : VK.QT) (pc : BitVec 64)
    (C : MArgs → MallocngState → Prop) : Prop :=
  ∀ p s X w U, GrpMH k env NI Q p s X w U → X.seq = 0xff#8 → C p X →
    ∀ V : Bool → State, (∀ b, ∃ v, SV (U b) (V b) pc (aB (s false).sp)
      (mSqW U X p.sc b) v none (U b).os ∧
      KRT (U b) X p.sc (c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) v) → TR k s V (Q p s)



noncomputable def GrpMA (k : State → State) (env : HeapEnv) (NI : NIT) (Q : VK.QT) : Prop :=
  GrpMSAt k env NI Q 0x100c37c#64 (fun p _ => p.sc ≤ 31 ∧ p.sc % 2 = 0)


noncomputable def GrpMR (k : State → State) (env : HeapEnv) (NI : NIT) (Q : VK.QT) : Prop :=
  GrpMSAt k env NI Q 0x100c394#64 (fun p X => ¬ (p.sc ≤ 31 ∧ p.sc % 2 = 0) ∧ redC p X)


noncomputable def GrpMC (k : State → State) (env : HeapEnv) (NI : NIT) (Q : VK.QT) : Prop :=
  GrpMSAt k env NI Q 0x100c230#64 (fun p X => ¬ (p.sc ≤ 31 ∧ p.sc % 2 = 0) ∧ ¬ redC p X)



/-- The registers back at `0x100c224`: `KRT`'s, but `x1 = uN`, `x2 = usage + uN`, `x3 = ctx`. -/
noncomputable def KRA (u : State) (X : MallocngState) (sc c : Nat) (v : BitVec 5 → BitVec 64) : Prop :=
  ∃ v0, KRT u X sc c v0 ∧ (∀ j : BitVec 5, j ≠ 1#5 → j ≠ 2#5 → j ≠ 3#5 → v j = v0 j) ∧
    v 1#5 = uN X sc ∧ v 2#5 = X.usageByClass.getD sc 0#64 + uN X sc ∧ v 3#5 = 0x1011218#64



/-- The even small class back at `0x100c224` with the paired usage in `x2`. -/
noncomputable def GrpMAJ (k : State → State) (env : HeapEnv) (NI : NIT) (Q : VK.QT) : Prop :=
  ∀ p s X w U, GrpMH k env NI Q p s X w U → X.seq = 0xff#8 → p.sc ≤ 31 ∧ p.sc % 2 = 0 →
    ∀ V : Bool → State, (∀ b, ∃ v, SV (U b) (V b) 0x100c224#64 (aB (s false).sp)
      (mSqW U X p.sc b) v none (U b).os ∧
      KRA (U b) X p.sc (c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) v) → TR k s V (Q p s)



/-- The even small class at `pc` after the second test, under `C`. -/
noncomputable def GrpMAAt (k : State → State) (env : HeapEnv) (NI : NIT) (Q : VK.QT) (pc : BitVec 64)
    (C : MArgs → MallocngState → Prop) : Prop :=
  ∀ p s X w U, GrpMH k env NI Q p s X w U → X.seq = 0xff#8 → p.sc ≤ 31 ∧ p.sc % 2 = 0 → C p X →
    ∀ V : Bool → State, (∀ b, ∃ v, SV (U b) (V b) pc (aB (s false).sp)
      (mSqW U X p.sc b) v none (U b).os ∧
      KRA (U b) X p.sc (c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) v) → TR k s V (Q p s)



noncomputable def GrpMAR (k : State → State) (env : HeapEnv) (NI : NIT) (Q : VK.QT) : Prop := GrpMAAt k env NI Q 0x100c394#64 redC2


noncomputable def GrpMAC (k : State → State) (env : HeapEnv) (NI : NIT) (Q : VK.QT) : Prop :=
  GrpMAAt k env NI Q 0x100c230#64 (fun p X => ¬ redC2 p X)



/-- Count-reduction exits for the register predicate `R`, under the side condition `C`. -/
noncomputable def GrpRedN (k : State → State) (env : HeapEnv) (NI : NIT) (Q : VK.QT) (C : MArgs → MallocngState → Prop)
    (R : State → MallocngState → Nat → Nat → (BitVec 5 → BitVec 64) → Prop) : Prop :=
  ∀ p s X w U, GrpMH k env NI Q p s X w U → X.seq = 0xff#8 → C p X → newCnt p.sc (gA X p.sc) = none →
    RAt k env Q p s U 0x100c230#64 (mSqW U X p.sc)
      (fun b v => ∃ v0, R (U b) X p.sc (c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) v0 ∧
        ∀ j : BitVec 5, j ≠ 1#5 → v j = v0 j)


noncomputable def GrpRedS (k : State → State) (env : HeapEnv) (NI : NIT) (Q : VK.QT) (C : MArgs → MallocngState → Prop)
    (R : State → MallocngState → Nat → Nat → (BitVec 5 → BitVec 64) → Prop) : Prop :=
  ∀ p s X w U, GrpMH k env NI Q p s X w U → X.seq = 0xff#8 → C p X → ∀ n, newCnt p.sc (gA X p.sc) = some n →
    RAt k env Q p s U 0x100c3ec#64 (mSqW U X p.sc)
      (fun b v => ∃ v0, R (U b) X p.sc (c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) v0 ∧
        (∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → j ≠ 20#5 → v j = v0 j) ∧
        v 0#5 = BitVec.ofNat 64 n ∧ v 20#5 = BitVec.ofNat 64 n)


end

end Q812AS.VM.VX.W
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC46
/-!
# q812 `alloc_slot` (Brief T, integration): the `x31` chain after the `seq` wrap (2)

Replay in namespace `Q812AS.VM.VX.W` of the `x31` chain (`Q812AS.VM.VX`) for the wrap: memory `mSqW`
(`mW (bMem ..)`) for `mSq`, registers `VX.KRW` for `KRS`, `X.seq = 0xff`. Generated by tools/ic/gen_vxw.py.
-/
open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VM.VX.W

open Q812L2
open Q812C (TR upd fsub32 fsub64)
open Q812CI (zz hgOf)
open Q812AS.VM.VW (mSqW )

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds
  Q772.ldVal Mem.readSized

section
variable {k : State → State} {env : HeapEnv} {NI : NIT} {Q : VK.QT}



/-- The trimming entry after a count reduction. -/
noncomputable def GrpT408 (k : State → State) (env : HeapEnv) (NI : NIT) (Q : VK.QT) (C : MArgs → MallocngState → Prop)
    (R : State → MallocngState → Nat → Nat → (BitVec 5 → BitVec 64) → Prop) : Prop :=
  ∀ p s X w U, GrpMH k env NI Q p s X w U → X.seq = 0xff#8 → C p X → ∀ n, newCnt p.sc (gA X p.sc) = some n →
    RAt k env Q p s U 0x100c408#64 (mSqW U X p.sc)
      (fun b v => K408 (fun v1 => ∃ v0, R (U b) X p.sc (c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) v0 ∧
        (∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → j ≠ 20#5 → v1 j = v0 j) ∧
        v1 0#5 = BitVec.ofNat 64 n ∧ v1 20#5 = BitVec.ofNat 64 n)
        (BitVec.ofNat 64 (sizeClassUnits p.sc * 16) * BitVec.ofNat 64 n) v)



/-- The mapped group after the size computation, at `pc`, for entry condition `C`, entry registers `R`
and branch condition `D`. -/
noncomputable def GrpX (k : State → State) (env : HeapEnv) (NI : NIT) (Q : VK.QT) (pc : BitVec 64) (C : MArgs → MallocngState → Prop)
    (R : State → MallocngState → Nat → Nat → (BitVec 5 → BitVec 64) → Prop)
    (D : MArgs → MallocngState → Prop) : Prop :=
  ∀ p s X w U, GrpMH k env NI Q p s X w U → X.seq = 0xff#8 → C p X → D p X →
    RAt k env Q p s U pc (mSqW U X p.sc)
      (fun b v => K230 (R (U b) X p.sc (c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat))
        (BitVec.ofNat 64 (sizeClassUnits p.sc * 16) *
          BitVec.ofNat 64 (c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat)) v)


/-- The `mmap` set-up after trimming, from a `GrpX` entry. -/
noncomputable def GrpXT (k : State → State) (env : HeapEnv) (NI : NIT) (Q : VK.QT) (C : MArgs → MallocngState → Prop)
    (R : State → MallocngState → Nat → Nat → (BitVec 5 → BitVec 64) → Prop)
    (x2f : MArgs → MallocngState → BitVec 64) : Prop :=
  ∀ p s X w U, GrpMH k env NI Q p s X w U → X.seq = 0xff#8 → C p X → trimC p X → ∀ n26 n20,
    TrimRes (rrq p.req) (rnd (gAv p X)) (x2f p X) (sizeClassUnits p.sc * 16)
      (c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) n26 n20 →
    RAt k env Q p s U 0x100c260#64 (mSqW U X p.sc)
      (fun b v => KT (K230 (R (U b) X p.sc (c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat)) (gAv p X))
        (rrq p.req) n26 n20 v)


/-- The inner predicate of `GrpT408` (new count `n`). -/
noncomputable def RN (R : State → MallocngState → Nat → Nat → (BitVec 5 → BitVec 64) → Prop) (u : State) (X : MallocngState)
    (sc c n : Nat) (v1 : BitVec 5 → BitVec 64) : Prop :=
  ∃ v0, R u X sc c v0 ∧ (∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → j ≠ 20#5 → v1 j = v0 j) ∧
    v1 0#5 = BitVec.ofNat 64 n ∧ v1 20#5 = BitVec.ofNat 64 n


/-- The `mmap` set-up after trimming, from a reduced count `n`. -/
noncomputable def GrpTT (k : State → State) (env : HeapEnv) (NI : NIT) (Q : VK.QT) (C : MArgs → MallocngState → Prop)
    (R : State → MallocngState → Nat → Nat → (BitVec 5 → BitVec 64) → Prop)
    (x2f : MArgs → MallocngState → BitVec 64) : Prop :=
  ∀ p s X w U, GrpMH k env NI Q p s X w U → X.seq = 0xff#8 → C p X → ∀ n, newCnt p.sc (gA X p.sc) = some n →
    ∀ n26 n20, TrimRes (rrq p.req)
      (rnd (BitVec.ofNat 64 (sizeClassUnits p.sc * 16) * BitVec.ofNat 64 n)) (x2f p X)
      (sizeClassUnits p.sc * 16) n n26 n20 →
    RAt k env Q p s U 0x100c260#64 (mSqW U X p.sc)
      (fun b v => KT (K408 (RN R (U b) X p.sc (c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) n)
        (BitVec.ofNat 64 (sizeClassUnits p.sc * 16) * BitVec.ofNat 64 n)) (rrq p.req) n26 n20 v)


/-- `GrpX` at the `mmap` entry. -/
noncomputable def GrpXM (k : State → State) (env : HeapEnv) (NI : NIT) (Q : VK.QT) (C : MArgs → MallocngState → Prop)
    (R : State → MallocngState → Nat → Nat → (BitVec 5 → BitVec 64) → Prop) : Prop :=
  ∀ p s X w U, GrpMH k env NI Q p s X w U → X.seq = 0xff#8 → C p X → ntrimC p X →
    RAt k env Q p s U 0x100d114#64 (mSqW U X p.sc)
      (fun b v => MmR (K230 (R (U b) X p.sc (c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat)) (gAv p X))
        (rnd (gAv p X)) v)


/-- `GrpXT` at the `mmap` entry. -/
noncomputable def GrpXTM (k : State → State) (env : HeapEnv) (NI : NIT) (Q : VK.QT) (C : MArgs → MallocngState → Prop)
    (R : State → MallocngState → Nat → Nat → (BitVec 5 → BitVec 64) → Prop)
    (x2f : MArgs → MallocngState → BitVec 64) : Prop :=
  ∀ p s X w U, GrpMH k env NI Q p s X w U → X.seq = 0xff#8 → C p X → trimC p X → ∀ n26 n20,
    TrimRes (rrq p.req) (rnd (gAv p X)) (x2f p X) (sizeClassUnits p.sc * 16)
      (c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) n26 n20 →
    RAt k env Q p s U 0x100d114#64 (mSqW U X p.sc)
      (fun b v => MmR (KT (K230 (R (U b) X p.sc (c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat)) (gAv p X))
        (rrq p.req) n26 n20) n26 v)


end

end Q812AS.VM.VX.W
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC47
/-!
# q812 `alloc_slot` (Brief T, integration): the `x31` chain after the `seq` wrap (3)

Replay in namespace `Q812AS.VM.VX.W` of the `x31` chain (`Q812AS.VM.VX`) for the wrap: memory `mSqW`
(`mW (bMem ..)`) for `mSq`, registers `VX.KRW` for `KRS`, `X.seq = 0xff`. Generated by tools/ic/gen_vxw.py.
-/
open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VM.VX.W

open Q812L2
open Q812C (TR upd fsub32 fsub64)
open Q812CI (zz hgOf)
open Q812AS.VM.VW (mSqW )

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds
  Q772.ldVal Mem.readSized

section
variable {k : State → State} {env : HeapEnv} {NI : NIT} {Q : VK.QT}

/-- `GrpTT` at the `mmap` entry. -/
noncomputable def GrpTTM (k : State → State) (env : HeapEnv) (NI : NIT) (Q : VK.QT) (C : MArgs → MallocngState → Prop)
    (R : State → MallocngState → Nat → Nat → (BitVec 5 → BitVec 64) → Prop)
    (x2f : MArgs → MallocngState → BitVec 64) : Prop :=
  ∀ p s X w U, GrpMH k env NI Q p s X w U → X.seq = 0xff#8 → C p X → ∀ n, newCnt p.sc (gA X p.sc) = some n →
    ∀ n26 n20, TrimRes (rrq p.req)
      (rnd (BitVec.ofNat 64 (sizeClassUnits p.sc * 16) * BitVec.ofNat 64 n)) (x2f p X)
      (sizeClassUnits p.sc * 16) n n26 n20 →
    RAt k env Q p s U 0x100d114#64 (mSqW U X p.sc)
      (fun b v => MmR (KT (K408 (RN R (U b) X p.sc (c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) n)
        (BitVec.ofNat 64 (sizeClassUnits p.sc * 16) * BitVec.ofNat 64 n)) (rrq p.req) n26 n20) n26 v)


/-- The memory and stack facts `mmAC` needs at `mmap`'s entry (`B = aB sp`, memory `mSq`, `mA` the new
`meta`), with `cn` = `ctx.mmap_counter` and `u` = `ctx.usage_by_class[sc]`. -/
structure MF (p : MArgs) (s U : Bool → State) (X : MallocngState) (len : BitVec 64)
    (cn : Bool → BitVec 32) (u : Bool → BitVec 64) : Prop where
  x0e : ∀ b, (U b).regs.read 0 = (U false).regs.read 0
  hal : (aB (s false).sp).toNat % 16 = 0
  hB : 0x40 ≤ (aB (s false).sp).toNat
  hBf : (aB (s false).sp).toNat + 0x60 < 2 ^ 64
  hle : ∀ b, (aB (s false).sp + 0x60#64).toNat ≤ (s b).sp.toNat
  hra : ∀ b, (0x100c074#64 : BitVec 64) ≠ (s b).regs.read 30
  hW : ∀ b a, Win (aB (s false).sp) 0x40 a → IsRw (mSqW U X p.sc b) a
  hl0 : len.toNat ≠ 0
  hlB : len.toNat ≤ 0x7ffffffffffffffe
  hsz : BitVec.ofNat 64 (sizeClassUnits p.sc * 16) ≠ 0#64
  hgap : ∀ b, ∃ base, ValidMmapAddr (mSqW U X p.sc b) base (pageAlignUp len.toNat)
  hph : ∀ b, pageAlignUp len.toNat ≤ (U b).os.physMemAvail
  hpe : ∀ a, (mSqW U X p.sc false).perm a = (mSqW U X p.sc true).perm a
  hve : ∀ a, (mSqW U X p.sc false).vmMeta a = (mSqW U X p.sc true).vmMeta a
  hpo : (U false).os.physMemAvail = (U true).os.physMemAvail
  hA : ((U false).regs.read 0).toNat + 64 < 2 ^ 64
  dMC : ((U false).regs.read 0).toNat + 40 ≤ mallocCtxAddr.toNat ∨
    mallocCtxAddr.toNat + 0x398 ≤ ((U false).regs.read 0).toNat
  dWA : ∀ a, Win (aB (s false).sp) 0x40 a →
    a.toNat < ((U false).regs.read 0).toNat ∨ ((U false).regs.read 0).toNat + 40 ≤ a.toNat
  dWC : ∀ a, Win (aB (s false).sp) 0x40 a → a.toNat < mallocCtxAddr.toNat ∨ mallocCtxAddr.toNat + 0x398 ≤ a.toNat
  hCm : ∀ b i, i < 0x398 → ((mSqW U X p.sc b).perm (mallocCtxAddr + BitVec.ofNat 64 i)).isSome
  hrA : ∀ b i, i < 40 → IsRw (mSqW U X p.sc b) ((U false).regs.read 0 + BitVec.ofNat 64 i)
  hcn : ∀ b, U32At (mSqW U X p.sc b) (mallocCtxAddr + 0x0c#64) (cn b)
  hu : ∀ b, U64At (mSqW U X p.sc b) (uAd p.sc) (u b)
  hpv : ∀ b, U64At (mSqW U X p.sc b) ((U false).regs.read 0) 0#64
  hnx : ∀ b, U64At (mSqW U X p.sc b) ((U false).regs.read 0 + 8#64) 0#64
  hac : ∀ b, U64At (mSqW U X p.sc b) (aAd p.sc) 0#64
  hfr : ∀ b o, o + 8 ≤ 0x60 → Q772.RwN (mSqW U X p.sc b) (aB (s false).sp + BitVec.ofNat 64 o) 8


/-- **Residual (memory).** The facts `MF` hold at `mmap`'s entry on every mapped-group path. -/
noncomputable def GrpMMem (k : State → State) (env : HeapEnv) (NI : NIT) (Q : VK.QT) : Prop :=
  ∀ p s X w U, GrpMH k env NI Q p s X w U → X.seq = 0xff#8 → ∀ c len, GLen p X c len →
    ∃ cn u, MF p s U X len cn u


/-- **Residual (semantics).** At `alloc_slot`'s return after the mapped group (the `mmap` placed at `x`
over `mSq` with the wrapper's window writes, then `mGF`'s stores), `QS` holds. -/
noncomputable def GrpMRet (k : State → State) (env : HeapEnv) (NI : NIT) (Q : VK.QT) : Prop :=
  ∀ p s X w U, GrpMH k env NI Q p s X w U → X.seq = 0xff#8 → ∀ c len, GLen p X c len →
    ∀ cn u, MF p s U X len cn u → ∀ (z : Bool → BitVec 64), (∀ b, z b = (U b).regs.read 31#5) →
    ∀ (Y : Bool → State) (M : Bool → Memory) (x : BitVec 64),
    (∀ b, Q772.Wrote (Win (aB (s false).sp) 0x40) (mSqW U X p.sc b) (Y b).mem) → (∀ b, (Y b).os = (U b).os) →
    (∀ b, ValidMmapAddr (Y b).mem x (pageAlignUp len.toNat) ∧
      k (Y b) = execMmapAt (Y b) x (pageAlignUp len.toNat) MMAP_PROT_RW) →
    (∀ b, Q772.Wrote (Win (aB (s false).sp) 0x40) ((Y b).mem.mapZero x (pageAlignUp len.toNat)) (M b)) →
    ∀ T : Bool → State, (∀ b, ∃ r : BitVec 5 → BitVec 64,
      SV (U b) (T b) ((mGF (M b) ((U false).regs.read 0) x len (cn b) p.sc c (sizeClassUnits p.sc * 16) (u b)
          0#8).read64 (aB (s false).sp + 8#64)) (aB (s false).sp + 0x60#64)
        (mGF (M b) ((U false).regs.read 0) x len (cn b) p.sc c (sizeClassUnits p.sc * 16) (u b) 0#8) r none
        (k (Y b)).os ∧
      RetR (mGF (M b) ((U false).regs.read 0) x len (cn b) p.sc c (sizeClassUnits p.sc * 16) (u b) 0#8)
        (aB (s false).sp) (z b) r) →
    TR k s T (Q p s)



/-- `MF` without the facts `GrpMH` gives (`x0e`, `hal`, `hB`, `hBf`, `hle`, `hra`, `hsz`,
`hpe`, `hve`, `hpo`). -/
structure MF2 (p : MArgs) (s U : Bool → State) (X : MallocngState) (len : BitVec 64)
    (cn : Bool → BitVec 32) (u : Bool → BitVec 64) : Prop where
  hW : ∀ b a, Win (aB (s false).sp) 0x40 a → IsRw (mSqW U X p.sc b) a
  hl0 : len.toNat ≠ 0
  hlB : len.toNat ≤ 0x7ffffffffffffffe
  hgap : ∀ b, ∃ base, ValidMmapAddr (mSqW U X p.sc b) base (pageAlignUp len.toNat)
  hph : ∀ b, pageAlignUp len.toNat ≤ (U b).os.physMemAvail
  hA : ((U false).regs.read 0).toNat + 64 < 2 ^ 64
  dMC : ((U false).regs.read 0).toNat + 40 ≤ mallocCtxAddr.toNat ∨
    mallocCtxAddr.toNat + 0x398 ≤ ((U false).regs.read 0).toNat
  dWA : ∀ a, Win (aB (s false).sp) 0x40 a →
    a.toNat < ((U false).regs.read 0).toNat ∨ ((U false).regs.read 0).toNat + 40 ≤ a.toNat
  dWC : ∀ a, Win (aB (s false).sp) 0x40 a → a.toNat < mallocCtxAddr.toNat ∨ mallocCtxAddr.toNat + 0x398 ≤ a.toNat
  hCm : ∀ b i, i < 0x398 → ((mSqW U X p.sc b).perm (mallocCtxAddr + BitVec.ofNat 64 i)).isSome
  hrA : ∀ b i, i < 40 → IsRw (mSqW U X p.sc b) ((U false).regs.read 0 + BitVec.ofNat 64 i)
  hcn : ∀ b, U32At (mSqW U X p.sc b) (mallocCtxAddr + 0x0c#64) (cn b)
  hu : ∀ b, U64At (mSqW U X p.sc b) (uAd p.sc) (u b)
  hpv : ∀ b, U64At (mSqW U X p.sc b) ((U false).regs.read 0) 0#64
  hnx : ∀ b, U64At (mSqW U X p.sc b) ((U false).regs.read 0 + 8#64) 0#64
  hac : ∀ b, U64At (mSqW U X p.sc b) (aAd p.sc) 0#64
  hfr : ∀ b o, o + 8 ≤ 0x60 → Q772.RwN (mSqW U X p.sc b) (aB (s false).sp + BitVec.ofNat 64 o) 8


/-- **Residual (memory), reduced.** `MF2` at `mmap`'s entry on every mapped-group path. -/
noncomputable def GrpMMem2 (k : State → State) (env : HeapEnv) (NI : NIT) (Q : VK.QT) : Prop :=
  ∀ p s X w U, GrpMH k env NI Q p s X w U → X.seq = 0xff#8 → ∀ c len, GLen p X c len →
    ∃ cn u, MF2 p s U X len cn u


end

end Q812AS.VM.VX.W
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC48
/-!
# q812 `alloc_slot` (Brief T, integration): the `x31` chain after the `seq` wrap (4)

Replay in namespace `Q812AS.VM.VX.W` of the `x31` chain (`Q812AS.VM.VX`) for the wrap: memory `mSqW`
(`mW (bMem ..)`) for `mSq`, registers `VX.KRW` for `KRS`, `X.seq = 0xff`. Generated by tools/ic/gen_vxw.py.
-/
open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VM.VX.W

open Q812L2
open Q812C (TR upd fsub32 fsub64)
open Q812CI (zz hgOf)
open Q812AS.VM.VW (mSqW )

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds
  Q772.ldVal Mem.readSized

section
variable {k : State → State} {env : HeapEnv} {NI : NIT} {Q : VK.QT}


/-- `MF2` without `hCm`, `hcn`, `hu`, `hac`, `hpv`, `hnx`. -/
structure MF3 (p : MArgs) (s U : Bool → State) (X : MallocngState) (len : BitVec 64) : Prop where
  hW : ∀ b a, Win (aB (s false).sp) 0x40 a → IsRw (mSqW U X p.sc b) a
  hl0 : len.toNat ≠ 0
  hlB : len.toNat ≤ 0x7ffffffffffffffe
  hgap : ∀ b, ∃ base, ValidMmapAddr (mSqW U X p.sc b) base (pageAlignUp len.toNat)
  hph : ∀ b, pageAlignUp len.toNat ≤ (U b).os.physMemAvail
  hA : ((U false).regs.read 0).toNat + 64 < 2 ^ 64
  dMC : ((U false).regs.read 0).toNat + 40 ≤ mallocCtxAddr.toNat ∨
    mallocCtxAddr.toNat + 0x398 ≤ ((U false).regs.read 0).toNat
  dWA : ∀ a, Win (aB (s false).sp) 0x40 a →
    a.toNat < ((U false).regs.read 0).toNat ∨ ((U false).regs.read 0).toNat + 40 ≤ a.toNat
  dWC : ∀ a, Win (aB (s false).sp) 0x40 a → a.toNat < mallocCtxAddr.toNat ∨ mallocCtxAddr.toNat + 0x398 ≤ a.toNat
  hrA : ∀ b i, i < 40 → IsRw (mSqW U X p.sc b) ((U false).regs.read 0 + BitVec.ofNat 64 i)
  hfr : ∀ b o, o + 8 ≤ 0x60 → Q772.RwN (mSqW U X p.sc b) (aB (s false).sp + BitVec.ofNat 64 o) 8


/-- **Residual (memory), reduced again.** `MF3` at `mmap`'s entry on every mapped-group path. -/
noncomputable def GrpMMem3 (k : State → State) (env : HeapEnv) (NI : NIT) (Q : VK.QT) : Prop :=
  ∀ p s X w U, GrpMH k env NI Q p s X w U → X.seq = 0xff#8 → ∀ c len, GLen p X c len → MF3 p s U X len


end

end Q812AS.VM.VX.W
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC50
/-!
# q812 `alloc_slot` (Brief T, integration): the mapped group's return reduced to its final memory

`GrpMRet` (both variants, `VX` over `mSq` and `VX.W` over the wrap's `mSqW`) at `alloc_slot`'s return
after the mapped group: the stop, the restored registers (the outer frame survives `mq`, the `mmap`
wrapper's window, `mapZero` and `mGF`'s stores: `frameFin`, then `restore`), the return address and
`sp`, `tpidr_el0`, `v8`–`v15`, `fpsr`, `exclFails`, `x31` (alloc_meta's `LowEq`), the `os` fields
(`execMmapAt` only moves `physMemAvail`) and `AbiReturn` are discharged here (`retCore`). What is
left, **`GrpMFin`**, is about the final memory `mGF ..` only (`FinOut`, as `NestFin` for the nested
path): the claim `w'` (`idx = 0`), `Ext`, `RegNew`, the image and low-equivalence facts of `finalSU`,
and `SPost`'s memory clauses. **`grpMRet_of`**, **`grpMRetW_of`**, and in `Q812AS`
**`allocSlot_dev26 hF`**: the published type from `GrpMFin` alone.
-/
open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VM.VX

open Q812L2
open Q812CI (fa)

/-- What the frame argument needs of the memory `mq` before `mmap`: read-write bytes off `ctx` keep
their value and stay read-write. -/
noncomputable def MQ (U : Bool → State) (mq : Bool → Memory) : Prop :=
  ∀ b a, IsRw (U b).mem a → a.toNat + 1 < 2 ^ 64 → (a.toNat < 16847384 ∨ 16847384 + 0x398 ≤ a.toNat) →
    IsRw (mq b) a ∧ (mq b).read8 a = (U b).mem.read8 a

section
variable {k : State → State} {env : HeapEnv} {NI : NIT} {Q : VK.QT}

/-- The final memory's obligations, as in `NestFin`: `F` the final memory, `O` the final `os`. -/
noncomputable def FinOut (env : HeapEnv) (p : MArgs) (s : Bool → State) (F : Bool → Memory) (O : Bool → LinuxOsState) :
    Prop :=
  ∃ w' : MOut, w'.idx = 0 ∧ Ext p w' ∧ (∀ b, RegNew p w' (s b)) ∧
    (∀ b (u : State), u.mem = F b → ImageLoaded u) ∧
    (∀ b a, InImage a → (F b).perm a = (s b).mem.perm a ∧ (F b).vmMeta a = (s b).mem.vmMeta a) ∧
    (∀ b a, FrozenStatic a → (F b).read8 a = (s b).mem.read8 a) ∧
    (∀ a, (F false).perm a = (F true).perm a) ∧
    (∀ a, (F false).vmMeta a = (F true).vmMeta a) ∧
    (∀ a, ¬ (mSecOut p (fun i => i = 0#5) (s false)).mem a → (F false).read8 a = (F true).read8 a) ∧
    ∀ T' : Bool → State, (∀ b, (T' b).mem = F b) → (∀ b, (T' b).regs.read 0 = 0#64) →
      (∀ b, (T' b).os = O b) → (∀ b, Arm64Ct.AbiReturn (s b) (T' b)) → ∀ b,
      Arm64Ct.MemFrame (MFp p.L p.st p.rs p.fl p.stackLo (s b)) (s b) (T' b) ∧
      Arm64Ct.PermKept env.others (s b) (T' b) ∧
      SIT p w'.st ∧ AvailNotLazy (T' b) w'.st ∧
      MBody env p.L (claimSlot w'.st w'.gPos w'.idx) w'.rs p.fl (T' b) ∧
      MGrow p.st w'.st p.rs w'.rs p.fl (s b) (T' b) ∧ ClaimOk p.sc p.req w'.st w'.gPos w'.idx (T' b)

/-- **Residual (final memory and state) of the mapped group**, both `seq` cases (`mq` = `mSq` or the
wrap's `mSqW`): at `mmap`'s entry facts (`MF`), after the wrapper's window writes, the placement at
`x`, and `mGF`'s stores, the final memory meets `FinOut`. -/
noncomputable def GrpMFin (k : State → State) (env : HeapEnv) (NI : NIT) (Q : VK.QT) : Prop :=
  ∀ p s X w U, GrpMH k env NI Q p s X w U → ∀ c len, GLen p X c len →
    ∀ cn u (mq : Bool → Memory),
    ((X.seq ≠ 0xff#8 ∧ mq = mSq U X p.sc ∧ MF p s U X len cn u) ∨
      (X.seq = 0xff#8 ∧ mq = VW.mSqW U X p.sc ∧ W.MF p s U X len cn u)) →
    ∀ (Y : Bool → State) (M : Bool → Memory) (x : BitVec 64),
    (∀ b, Q772.Wrote (Win (aB (s false).sp) 0x40) (mq b) (Y b).mem) → (∀ b, (Y b).os = (U b).os) →
    (∀ b, ValidMmapAddr (Y b).mem x (pageAlignUp len.toNat) ∧
      k (Y b) = execMmapAt (Y b) x (pageAlignUp len.toNat) MMAP_PROT_RW) →
    (∀ b, Q772.Wrote (Win (aB (s false).sp) 0x40) ((Y b).mem.mapZero x (pageAlignUp len.toNat)) (M b)) →
    FinOut env p s
      (fun b => mGF (M b) ((U false).regs.read 0) x len (cn b) p.sc c (sizeClassUnits p.sc * 16) (u b) 0#8)
      (fun b => (k (Y b)).os)

end

end Q812AS.VM.VX
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC51
/-!
# q812 `alloc_slot` (Brief T, integration): `GrpMFin`'s image and permission clauses

- `MQI`, `mqi_sq`, `mqi_sqW`: the memory before `mmap` (`mSq`, the wrap's `mSqW`) has alloc_meta's
  permissions and VM metadata, and its bytes off `ctx`;
- `WG`, **`wrote_mGF`**: `mGF`'s stores write exactly the new `meta` (40 bytes), the group header
  (16 bytes at `x`), and three `ctx` words, all read-write;
- `nimg_reg`: the `mmap`ed range misses the image (each image page has a byte mapped at entry,
  `AllocMetaV3`'s `nimg_page` with the region asked unmapped only on image bytes);
- `mz_perm_congr`, `mz_vm_congr`: `mapZero` is a function of the permissions and VM metadata;
- **`grpImg`**: `FinOut`'s five image/permission clauses for the final memory;
- **`GrpMFin2`** (`FinOut2`: `FinOut` without them), **`grpMFin_of`**, **`allocSlot_dev27`**.
-/
open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VM.VX

open Q812L2
open Q812CI (fa zz)

/-- What the image argument needs of the memory `mq` before `mmap`. -/
noncomputable def MQI (U : Bool → State) (mq : Bool → Memory) : Prop :=
  ∀ b a, (mq b).perm a = (U b).mem.perm a ∧ (mq b).vmMeta a = (U b).mem.vmMeta a ∧
    ((a.toNat < 16847384 ∨ 16847384 + 0x398 ≤ a.toNat) → (mq b).read8 a = (U b).mem.read8 a)

/-- `mGF`'s store footprint. -/
noncomputable def WG (mA x : BitVec 64) (sc : Nat) (a : BitVec 64) : Prop :=
  (∃ j, j < 40 ∧ a = mA + BitVec.ofNat 64 j) ∨ (∃ j, j < 16 ∧ a = x + BitVec.ofNat 64 j) ∨
    (∃ j, j < 8 ∧ a = uAd sc + BitVec.ofNat 64 j) ∨ (∃ j, j < 8 ∧ a = aAd sc + BitVec.ofNat 64 j) ∨
    (∃ j, j < 4 ∧ a = mallocCtxAddr + 0x0c#64 + BitVec.ofNat 64 j)

section
variable {k : State → State} {env : HeapEnv} {NI : NIT} {Q : VK.QT}

/-- `FinOut` without the image and permission clauses. -/
noncomputable def FinOut2 (env : HeapEnv) (p : MArgs) (s : Bool → State) (F : Bool → Memory) (O : Bool → LinuxOsState) :
    Prop :=
  ∃ w' : MOut, w'.idx = 0 ∧ Ext p w' ∧ (∀ b, RegNew p w' (s b)) ∧
    (∀ a, ¬ (mSecOut p (fun i => i = 0#5) (s false)).mem a → (F false).read8 a = (F true).read8 a) ∧
    ∀ T' : Bool → State, (∀ b, (T' b).mem = F b) → (∀ b, (T' b).regs.read 0 = 0#64) →
      (∀ b, (T' b).os = O b) → (∀ b, Arm64Ct.AbiReturn (s b) (T' b)) → ∀ b,
      Arm64Ct.MemFrame (MFp p.L p.st p.rs p.fl p.stackLo (s b)) (s b) (T' b) ∧
      Arm64Ct.PermKept env.others (s b) (T' b) ∧
      SIT p w'.st ∧ AvailNotLazy (T' b) w'.st ∧
      MBody env p.L (claimSlot w'.st w'.gPos w'.idx) w'.rs p.fl (T' b) ∧
      MGrow p.st w'.st p.rs w'.rs p.fl (s b) (T' b) ∧ ClaimOk p.sc p.req w'.st w'.gPos w'.idx (T' b)

/-- **Residual** `GrpMFin` without the image and permission clauses. -/
noncomputable def GrpMFin2 (k : State → State) (env : HeapEnv) (NI : NIT) (Q : VK.QT) : Prop :=
  ∀ p s X w U, GrpMH k env NI Q p s X w U → ∀ c len, GLen p X c len →
    ∀ cn u (mq : Bool → Memory),
    ((X.seq ≠ 0xff#8 ∧ mq = mSq U X p.sc ∧ MF p s U X len cn u) ∨
      (X.seq = 0xff#8 ∧ mq = VW.mSqW U X p.sc ∧ W.MF p s U X len cn u)) →
    ∀ (Y : Bool → State) (M : Bool → Memory) (x : BitVec 64),
    (∀ b, Q772.Wrote (Win (aB (s false).sp) 0x40) (mq b) (Y b).mem) → (∀ b, (Y b).os = (U b).os) →
    (∀ b, ValidMmapAddr (Y b).mem x (pageAlignUp len.toNat) ∧
      k (Y b) = execMmapAt (Y b) x (pageAlignUp len.toNat) MMAP_PROT_RW) →
    (∀ b, Q772.Wrote (Win (aB (s false).sp) 0x40) ((Y b).mem.mapZero x (pageAlignUp len.toNat)) (M b)) →
    FinOut2 env p s
      (fun b => mGF (M b) ((U false).regs.read 0) x len (cn b) p.sc c (sizeClassUnits p.sc * 16) (u b) 0#8)
      (fun b => (k (Y b)).os)

end

end Q812AS.VM.VX
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC52
/-!
# q812 `alloc_slot` (Brief T, integration): the mapped group's final bytes agree in the two runs

`FinOut2`'s `hML`: outside the outer call's memory secrets (`p.sec`'s bytes, the stack below the
entry `sp`) the final memories of the two runs agree.
- `am_pub`: a byte public for `alloc_slot` is public for alloc_meta's call (`pA`);
- `ml_sq`, `ml_sqW`: `mq`'s stores are the same in both runs; `ml_mz`: so are `mapZero`'s (same
  permissions); the wrapper's window is stack below the entry `sp` (secret);
- `mq_lo`: `mq` keeps `ctx`'s bytes below `unmap_seq`, so `ctx.mmap_counter` and
  `ctx.usage_by_class[sc]` (read before `mGF`'s stores: `cn`, `u`) are the pure state's in both
  runs; the new `meta`'s word at `+0x20` (read by `segA`) is public (`meta_area` bytes are neither
  live nor `others`);
- `ml_mGF`; **`grpML`**; **`GrpMFin3`** (`FinOut2` without `hML`), `grpMFin2_of`, **`allocSlot_dev28`**.
-/
open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VM.VX

open Q812L2
open Q812CI (fa zz ML)

/-- `mq` keeps `ctx`'s bytes below `unmap_seq`. -/
noncomputable def MQL (U : Bool → State) (mq : Bool → Memory) : Prop :=
  ∀ b a, a.toNat < 16847384 + 0x350 → (mq b).read8 a = (U b).mem.read8 a

section
variable {k : State → State} {env : HeapEnv} {NI : NIT} {Q : VK.QT}

/-- `FinOut2` without `hML`. -/
noncomputable def FinOut3 (env : HeapEnv) (p : MArgs) (s : Bool → State) (F : Bool → Memory) (O : Bool → LinuxOsState) :
    Prop :=
  ∃ w' : MOut, w'.idx = 0 ∧ Ext p w' ∧ (∀ b, RegNew p w' (s b)) ∧
    ∀ T' : Bool → State, (∀ b, (T' b).mem = F b) → (∀ b, (T' b).regs.read 0 = 0#64) →
      (∀ b, (T' b).os = O b) → (∀ b, Arm64Ct.AbiReturn (s b) (T' b)) → ∀ b,
      Arm64Ct.MemFrame (MFp p.L p.st p.rs p.fl p.stackLo (s b)) (s b) (T' b) ∧
      Arm64Ct.PermKept env.others (s b) (T' b) ∧
      SIT p w'.st ∧ AvailNotLazy (T' b) w'.st ∧
      MBody env p.L (claimSlot w'.st w'.gPos w'.idx) w'.rs p.fl (T' b) ∧
      MGrow p.st w'.st p.rs w'.rs p.fl (s b) (T' b) ∧ ClaimOk p.sc p.req w'.st w'.gPos w'.idx (T' b)

/-- **Residual** `GrpMFin2` without `hML`. -/
noncomputable def GrpMFin3 (k : State → State) (env : HeapEnv) (NI : NIT) (Q : VK.QT) : Prop :=
  ∀ p s X w U, GrpMH k env NI Q p s X w U → ∀ c len, GLen p X c len →
    ∀ cn u (mq : Bool → Memory),
    ((X.seq ≠ 0xff#8 ∧ mq = mSq U X p.sc ∧ MF p s U X len cn u) ∨
      (X.seq = 0xff#8 ∧ mq = VW.mSqW U X p.sc ∧ W.MF p s U X len cn u)) →
    ∀ (Y : Bool → State) (M : Bool → Memory) (x : BitVec 64),
    (∀ b, Q772.Wrote (Win (aB (s false).sp) 0x40) (mq b) (Y b).mem) → (∀ b, (Y b).os = (U b).os) →
    (∀ b, ValidMmapAddr (Y b).mem x (pageAlignUp len.toNat) ∧
      k (Y b) = execMmapAt (Y b) x (pageAlignUp len.toNat) MMAP_PROT_RW) →
    (∀ b, Q772.Wrote (Win (aB (s false).sp) 0x40) ((Y b).mem.mapZero x (pageAlignUp len.toNat)) (M b)) →
    FinOut3 env p s
      (fun b => mGF (M b) ((U false).regs.read 0) x len (cn b) p.sc c (sizeClassUnits p.sc * 16) (u b) 0#8)
      (fun b => (k (Y b)).os)

end

end Q812AS.VM.VX
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC53
/-!
# q812 `alloc_slot` (Brief T, integration): `MemFrame` and `PermKept` on the mapped-group path

- `amReg`: an allocator region byte of alloc_meta's output was a region at entry or unmapped then;
- `mfp_up`: alloc_meta's footprint (entered at `T0`) lies in `alloc_slot`'s (entered at `s`);
- **`uFrame`**: a byte off `alloc_slot`'s footprint `MFp` has, at alloc_meta's return, the entry's
  permission, VM metadata and value (the prologue's writes and alloc_meta's `MemFrame`);
- **`grpPK`**: `PermKept env.others` for the final memory (`others` bytes are mapped, so `mapZero`
  misses them; `mGF`'s and the window's writes keep permissions);
- **`grpMF`**: `MemFrame` for the final memory: `mGF`'s footprint (the new `meta`: a region byte
  neither live nor in flight, or unmapped at entry; the header: inside the fresh mapping; three `ctx`
  words), the window (stack), the fresh mapping (unmapped at entry, off the image) and `mq`'s `ctx`
  bytes all lie in `MFp`;
- **`GrpMFin4`** (`FinOut4`: `FinOut3` without `MemFrame`, `PermKept`), `grpMFin3_of`,
  **`allocSlot_dev29`**.
-/
open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VM.VX

open Q812L2
open Q812CI (fa zz ML)

section
variable {k : State → State} {env : HeapEnv} {NI : NIT} {Q : VK.QT}

/-- `FinOut3` without `MemFrame` and `PermKept`: the pure state and its representation. -/
noncomputable def FinOut4 (env : HeapEnv) (p : MArgs) (s : Bool → State) (F : Bool → Memory) (O : Bool → LinuxOsState) :
    Prop :=
  ∃ w' : MOut, w'.idx = 0 ∧ Ext p w' ∧ (∀ b, RegNew p w' (s b)) ∧
    ∀ T' : Bool → State, (∀ b, (T' b).mem = F b) → (∀ b, (T' b).regs.read 0 = 0#64) →
      (∀ b, (T' b).os = O b) → (∀ b, Arm64Ct.AbiReturn (s b) (T' b)) → ∀ b,
      SIT p w'.st ∧ AvailNotLazy (T' b) w'.st ∧
      MBody env p.L (claimSlot w'.st w'.gPos w'.idx) w'.rs p.fl (T' b) ∧
      MGrow p.st w'.st p.rs w'.rs p.fl (s b) (T' b) ∧ ClaimOk p.sc p.req w'.st w'.gPos w'.idx (T' b)

/-- **Residual** `GrpMFin3` without `MemFrame` and `PermKept`. -/
noncomputable def GrpMFin4 (k : State → State) (env : HeapEnv) (NI : NIT) (Q : VK.QT) : Prop :=
  ∀ p s X w U, GrpMH k env NI Q p s X w U → ∀ c len, GLen p X c len →
    ∀ cn u (mq : Bool → Memory),
    ((X.seq ≠ 0xff#8 ∧ mq = mSq U X p.sc ∧ MF p s U X len cn u) ∨
      (X.seq = 0xff#8 ∧ mq = VW.mSqW U X p.sc ∧ W.MF p s U X len cn u)) →
    ∀ (Y : Bool → State) (M : Bool → Memory) (x : BitVec 64),
    (∀ b, Q772.Wrote (Win (aB (s false).sp) 0x40) (mq b) (Y b).mem) → (∀ b, (Y b).os = (U b).os) →
    (∀ b, ValidMmapAddr (Y b).mem x (pageAlignUp len.toNat) ∧
      k (Y b) = execMmapAt (Y b) x (pageAlignUp len.toNat) MMAP_PROT_RW) →
    (∀ b, Q772.Wrote (Win (aB (s false).sp) 0x40) ((Y b).mem.mapZero x (pageAlignUp len.toNat)) (M b)) →
    FinOut4 env p s
      (fun b => mGF (M b) ((U false).regs.read 0) x len (cn b) p.sc c (sizeClassUnits p.sc * 16) (u b) 0#8)
      (fun b => (k (Y b)).os)

end

end Q812AS.VM.VX
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC54
/-!
# q812 `alloc_slot` (Brief T, integration): the mapped group's pure insertion (`StateInv`)

The mapped path of `alloc_group` (`sc < 48`) appends a new group `gMp` over a fresh mapping `base`
of `mp` pages: `lastIdx + 1` slots, all free, `active_idx = ai`, `avail_mask = (2 << ai) - 1`,
`freed_mask` the slots above `ai` (musl: `(2u << (cnt-1)) - 1 - avail_mask`), its `meta` `mA`
(alloc_meta's result, in flight) linked to itself on the empty ring `sc`: `mpS`.

`MPL`: the hypotheses (as TB's `NL` for the nested insertion, `AllocSlot_NP22`). Here:
- `MPL.noBump`: with ring `sc` empty, no group of class `sc` is partially activated (such a group
  has a `freed_mask` bit, so it is on its ring);
- **`gwf_mpG`**, `gwf_mp`: `GroupWf` of the new and the old groups;
- **`stateInv_mp`**: `StateInv (mpS ..)`; `ring_mp_ne`, `ring_mp_sc`, `groups_mp_len`, `find_mp`,
  `find_mp_new`.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2

set_option linter.unusedVariables false

namespace Q812AS.MP

/-- The free-mask of the new group: the slots above `ai` up to `lastIdx`. -/
noncomputable def frM (ai l : Nat) : BitVec 32 :=
  BitVec.ofNat 32 (2 ^ (l + 1) - 1) &&& ~~~BitVec.ofNat 32 (2 ^ (ai + 1) - 1)

/-- The mapped group. -/
noncomputable def gMp (gid : Nat) (mA base : BitVec 64) (sc l ai mp : Nat) : GroupDesc where
  groupId := gid
  metaAddr := mA
  groupAddr := base
  prevMeta := mA
  nextMeta := mA
  availMask := BitVec.ofNat 32 (2 ^ (ai + 1) - 1)
  freedMask := frM ai l
  lastIdx := l
  freeable := true
  sc := sc
  mapPages := mp
  activeIdx := ai
  parentSlot := none
  nestedBytes := 0
  nestingDepth := 0
  slots := List.replicate (l + 1) (SlotStatus.free none)

/-- The state after the mapped insertion (groups, ids and ring `sc` only). -/
noncomputable def mpS (st : MallocngState) (mA base : BitVec 64) (sc l ai mp : Nat) : MallocngState :=
  { st with
    groups := st.groups ++ [gMp st.nextGroupId mA base sc l ai mp]
    nextGroupId := st.nextGroupId + 1
    activeRings := st.activeRings.set sc [st.nextGroupId] }

/-- The hypotheses of the mapped insertion. -/
structure MPL (st : MallocngState) (mA base : BitVec 64) (sc l ai mp : Nat) : Prop where
  hsi : StateInv st
  init : st.initDone = 1
  hsc : sc < 48
  hring : ∀ h : sc < st.activeRings.length, st.activeRings[sc]'h = []
  hcm0 : mA ≠ 0#64
  hcmc : ∃ ma ∈ st.metaAreas, ∃ k < ma.carvedSlots, mA = ma.base + BitVec.ofNat 64 (24 + 40 * k)
  hcmf : mA ∉ st.freeMetaRing
  hcmg : mA ∉ st.groups.map GroupDesc.metaAddr
  hlast : l < 32
  hai : ai ≤ l
  hmp : 0 < mp
  b16 : 65536 ≤ base.toNat
  bal : base.toNat % 4096 = 0
  b48 : base.toNat + mp * 4096 ≤ 2 ^ 48
  hfit : 16 + (l + 1) * groupStride sc l mp ≤ mp * 4096
  hscs : sizeClassStride sc ≤ groupStride sc l mp
  hsmall : (l + 1) * groupStride sc l mp ≤ 0xfffff ∨ l = 0
  hsc0 : sc = 0 → ai = l
  hone : l = 0 → 28 ≤ sc ∨ (sc = 27 ∧ mp = 1)
  hstr : groupStride sc l mp < 2 ^ 31

end Q812AS.MP
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC56
/-!
# q812 `alloc_slot` for `ml2_allocSlotOk_v3`: the mapped insertion with a trimmed group (`StateInvTrim`)

A copy of `AllocSlot_IC54` (namespace `Q812AS.MPT`) in which `MPL.hscs` is weakened to
"the class stride fits, or the new group is trimmed" (`lastIdx = 0`, own mapping, mapping minus the
16-byte header below the class stride), and the conclusions are `GroupWfTrim` / `StateInvTrim`
(bundle `Def_ChachaPolyCt_StateInvTrim`). It shows the published `ml2_allocSlotOk_v3` post's pure
invariant holds on musl's trimmed single-slot path (e.g. class 34, req 12000: `ex34_hscs`).
-/

open ChachaPolyCt Arm64 Mng Q812Fr2

set_option linter.unusedVariables false

namespace Q812AS.MPT

/-- The free-mask of the new group: the slots above `ai` up to `lastIdx`. -/
noncomputable def frM (ai l : Nat) : BitVec 32 :=
  BitVec.ofNat 32 (2 ^ (l + 1) - 1) &&& ~~~BitVec.ofNat 32 (2 ^ (ai + 1) - 1)

/-- The mapped group. -/
noncomputable def gMp (gid : Nat) (mA base : BitVec 64) (sc l ai mp : Nat) : GroupDesc where
  groupId := gid
  metaAddr := mA
  groupAddr := base
  prevMeta := mA
  nextMeta := mA
  availMask := BitVec.ofNat 32 (2 ^ (ai + 1) - 1)
  freedMask := frM ai l
  lastIdx := l
  freeable := true
  sc := sc
  mapPages := mp
  activeIdx := ai
  parentSlot := none
  nestedBytes := 0
  nestingDepth := 0
  slots := List.replicate (l + 1) (SlotStatus.free none)

/-- The state after the mapped insertion (groups, ids and ring `sc` only). -/
noncomputable def mpS (st : MallocngState) (mA base : BitVec 64) (sc l ai mp : Nat) : MallocngState :=
  { st with
    groups := st.groups ++ [gMp st.nextGroupId mA base sc l ai mp]
    nextGroupId := st.nextGroupId + 1
    activeRings := st.activeRings.set sc [st.nextGroupId] }

/-- The hypotheses of the mapped insertion. -/
structure MPL (st : MallocngState) (mA base : BitVec 64) (sc l ai mp : Nat) : Prop where
  hsi : StateInv st
  init : st.initDone = 1
  hsc : sc < 48
  hring : ∀ h : sc < st.activeRings.length, st.activeRings[sc]'h = []
  hcm0 : mA ≠ 0#64
  hcmc : ∃ ma ∈ st.metaAreas, ∃ k < ma.carvedSlots, mA = ma.base + BitVec.ofNat 64 (24 + 40 * k)
  hcmf : mA ∉ st.freeMetaRing
  hcmg : mA ∉ st.groups.map GroupDesc.metaAddr
  hlast : l < 32
  hai : ai ≤ l
  hmp : 0 < mp
  b16 : 65536 ≤ base.toNat
  bal : base.toNat % 4096 = 0
  b48 : base.toNat + mp * 4096 ≤ 2 ^ 48
  hfit : 16 + (l + 1) * groupStride sc l mp ≤ mp * 4096
  hscs : sizeClassStride sc ≤ groupStride sc l mp ∨
    (sc < 48 ∧ l = 0 ∧ 0 < mp ∧ mp * 4096 - 16 < sizeClassStride sc)
  hsmall : (l + 1) * groupStride sc l mp ≤ 0xfffff ∨ l = 0
  hsc0 : sc = 0 → ai = l
  hone : l = 0 → 28 ≤ sc ∨ (sc = 27 ∧ mp = 1)
  hstr : groupStride sc l mp < 2 ^ 31

end Q812AS.MPT
end

section
-- module Solutions.Q851L.Q851.AllocSlot_MF1
/-!
# q851 `alloc_slot` (prover TD): the mapped group's final pure state

The residual `VM.VX.GrpMFin4` (IC53) asks, for the mapped group's final memory `mGF ..`, an output
`w'` with `SIT`, `AvailNotLazy`, `MBody`, `MGrow`, `ClaimOk`, `Ext`, `RegNew`. This file fixes it:
- `mfC`: alloc_meta's output state `w.st` with the counters `alloc_group` updates: the bounce
  byte (`bMem`), `seq` stepped (or reset to 1 with `unmap_seq` zeroed on the wrap), `mmap_counter + 1`,
  `usage_by_class[sc] + cnt`;
- `mfSt`: `mfC` with the new group inserted by `MPT.mpS` (meta `mA`, base `x`, `lastIdx = c - 1`,
  active index `aiN`, `len / 4096` pages); `mfW`: the output (group position `w.st.groups.length`,
  slot `0`);
- `MArith`: the arithmetic of the new group (prover TE's `Q812AS.MA`), a hypothesis here;
- `FinCtx`: `GrpMFin4`'s hypotheses bundled.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VM.VX.MFin

open Q812L2

/-- The active index `alloc_group` stores, as a number. -/
noncomputable def aiN (sc c : Nat) : Nat := (aiV (sizeClassUnits sc * 16) c).toNat

/-- The new `seq` byte. -/
noncomputable def seqN (st : MallocngState) : BitVec 8 := if st.seq = 0xff#8 then 1#8 else st.seq + 1#8

/-- The new `unmap_seq`. -/
noncomputable def useqN (st : MallocngState) : List (BitVec 8) :=
  if st.seq = 0xff#8 then List.replicate 32 0#8 else st.unmapSeq

/-- The new `bounces`. -/
noncomputable def bncN (st : MallocngState) (sc : Nat) : List (BitVec 8) :=
  if acct st sc then st.bounces.set (sc - 7) (bNew (bOf st sc)) else st.bounces

/-- alloc_meta's output with `alloc_group`'s counters updated. -/
noncomputable def mfC (st : MallocngState) (sc c : Nat) : MallocngState :=
  { st with
    bounces := bncN st sc
    seq := seqN st
    unmapSeq := useqN st
    mmapCounter := st.mmapCounter + 1
    usageByClass := st.usageByClass.set sc (st.usageByClass.getD sc 0#64 + BitVec.ofNat 64 c) }

/-- The final pure state: `mfC` with the new group. -/
noncomputable def mfSt (st : MallocngState) (mA x : BitVec 64) (sc c : Nat) (len : BitVec 64) : MallocngState :=
  MPT.mpS (mfC st sc c) mA x sc (c - 1) (aiN sc c) (len.toNat / 4096)

/-- The mapped group's output. -/
noncomputable def mfW (p : MArgs) (w : MOut) (mA x : BitVec 64) (c : Nat) (len : BitVec 64) : MOut :=
  ⟨mfSt w.st mA x p.sc c len, w.rs, w.st.groups.length, 0⟩

/-- The new group. -/
noncomputable abbrev gN (p : MArgs) (w : MOut) (mA x : BitVec 64) (c : Nat) (len : BitVec 64) : GroupDesc :=
  MPT.gMp w.st.nextGroupId mA x p.sc (c - 1) (aiN p.sc c) (len.toNat / 4096)

/-- **Arithmetic of the new group** (prover TE, `Q812AS.MA`). -/
structure MArith (p : MArgs) (X : MallocngState) (c : Nat) (len : BitVec 64) : Prop where
  c1 : 1 ≤ c
  c32 : c ≤ 32
  hai : aiN p.sc c ≤ c - 1
  hmp : 0 < len.toNat / 4096
  mp264 : len.toNat / 4096 ≤ 264
  hlen : len.toNat = len.toNat / 4096 * 4096
  hfit : 16 + (c - 1 + 1) * groupStride p.sc (c - 1) (len.toNat / 4096) ≤ len.toNat / 4096 * 4096
  hscs : sizeClassStride p.sc ≤ groupStride p.sc (c - 1) (len.toNat / 4096) ∨
    (p.sc < 48 ∧ c - 1 = 0 ∧ 0 < len.toNat / 4096 ∧ len.toNat / 4096 * 4096 - 16 < sizeClassStride p.sc)
  hsmall : (c - 1 + 1) * groupStride p.sc (c - 1) (len.toNat / 4096) ≤ 0xfffff ∨ c - 1 = 0
  hsc0 : p.sc = 0 → aiN p.sc c = c - 1
  hone : c - 1 = 0 → 28 ≤ p.sc ∨ (p.sc = 27 ∧ len.toNat / 4096 = 1)
  hstr : groupStride p.sc (c - 1) (len.toNat / 4096) < 2 ^ 31
  hreq : p.req + 4 ≤ groupStride p.sc (c - 1) (len.toNat / 4096)
  h27 : ¬ sizeClassStride p.sc ≤ groupStride p.sc (c - 1) (len.toNat / 4096) → 27 ≤ p.sc

/-- The hypotheses of `GrpMFin4`. -/
structure FinCtx (k : State → State) (env : HeapEnv) (NI : NIT) (Q : VK.QT) (p : MArgs)
    (s : Bool → State) (X : MallocngState) (w : MOut) (U : Bool → State) (c : Nat) (len : BitVec 64)
    (cn : Bool → BitVec 32) (u : Bool → BitVec 64) (mq : Bool → Memory) (Y : Bool → State)
    (M : Bool → Memory) (x : BitVec 64) : Prop where
  H : GrpMH k env NI Q p s X w U
  hL : GLen p X c len
  hq : (X.seq ≠ 0xff#8 ∧ mq = mSq U X p.sc ∧ MF p s U X len cn u) ∨
    (X.seq = 0xff#8 ∧ mq = VW.mSqW U X p.sc ∧ W.MF p s U X len cn u)
  W1 : ∀ b, Q772.Wrote (Win (aB (s false).sp) 0x40) (mq b) (Y b).mem
  hYos : ∀ b, (Y b).os = (U b).os
  hY : ∀ b, ValidMmapAddr (Y b).mem x (pageAlignUp len.toNat) ∧
    k (Y b) = execMmapAt (Y b) x (pageAlignUp len.toNat) MMAP_PROT_RW
  W2 : ∀ b, Q772.Wrote (Win (aB (s false).sp) 0x40) ((Y b).mem.mapZero x (pageAlignUp len.toNat)) (M b)

/-- The final memory. -/
noncomputable abbrev FM (p : MArgs) (U : Bool → State) (c : Nat) (len : BitVec 64) (cn : Bool → BitVec 32)
    (u : Bool → BitVec 64) (M : Bool → Memory) (x : BitVec 64) (b : Bool) : Memory :=
  mGF (M b) ((U false).regs.read 0) x len (cn b) p.sc c (sizeClassUnits p.sc * 16) (u b) 0#8

/-- The memory facts at `mmap`'s entry both seq cases share. -/
structure MFc (p : MArgs) (s U : Bool → State) (X : MallocngState) (len : BitVec 64)
    (cn : Bool → BitVec 32) (u : Bool → BitVec 64) (mq : Bool → Memory) : Prop where
  x0e : ∀ b, (U b).regs.read 0 = (U false).regs.read 0
  hW : ∀ b a, Win (aB (s false).sp) 0x40 a → IsRw (mq b) a
  hph : ∀ b, pageAlignUp len.toNat ≤ (U b).os.physMemAvail
  hpo : (U false).os.physMemAvail = (U true).os.physMemAvail
  hA : ((U false).regs.read 0).toNat + 64 < 2 ^ 64
  dMC : ((U false).regs.read 0).toNat + 40 ≤ mallocCtxAddr.toNat ∨
    mallocCtxAddr.toNat + 0x398 ≤ ((U false).regs.read 0).toNat
  hrA : ∀ b i, i < 40 → IsRw (mq b) ((U false).regs.read 0 + BitVec.ofNat 64 i)
  hcn : ∀ b, U32At (mq b) (mallocCtxAddr + 0x0c#64) (cn b)
  hu : ∀ b, U64At (mq b) (uAd p.sc) (u b)
  hpv : ∀ b, U64At (mq b) ((U false).regs.read 0) 0#64
  hnx : ∀ b, U64At (mq b) ((U false).regs.read 0 + 8#64) 0#64
  hac : ∀ b, U64At (mq b) (aAd p.sc) 0#64

end Q812AS.VM.VX.MFin
end

section
-- module Solutions.Q851L.Q851.AllocSlot_MF10
/-!
# q851 `alloc_slot` (prover TD): the `ctx` words `mGF` stores

- `u32_uniq`, `u64_uniq`: a word's value is determined by its bytes;
- `SepF`: numeric separation of the new `meta`, the new mapping and `ctx`;
- **`f_aA`** (`active[sc] = mA`), **`f_u`** (`usage[sc] = u + c`), **`f_cn`** (`mmap_counter + 1`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VM.VX.MFin

open Q812L2

/-- Numeric separation of the stores' targets. -/
structure SepF (mA x : BitVec 64) (sc : Nat) : Prop where
  sc48 : sc < 48
  m48 : mA.toNat + 40 ≤ 2 ^ 48
  dMC : mA.toNat + 40 ≤ 16847384 ∨ 16847384 + 0x398 ≤ mA.toNat
  x48 : x.toNat + 4096 ≤ 2 ^ 48
  xc : x.toNat + 4096 ≤ 16847384 ∨ 16847384 + 0x3a0 ≤ x.toNat
  mx : mA.toNat + 40 ≤ x.toNat ∨ x.toNat + 4096 ≤ mA.toNat

end Q812AS.VM.VX.MFin
end

section
-- module Solutions.Q851L.Q851.AllocSlot_MF14
/-!
# q851 `alloc_slot` (prover TD): active heads of the final state; `CtxRep` after the final stores

- `fmeta_mf`, `fmeta_mf_new`; **`ahm_mf_sc`** (class `sc`'s head is the new `meta`), **`ahm_mf_ne`**
  (other classes keep alloc_meta's output's heads), both through `clS`;
- **`ctx_fin`**: `CtxRep` after stores into `active[sc]`, `usage[sc]`, `mmap_counter` and the tail
  `[0x350, 0x398)`, given the new values.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VM.VX.MFin

open Q812L2
open Q812CI (clS clG)

/-- The `ctx` bytes no final store touches. -/
noncomputable def CK (sc : Nat) (a : BitVec 64) : Prop :=
  HeapStatic a ∧ ¬ InRange (uAd sc) 8 a ∧ ¬ InRange (aAd sc) 8 a ∧
    ¬ InRange (mallocCtxAddr + 0x0c#64) 4 a ∧ ¬ InRange (mallocCtxAddr + 0x350#64) 0x48 a

end Q812AS.VM.VX.MFin
end

section
-- module Solutions.Q851L.Q851.AllocSlot_MF19
/-!
# q851 `alloc_slot` (prover TD): `GroupRep` of the claimed new group

- `gC`: the new group with slot 0 claimed (`clG nid 0 gN`, `clG_new`);
- `FinCtx.rwN`: the new mapping is read-write at the end;
- **`FinCtx.groupNew`**: `GroupRep (FM ..) (gC ..)`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VM.VX.MFin

open Q812L2
open Q812CI (clS clG)

/-- The new group, slot 0 claimed. -/
noncomputable def gC (p : MArgs) (w : MOut) (mA x : BitVec 64) (c : Nat) (len : BitVec 64) : GroupDesc :=
  { gN p w mA x c len with availMask := (gN p w mA x c len).availMask &&& ~~~(1#32 <<< 0) }

end Q812AS.VM.VX.MFin
end

section
-- module Solutions.Q851L.Q851.AllocSlot_MF22
/-!
# q851 `alloc_slot` (prover TD): the residual `GrpMFin4` from the new group's arithmetic

- **`MArithR`**: the residual left to prover TE: `MArith p X c len` from `GrpMH` and `GLen`;
- **`grpMFin4_of`**: `MArithR k env NI Q → GrpMFin4 k env NI Q`, witness `mfW`;
- **`allocSlot_v3_of_arith`**: `ml2_allocSlotOk_v3` from `MArithR` (via `allocSlot_v3_of`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false

namespace Q812AS.VM.VX.MFin

/-- **Residual (prover TE).** The arithmetic of the new group. -/
noncomputable def MArithR (k : State → State) (env : HeapEnv) (NI : NIT) (Q : VK.QT) : Prop :=
  ∀ p s X w U, GrpMH k env NI Q p s X w U → ∀ c len, GLen p X c len → MArith p X c len

end Q812AS.VM.VX.MFin
end

section
-- module Solutions.Q851L.Q851.AllocSlot_MA2
/-!
# q851 `alloc_slot` (prover TE): `MArith` from the two length shapes

A new mapped group has either
- (`ShA`) `c` slots of the class stride with `len = round_up(size · c + 16, 4096)`, or
- (`ShB`) one slot with `len = round_up(req + 20, 4096)` and `len < size + 16` or `16384 ≤ len`.
`marith_of_sh`: either shape gives `MArith`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812AS.MA

open Q812AS.VM.VX.MFin

/-- Shape A: a full group of `c` class-stride slots. -/
noncomputable def ShA (sc c L : Nat) : Prop :=
  1 ≤ c ∧ c ≤ 32 ∧ sizeClassUnits sc * 16 * c ≤ 0xfffff ∧ (c = 1 → 27 ≤ sc) ∧
    L = (sizeClassUnits sc * 16 * c + 16 + 4095) / 4096 * 4096

/-- Shape B: a trimmed single-slot group. -/
noncomputable def ShB (sc req c L : Nat) : Prop :=
  c = 1 ∧ L = (req + 20 + 4095) / 4096 * 4096 ∧ (L < sizeClassUnits sc * 16 + 16 ∨ 16384 ≤ L)

end Q812AS.MA
end


