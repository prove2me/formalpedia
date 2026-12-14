-- Prove2me | Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2
-- name    : ChachaPolyCt_ML2
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-14T22:08:53.221137+00:00
-- url     : https://prove2.me/theorems/555dfdfb-a4ba-5674-845d-4dab72d10751
-- title:
--   BoringSSL ChaCha20-Poly1305 constant time, heap — the allocator inside a call (level-2 vocabulary)
-- statement:
--   A step of milestone M1 (`ChachaPolyCt.exists_heapOk_v2`) of the BoringSSL ChaCha20-Poly1305 constant-time mission (musl 1.2.5 mallocng). `MInv_v3` (bundle `Def_ChachaPolyCt_MInv_v3`) describes the allocator between calls. Inside
--   `__libc_malloc_impl` and `__libc_free` the internal functions `__malloc_alloc_meta`, `alloc_slot`
--   and `nontrivial_free` run on states that `MInv_v3` does not describe: `meta` slots handed out but
--   not yet part of a group (in flight), a slot claimed but not yet framed, a slot being released. This
--   bundle names those states, in terms of an explicit pure state `st` and reservation list `rs`
--   (public parameters of the internal contracts, so that both runs of a constant-time contract share
--   them), and the clauses the internal contracts' postconditions use.
--
--   - `MBody`: `MInv_v3`'s representation conjuncts for `st`, without `StateInv`, `MExtraInv`,
--     `NoEmptyTrimmed` and the accounting `MAcct`, with the `meta` slots `fl` in flight
--     (`MetaAccounted` counts them; `FlightOk` places them).
--   - `claimSlot`, `ClaimOk`: `alloc_slot`'s result, a slot whose bit is cleared from its group's
--     `avail_mask`, its in-band header not yet written.
--   - `withUserSlot`, `Vacated`: `nontrivial_free`'s argument, a slot whose header is already a free
--     slot's, its bit not yet set in `freed_mask` (upstream's `withDummyUserAlloc`,
--     `VacatedSlotState`).
--   - `MFp`, `MCallPost`: the bytes an internal call may change and its common postcondition.
--   - `MGrow`, `MapGrowth`, `VaRoom`: physical and address-space bookkeeping across a call.
-- source:
--   the driver of the BoringSSL ChaCha20-Poly1305 constant-time mission, driver/script.c (https://github.com/dbenbenn/chacha20-poly1305-boringssl-ct-public/tree/26e61206), linked statically against musl 1.2.5 (mallocng), the allocator's states inside a call (meta slots in flight, a claimed slot, a vacated slot) for its internal contracts (a step of the proof of ChachaPolyCt.exists_heapOk_v2)

import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3

/-!
# The allocator inside a call: level-2 vocabulary (`ML2`)

`MInv_v3` (bundle `Def_ChachaPolyCt_MInv_v3`) describes the allocator between calls. Inside
`__libc_malloc_impl` and `__libc_free` the internal functions `__malloc_alloc_meta`, `alloc_slot`
and `nontrivial_free` run on states that `MInv_v3` does not describe: `meta` slots handed out but
not yet part of a group (in flight), a slot claimed but not yet framed, a slot being released. This
bundle names those states, in terms of an explicit pure state `st` and reservation list `rs`
(public parameters of the internal contracts, so that both runs of a constant-time contract share
them), and the clauses the internal contracts' postconditions use.

- `MBody`: `MInv_v3`'s representation conjuncts for `st`, without `StateInv`, `MExtraInv`,
  `NoEmptyTrimmed` and the accounting `MAcct`, with the `meta` slots `fl` in flight
  (`MetaAccounted` counts them; `FlightOk` places them).
- `claimSlot`, `ClaimOk`: `alloc_slot`'s result, a slot whose bit is cleared from its group's
  `avail_mask`, its in-band header not yet written.
- `withUserSlot`, `Vacated`: `nontrivial_free`'s argument, a slot whose header is already a free
  slot's, its bit not yet set in `freed_mask` (upstream's `withDummyUserAlloc`,
  `VacatedSlotState`).
- `MFp`, `MCallPost`: the bytes an internal call may change and its common postcondition.
- `MGrow`, `MapGrowth`, `VaRoom`: physical and address-space bookkeeping across a call.
-/

namespace ChachaPolyCt

open Arm64 Arm64Ct Mng

/-! ## `meta` slots in flight -/

/-- `a` is a byte of one of the 40-byte `struct meta` slots `fl`. -/
def InFlight (fl : List (BitVec 64)) (a : BitVec 64) : Prop :=
  ∃ m ∈ fl, InRange m 40 a

/-- The `meta` slots `fl` are in flight: distinct carved slots of `st`'s `meta_area` pages, neither
on the free ring nor a group's. -/
def FlightOk (st : MallocngState) (fl : List (BitVec 64)) : Prop :=
  fl.Nodup ∧ ∀ m ∈ fl,
    (∃ ma ∈ st.metaAreas, ∃ k < ma.carvedSlots, m = ma.base + BitVec.ofNat 64 (24 + 40 * k)) ∧
    m ∉ st.freeMetaRing ∧ m ∉ st.groups.map GroupDesc.metaAddr

/-- The representation of `st` in `s` with the `meta` slots `fl` in flight: `MInv_v3`'s
conjuncts other than `StateInv`, `MExtraInv`, `NoEmptyTrimmed` and `MAcct`, with
`MetaAccounted` counting `fl`. -/
def MBody (env : HeapEnv) (L : Live) (st : MallocngState) (rs : List (BitVec 64 × Nat))
    (fl : List (BitVec 64)) (s : State) : Prop :=
  MRep s st ∧ MSep env st rs ∧ MAbs st L ∧ HeapLive env L s ∧ MStart env L st s ∧
  MAnon s st ∧ OthersMapped env s ∧ AvailInReserve st rs ∧ RegionsMapped s st rs ∧
  101 * st.metaAreas.length =
    st.groups.length + st.freeMetaRing.length + st.availMetaCount + fl.length ∧
  FlightOk st fl ∧
  s.mem.read8 (libcAddr + 3#64) = 0#8 ∧ readLe s.mem (libcAddr + 48#64) 8 = 4096

/-! ## Claimed and released slots -/

/-- `st` with bit `idx` of group `gPos`'s `avail_mask` cleared: the slot is claimed. -/
def claimSlot (st : MallocngState) (gPos idx : Nat) : MallocngState :=
  { st with groups := st.groups.modify gPos fun g =>
      { g with availMask := g.availMask &&& ~~~(1#32 <<< idx) } }

/-- `MExtraInv` and `NoEmptyTrimmed`, except that the group `gid` may be empty. The page bound
`mapPages ≤ 264` still covers `gid`: it is fixed when a group is mapped (`size * cnt < 2^20`) and
does not concern class 63. -/
def MExtraExcept (st : MallocngState) (gid : Nat) : Prop :=
  (∀ g ∈ st.groups, g.groupId ≠ gid → GroupEmpty g → g.sc < 48 ∧ 0 < g.mapPages) ∧
  (∀ g₁ ∈ st.groups, ∀ g₂ ∈ st.groups, g₁.groupId ≠ gid → g₂.groupId ≠ gid →
    GroupEmpty g₁ → GroupEmpty g₂ → g₁.sc = g₂.sc → g₁.groupId = g₂.groupId) ∧
  (∀ g ∈ st.groups, g.sc < 48 → g.mapPages ≤ 264) ∧
  (∀ g ∈ st.groups, g.groupId ≠ gid → TrimmedGroup g → ¬ GroupEmpty g)

/-- `alloc_slot(sc, req)` claimed slot `idx` of the group at `gPos` of `st` (as the pure state is
before the claim): a group of class `sc` at the head of its active ring, the slot free with its
`avail_mask` bit set, room for `req` bytes and the 4-byte header; every other group meets
`MExtraInv` and `NoEmptyTrimmed`; and a trimmed single-slot group (always fresh from `mmap`) holds
zero bytes past its 16-byte header. -/
def ClaimOk (sc req : Nat) (st : MallocngState) (gPos idx : Nat) (s : State) : Prop :=
  ∃ g, st.groups[gPos]? = some g ∧ g.sc = sc ∧
    (st.activeRings.getD sc []).head? = some g.groupId ∧
    (∃ h, g.slots[idx]? = some (SlotStatus.free h)) ∧ g.availMask.getLsbD idx = true ∧
    req + 4 ≤ g.stride ∧ MExtraExcept st g.groupId ∧
    (TrimmedGroup g → ∀ i, 16 ≤ i → i < g.mapPages * 4096 →
      s.mem.read8 (g.groupAddr + BitVec.ofNat 64 i) = 0#8)

/-- `st` with slot `idx` of group `gPos` handed out as a user block of `req` bytes at offset
`off`, with a fresh allocation id (upstream's `withDummyUserAlloc`). -/
def withUserSlot (st : MallocngState) (gPos idx req off : Nat) : MallocngState :=
  match st.groups[gPos]? with
  | none => st
  | some g =>
      { st with
        nextAllocId := st.nextAllocId + 1
        groups := st.groups.set gPos
          { g with slots := g.slots.set idx (SlotStatus.userAlloc st.nextAllocId req off) } }

/-- Slot `idx` of group `gPos` of `st` is being released (upstream's `VacatedSlotState`): its
in-band header is a free slot's, and with the slot handed out as some user block the state meets
`StateInv`, `MExtraInv` and `NoEmptyTrimmed` (so neither mask has its bit). -/
def Vacated (st : MallocngState) (gPos idx : Nat) : Prop :=
  ∃ g, st.groups[gPos]? = some g ∧
    (∃ hdr3 : BitVec 8 × BitVec 16, g.slots[idx]? = some (SlotStatus.free (some hdr3))) ∧
    ∃ req off, StateInv (withUserSlot st gPos idx req off) ∧
      MExtraInv (withUserSlot st gPos idx req off) ∧
      NoEmptyTrimmed (withUserSlot st gPos idx req off)

/-! ## Footprint and common postcondition -/

/-- Bytes an internal allocator call entered at `s₀` may change: the allocator's regions of `st`
and `rs` outside the live blocks `L` and the `meta` slots in flight `fl`, the allocator's static
data, memory unmapped at entry outside the image, the stack below the entry `sp` above `lo`, and
`errno`. -/
def MFp (L : Live) (st : MallocngState) (rs : List (BitVec 64 × Nat)) (fl : List (BitVec 64))
    (lo : BitVec 64) (s₀ : State) (a : BitVec 64) : Prop :=
  (InMRegion st rs a ∧ ¬ InLive L a ∧ ¬ InFlight fl a) ∨ HeapStatic a ∨
  (s₀.mem.perm a = none ∧ ¬ InImage a) ∨ stackBelow lo s₀.sp a ∨ InErrno a

/-- The postcondition every internal call shares: an AAPCS64 return, memory unchanged outside
`MFp`, permissions and VM metadata of `others` unchanged, and the operating-system state unchanged
except the program break and the physical budget. -/
def MCallPost (env : HeapEnv) (L : Live) (st : MallocngState) (rs : List (BitVec 64 × Nat))
    (fl : List (BitVec 64)) (lo : BitVec 64) (s₀ s : State) : Prop :=
  AbiReturn s₀ s ∧ MemFrame (MFp L st rs fl lo s₀) s₀ s ∧ PermKept env.others s₀ s ∧
  s.os.brkStart = s₀.os.brkStart ∧ s.os.fs = s₀.os.fs ∧ s.os.trace = s₀.os.trace ∧
  s.os.sigActions = s₀.os.sigActions ∧ s.os.sigAltStack = s₀.os.sigAltStack ∧
  s.os.sigMask = s₀.os.sigMask ∧ s.os.sigPending = s₀.os.sigPending

/-! ## Bookkeeping -/

/-- What an allocating internal call keeps of the accounting, from `st`, `rs` at entry `s₀` to
`st'`, `rs'` at return `s` with the `meta` slots `fl'` in flight: physical memory moves only
between the budget and the allocator's mappings; every byte mapped at the return was mapped at
entry or lies in the allocator's regions; regions only grow; at most one `meta_area` page is
added, and only when every carved `meta` was in use; the allocator is initialized; no allocation
id is used. -/
def MGrow (st st' : MallocngState) (rs rs' : List (BitVec 64 × Nat)) (fl' : List (BitVec 64))
    (s₀ s : State) : Prop :=
  s.physMemAvail + mPhys st' = s₀.physMemAvail + mPhys st ∧
  (∀ a, (s.mem.perm a).isSome → (s₀.mem.perm a).isSome ∨ InMRegion st' rs' a) ∧
  (∀ a, InMRegion st rs a → InMRegion st' rs' a) ∧
  st.metaAreas.length ≤ st'.metaAreas.length ∧
  st'.metaAreas.length ≤ st.metaAreas.length + 1 ∧
  (st.metaAreas.length < st'.metaAreas.length →
    101 * st.metaAreas.length < st'.groups.length + fl'.length) ∧
  st'.initDone = 1 ∧ st'.nextAllocId = st.nextAllocId

/-- The mapped bytes of `m` lie in those of `m₀` and at most `k` more ranges of at most `B` bytes
each. -/
def MapGrowth (m₀ m : Memory) (k B : Nat) : Prop :=
  ∃ ivs : List (BitVec 64 × Nat), ivs.length ≤ k ∧ (∀ iv ∈ ivs, iv.2 ≤ B) ∧
    ∀ a, (m.perm a).isSome → (m₀.perm a).isSome ∨ ∃ iv ∈ ivs, InRange iv.1 iv.2 a

/-- Room for `k` more mappings of at most `B` bytes each: the mapped bytes below `2^48` lie in `I`
intervals of `T` bytes, and `[2^16, 2^48)` less those bytes and `k * B` more still splits into at
most `I + k + 1` gaps with one of `B + 8192` bytes (room for a page-aligned `B`-byte range). -/
def VaRoom (m : Memory) (k B : Nat) : Prop :=
  ∃ I T, MappedWithin m I T ∧ 2 ^ 16 + T + k * B + (I + k + 1) * (B + 8192) ≤ 2 ^ 48

/-- Fewer than `d` `meta` slots are ready (free ring and the current `meta_area` page's uncarved
slots): `d` calls of `alloc_meta` carve a new `meta_area` page. -/
def metaShort (st : MallocngState) (d : Nat) : Bool :=
  decide (st.freeMetaRing.length + st.availMetaCount < d)

/-- The length of the next `meta_area` reservation (`4096 << (metaAllocShift + 1)` bytes). -/
def nextReserveBytes (st : MallocngState) : Nat :=
  4096 * 2 ^ (st.metaAllocShift + 1)

/-- The most `alloc_slot` frames a call `alloc_slot(sc, …)` stacks: a group nested in a slot of a
larger class needs `size * cnt + 16 ≤ 2048`, so only classes below 24 nest, each in a larger one. -/
def slotDepth (sc : Nat) : Nat := 1 + (24 - sc)

/-- Stack bytes below `sp`: `__malloc_alloc_meta` (80-byte frame, then `memcpy`'s 256), `alloc_slot`
(96 bytes per frame), `nontrivial_free` (32 bytes per frame, one per level of nesting). -/
def allocMetaStack : Nat := 336

def allocSlotStack (sc : Nat) : Nat := 336 + 96 * slotDepth sc

def ntFreeStack (sc : Nat) : Nat := 32 + 32 * (48 - sc)

/-! ## Parameters -/

/-- The public parameter of an internal call: the caller's secrets, the live blocks, the pure
state, the reservations, the `meta` slots in flight, the stack's low end, `alloc_slot`'s class and
request, `nontrivial_free`'s group position and slot, and the length bound `B` of a new mapping. -/
structure MArgs where
  sec : Secrets
  L : Live
  st : MallocngState
  rs : List (BitVec 64 × Nat)
  fl : List (BitVec 64)
  stackLo : BitVec 64
  sc : Nat
  req : Nat
  gPos : Nat
  idx : Nat
  B : Nat

/-- The public output of an internal call: the new pure state and reservations, and the claimed
slot (`alloc_slot`). -/
structure MOut where
  st : MallocngState
  rs : List (BitVec 64 × Nat)
  gPos : Nat
  idx : Nat

/-- The precondition every internal call shares: the caller's secret memory lies in live blocks
and `others`, the return address is public, and the stack below `sp` above `stackLo` is in
`others`. -/
def MSecPre (env : HeapEnv) (p : MArgs) (s : State) : Prop :=
  (∀ a, p.sec.mem a → InLive p.L a ∨ env.others a) ∧ ¬ p.sec.regs 30 ∧
  ∀ a, stackBelow p.stackLo s.sp a → env.others a

/-- The secrets after an internal call: the caller's, the caller-saved registers except the
results `pub`, and the stack below the entry `sp`. -/
def mSecOut (p : MArgs) (pub : BitVec 5 → Prop) (s₀ : State) : Secrets :=
  Secrets.afterCall p.sec pub (stackBelow p.stackLo s₀.sp)

/-- `__malloc_alloc_meta` leaves the groups, rings and counters alone. -/
def AllocMetaSame (st st' : MallocngState) : Prop :=
  st'.groups = st.groups ∧ st'.activeRings = st.activeRings ∧
  st'.usageByClass = st.usageByClass ∧ st'.unmapSeq = st.unmapSeq ∧ st'.bounces = st.bounces ∧
  st'.seq = st.seq ∧ st'.mmapCounter = st.mmapCounter ∧ st'.nextGroupId = st.nextGroupId ∧
  st'.nextAllocId = st.nextAllocId

/-- `nontrivial_free` returned `(base, len)`: nothing to unmap (`len = 0`), or the whole mapping
of a group of `st` that `st'` no longer has, holding no live byte, off `others`, the image and
every region of `st'`. Physical memory held moves to that mapping; the `meta_area` pages, the
reservations' extent and the counters that `MGrow` tracks are unchanged. -/
def FreedMap (env : HeapEnv) (L : Live) (st st' : MallocngState) (rs : List (BitVec 64 × Nat))
    (base len : BitVec 64) : Prop :=
  mPhys st = mPhys st' + len.toNat ∧ st'.metaAreas = st.metaAreas ∧
  st'.initDone = st.initDone ∧ st'.nextAllocId = st.nextAllocId ∧
  st'.metaAllocShift = st.metaAllocShift ∧
  (∀ a, InMRegion st rs a → InMRegion st' rs a ∨ InRange base len.toNat a) ∧
  (len = 0#64 ∨
    ∃ g ∈ st.groups, 0 < g.mapPages ∧ base = g.groupAddr ∧
      len.toNat = g.mapPages * 4096 ∧ g.groupId ∉ st'.groups.map GroupDesc.groupId ∧
      ∀ a, InRange base len.toNat a →
        ¬ InLive L a ∧ ¬ env.others a ∧ ¬ InImage a ∧ ¬ InMRegion st' rs a)

end ChachaPolyCt


