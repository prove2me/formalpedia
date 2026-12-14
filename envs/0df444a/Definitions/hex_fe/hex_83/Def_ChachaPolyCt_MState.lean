-- Prove2me | Definitions.hex_fe.hex_83.Def_ChachaPolyCt_MState
-- name    : ChachaPolyCt_MState
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-14T10:46:11.198739+00:00
-- url     : https://prove2.me/theorems/fe83f42b-2610-54f6-b887-4aecc2fd4855
-- title:
--   BoringSSL ChaCha20-Poly1305 constant time, heap — musl mallocng's pure state
-- statement:
--   Definitions for proving milestone M1 of the BoringSSL ChaCha20-Poly1305 constant-time mission (`ChachaPolyCt.exists_heapOk_v2`) through a concrete representation of the allocator. The driver links the same musl 1.2.5 `libc.a` as upstream arm64-semantics v0.80.0's verified `mallocng` (`VerifiedLibraries/Mallocng`), and this bundle copies upstream's pure model of its state (`Proofs/Pure/{Constants,SizeClass,Enframe,Model}.lean`, Apache 2.0, Google LLC) into the namespace `ChachaPolyCt.Mng`.
--
--   - Constants and tables: the size classes (`sizeClassUnitsList`, `sizeClassStride`), the `size_to_class` computation (`sizeToClass`), the De Bruijn trailing-zero table, the packed `meta` flags word (`packMetaFlags`), and the 4-byte in-band slot header (`ibHeaderBytes`).
--   - `SlotStatus`: a slot is free (with or without known header bytes), a user allocation (request size and offset in 16-byte units), or holds a nested group.
--   - `MetaAreaDesc`, `GroupDesc`: a `meta_area` page, and a live group (`struct meta` address, group address, ring links, `avail_mask`, `freed_mask`, last index, size class, mapped pages, nesting, slot statuses), with its stride and slot addresses (`GroupDesc.stride`, `slotAddr`, `slotEndAddr`, `physBytes`).
--   - `MallocngState`: the global state (`__malloc_context`'s fields, the program break, the free `meta` ring, the `meta_area` pages, the live groups, the active ring per size class); `MallocngState.empty` is the zeroed start.
--   - `GroupWf`, `StateInv`: upstream's well-formedness of a group and its invariant `MallocngStateInv`, except that the conjuncts upstream derives from its own 20 GiB request and 120 GiB physical budget (`mmapCounter < 2^32`, `metaAllocShift ≤ 24`, the 120 GiB sum of mapped bytes, `brkStart + 2^40 ≤ 2^48`) are left out, since this mission's credits are its own (bundle `Def_ChachaPolyCt_MInv`).
--
--   Upstream's budget definitions and ghost allocation tables are not copied.
-- source:
--   the driver of the BoringSSL ChaCha20-Poly1305 constant-time mission, driver/script.c (https://github.com/dbenbenn/chacha20-poly1305-boringssl-ct-public/tree/26e61206), linked statically against musl 1.2.5 (mallocng), musl mallocng's pure state, ported from google-deepmind arm64-semantics v0.80.0, VerifiedLibraries/Mallocng/Proofs/Pure/Model.lean and Proofs/Inv.lean (Apache 2.0) (a step of the proof of ChachaPolyCt.exists_heapOk_v2)

import Definitions.hex_f2.hex_3e.Def_Arm64v080_Pure_Bytes

/-!
# musl 1.2.5 `mallocng` as a pure state (port of upstream arm64-semantics v0.80.0 `Pure/Model.lean`)

The pure state of `mallocng` in the driver ELF (the same `libc.a` as upstream's
`VerifiedLibraries/Mallocng`): the global `__malloc_context`, `meta_area` pages, live groups
(`struct meta` + `struct group`) and the status of each slot. Definitions are copied from upstream
`VerifiedLibraries/Mallocng/Proofs/Pure/{Constants,SizeClass,Enframe,Model}.lean` (Apache 2.0,
Google LLC), unchanged except: namespace `ChachaPolyCt.Mng`, derived instances dropped, upstream's
budget definitions (a 20 GiB request cap, a 120 GiB physical cap) dropped, and in the invariant
`StateInv` the conjuncts that upstream derives from its 120 GiB budget (`mmapCounter < 2^32`,
`metaAllocShift ≤ 24`, the 120 GiB sum, and `brkStart + 2^40 ≤ 2^48`) are dropped.
-/

namespace ChachaPolyCt.Mng

def UNIT : Nat := 16

def IB : Nat := 4

def MMAP_THRESHOLD : Nat := 131052

def NUM_SIZE_CLASSES : Nat := 48

def MMAP_SC : Nat := 63

def META_AREA_PAGE_BYTES : Nat := 4096

def META_AREA_HDR_BYTES : Nat := 24

def META_STRIDE_BYTES : Nat := 40

def META_AREA_NSLOTS : Nat := 101

def META_AREA_TAIL_BYTES : Nat := 32

def MALLOC_CONTEXT_BYTES : Nat := 928

def CTX_OFF_SECRET : Nat := 0x00

def CTX_OFF_INIT_DONE : Nat := 0x08

def CTX_OFF_MMAP_COUNTER : Nat := 0x0c

def CTX_OFF_FREE_META_HEAD : Nat := 0x10

def CTX_OFF_AVAIL_META : Nat := 0x18

def CTX_OFF_AVAIL_META_COUNT : Nat := 0x20

def CTX_OFF_AVAIL_META_AREAS : Nat := 0x28

def CTX_OFF_META_ALLOC_SHIFT : Nat := 0x30

def CTX_OFF_META_AREA_HEAD : Nat := 0x38

def CTX_OFF_META_AREA_TAIL : Nat := 0x40

def CTX_OFF_AVAIL_META_AREA_BRK : Nat := 0x48

def CTX_OFF_ACTIVE : Nat := 0x50

def CTX_OFF_USAGE_BY_CLASS : Nat := 0x1d0

def CTX_OFF_UNMAP_SEQ : Nat := 0x350

def CTX_OFF_BOUNCES : Nat := 0x370

def CTX_OFF_SEQ : Nat := 0x390

def CTX_OFF_BRK : Nat := 0x398

def META_OFF_PREV : Nat := 0x00

def META_OFF_NEXT : Nat := 0x08

def META_OFF_MEM : Nat := 0x10

def META_OFF_AVAIL_MASK : Nat := 0x18

def META_OFF_FREED_MASK : Nat := 0x1c

def META_OFF_FLAGS : Nat := 0x20

def sizeClassUnitsList : List Nat :=
  [ 1, 2, 3, 4, 5, 6, 7, 8,
    9, 10, 12, 15, 18, 20, 25, 31,
    36, 42, 50, 63, 72, 84, 102, 127,
    146, 170, 204, 255, 292, 340, 409, 511,
    584, 682, 818, 1023, 1169, 1364, 1637, 2047,
    2340, 2730, 3276, 4095, 4680, 5460, 6552, 8191 ]

def debruijn32Bytes : List (BitVec 8) :=
  [ 0x00#8, 0x01#8, 0x17#8, 0x02#8, 0x1d#8, 0x18#8, 0x13#8, 0x03#8,
    0x1e#8, 0x1b#8, 0x19#8, 0x0b#8, 0x14#8, 0x08#8, 0x04#8, 0x0d#8,
    0x1f#8, 0x16#8, 0x1c#8, 0x12#8, 0x1a#8, 0x0a#8, 0x07#8, 0x0c#8,
    0x15#8, 0x11#8, 0x09#8, 0x06#8, 0x10#8, 0x05#8, 0x0f#8, 0x0e#8 ]

def medCntTabBytes : List (BitVec 8) :=
  [ 0x1c#8, 0x18#8, 0x14#8, 0x20#8 ]

def smallCntTabBytes : List (BitVec 8) :=
  [ 0x1e#8, 0x1e#8, 0x1e#8,
    0x1f#8, 0x0f#8, 0x0f#8,
    0x14#8, 0x0a#8, 0x0a#8,
    0x1f#8, 0x0f#8, 0x07#8,
    0x19#8, 0x0c#8, 0x06#8,
    0x15#8, 0x0a#8, 0x05#8,
    0x12#8, 0x08#8, 0x04#8,
    0x1f#8, 0x0f#8, 0x07#8,
    0x1c#8, 0x0e#8, 0x06#8 ]

def sizeClassUnits (sc : Nat) : Nat :=
  sizeClassUnitsList.getD sc 0

def sizeClassStride (sc : Nat) : Nat :=
  sizeClassUnits sc * UNIT

def packMetaFlags (lastIdx : Nat) (freeable : Bool) (sc : Nat) (mapPages : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (lastIdx % 32) |||
  (if freeable then 0x20#64 else 0#64) |||
  (BitVec.ofNat 64 (sc % 64) <<< 6) |||
  (BitVec.ofNat 64 mapPages <<< 12)

def sizeClassBitSmear (w1 : BitVec 32) : BitVec 32 :=
  let w0 := (w1 >>> 2) ||| (w1 >>> 1)
  let w0 := w0 ||| (w0 >>> 2)
  let w0 := w0 ||| (w0 >>> 4)
  w0 ||| (w0 >>> 8)

def sizeClassBitSmearP2 (w1 : BitVec 32) : BitVec 32 :=
  let w0 := sizeClassBitSmear w1
  (w0 + 1#32) &&& (~~~w0)

def sizeClassDebruijnIdx (w1 : BitVec 32) : Nat :=
  ((sizeClassBitSmearP2 w1 * 0x076be629#32) >>> 27).toNat

def sizeToClassFromQ (q : Nat) : Nat :=
  if q ≤ 9 then
    q
  else
    let uNeed := q + 1
    let w1 : BitVec 32 := BitVec.ofNat 32 uNeed
    let idx := sizeClassDebruijnIdx w1
    let k := (debruijn32Bytes.getD idx 0#8).toNat
    let base := (k - 1) * 4
    let cur := if sizeClassUnits (base + 1) < uNeed then base + 2 else base
    if sizeClassUnits cur < uNeed then cur + 1 else cur

def sizeToClass (n : Nat) : Nat :=
  sizeToClassFromQ ((n + 3) / 16)

private def log2Bucket (u : Nat) : Nat :=
  if u < 16 then 3
  else if u < 32 then 4
  else if u < 64 then 5
  else if u < 128 then 6
  else if u < 256 then 7
  else if u < 512 then 8
  else if u < 1024 then 9
  else if u < 2048 then 10
  else if u < 4096 then 11
  else 12

private def bucketTableOk (i : Fin 10) : Bool :=
  let k := i.val + 3
  let mask := BitVec.ofNat 32 (2 ^ k - 1)
  let p2 := (mask + 1#32) &&& (~~~mask)
  let idx := ((p2 * 0x076be629#32) >>> 27).toNat
  let kOut := (debruijn32Bytes.getD idx 0#8).toNat
  let base := (k - 1) * 4
  (p2 == (1#32 <<< k)) &&
  decide (idx < 32) &&
  (kOut == k) &&
  decide (base + 3 < 48) &&
  decide (sizeClassUnits base ≤ sizeClassUnits (base + 1)) &&
  decide (sizeClassUnits (base + 1) ≤ sizeClassUnits (base + 2)) &&
  decide (sizeClassUnits (base + 2) ≤ sizeClassUnits (base + 3)) &&
  (sizeClassUnits (base + 3) == 2 ^ (k + 1) - 1)

def ctz32DebruijnIdx (mask : BitVec 32) : Nat :=
  ((((0#32 - mask) &&& mask) * 0x076be629#32) >>> 27).toNat

def ctz32Pure (mask : BitVec 32) : Nat :=
  (debruijn32Bytes.getD (ctz32DebruijnIdx mask) 0#8).toNat

def ibHdrTag5 (remSlack : Nat) : Nat :=
  if remSlack == 0 then 0
  else if remSlack ≤ 4 then remSlack
  else 5

def ibHdrByte (idx remSlack : Nat) : BitVec 8 :=
  BitVec.ofNat 8 ((idx % 32) ||| (ibHdrTag5 remSlack <<< 5))

def ibHeaderBytes (idx remSlack offset16 : Nat) : List (BitVec 8) :=
  [0#8, ibHdrByte idx remSlack] ++ Arm64.leBytes16 (BitVec.ofNat 16 offset16)

def groupStride (sc lastIdx mapPages : Nat) : Nat :=
  if sc < 48 then
    if lastIdx == 0 && 0 < mapPages then mapPages * 4096 - 16
    else sizeClassStride sc
  else
    mapPages * 4096 - 16

inductive SlotStatus where
  | free (hdr3 : Option (BitVec 8 × BitVec 16))
  | userAlloc (allocId : Nat) (reqSize : Nat) (offUnits : Nat)
  | nestedGroup (childGroupId : Nat) (parentReq : Nat) (offUnits : Nat)

structure MetaAreaDesc where
  base : BitVec 64
  next : BitVec 64
  carvedSlots : Nat
  fromMmap : Bool
  vgTag : Nat := 0

structure GroupDesc where
  groupId : Nat
  metaAddr : BitVec 64
  groupAddr : BitVec 64
  prevMeta : BitVec 64
  nextMeta : BitVec 64
  availMask : BitVec 32
  freedMask : BitVec 32
  lastIdx : Nat
  freeable : Bool
  sc : Nat
  mapPages : Nat
  activeIdx : Nat
  parentSlot : Option (Nat × Nat)
  nestedBytes : Nat
  nestingDepth : Nat
  slots : List SlotStatus

def GroupDesc.stride (g : GroupDesc) : Nat :=
  groupStride g.sc g.lastIdx g.mapPages

def GroupDesc.slotAddr (g : GroupDesc) (idx : Nat) : BitVec 64 :=
  g.groupAddr + BitVec.ofNat 64 (16 + idx * g.stride)

def GroupDesc.slotEndAddr (g : GroupDesc) (idx : Nat) : BitVec 64 :=
  g.groupAddr + BitVec.ofNat 64 (12 + (idx + 1) * g.stride)

def GroupDesc.physBytes (g : GroupDesc) : Nat :=
  g.mapPages * 4096

def ringPrev (addrs : List (BitVec 64)) (i : Nat) : BitVec 64 :=
  if addrs.isEmpty then 0#64
  else addrs.getD ((i + addrs.length - 1) % addrs.length) 0#64

def ringNext (addrs : List (BitVec 64)) (i : Nat) : BitVec 64 :=
  if addrs.isEmpty then 0#64
  else addrs.getD ((i + 1) % addrs.length) 0#64

structure MallocngState where
  secret : BitVec 64
  initDone : Nat
  mmapCounter : Nat
  availMeta : BitVec 64
  availMetaCount : Nat
  availMetaAreas : Nat
  metaAllocShift : Nat
  metaAreaHead : BitVec 64
  metaAreaTail : BitVec 64
  availMetaAreaBrk : BitVec 64
  usageByClass : List (BitVec 64)
  unmapSeq : List (BitVec 8)
  bounces : List (BitVec 8)
  seq : BitVec 8
  ctxBrk : BitVec 64
  brkCur : BitVec 64
  brkStart : BitVec 64
  nextGroupId : Nat
  nextAllocId : Nat
  freeMetaRing : List (BitVec 64)
  metaAreas : List MetaAreaDesc
  groups : List GroupDesc
  activeRings : List (List Nat)

def MallocngState.empty (brk0 : BitVec 64) : MallocngState where
  secret := 0#64
  initDone := 0
  mmapCounter := 0
  availMeta := 0#64
  availMetaCount := 0
  availMetaAreas := 0
  metaAllocShift := 0
  metaAreaHead := 0#64
  metaAreaTail := 0#64
  availMetaAreaBrk := 0#64
  usageByClass := List.replicate 48 0#64
  unmapSeq := List.replicate 32 0#8
  bounces := List.replicate 32 0#8
  seq := 0#8
  ctxBrk := 0#64
  brkCur := brk0
  brkStart := brk0
  nextGroupId := 0
  nextAllocId := 0
  freeMetaRing := []
  metaAreas := []
  groups := []
  activeRings := List.replicate 48 []

def userAllocIds (g : GroupDesc) : List Nat :=
  g.slots.filterMap fun sl =>
    match sl with
    | .userAlloc aid _ _ => some aid
    | _ => none

def PURE_MMAP_MIN_ADDR : Nat := 65536

def PURE_USER_VA_LIMIT : Nat := 2 ^ 48

def GroupWf (st : MallocngState) (g : GroupDesc) : Prop :=
  g.groupId < st.nextGroupId ∧
  g.metaAddr ≠ 0#64 ∧
  (∃ ma ∈ st.metaAreas, ∃ k < ma.carvedSlots,
    g.metaAddr = ma.base + BitVec.ofNat 64 (24 + 40 * k)) ∧
  g.groupAddr ≠ 0#64 ∧
  g.groupAddr.toNat % 16 = 0 ∧
  g.lastIdx < 32 ∧
  g.activeIdx ≤ g.lastIdx ∧
  g.freeable = true ∧
  (g.sc < 48 ∨ g.sc = MMAP_SC) ∧
  (g.sc = MMAP_SC → g.lastIdx = 0 ∧ 0 < g.mapPages ∧ g.parentSlot = none) ∧
  (g.parentSlot = none ↔ 0 < g.mapPages) ∧
  (0 < g.mapPages →
    g.nestedBytes = 0 ∧
    PURE_MMAP_MIN_ADDR ≤ g.groupAddr.toNat ∧
    g.groupAddr.toNat % 4096 = 0 ∧
    16 + (g.lastIdx + 1) * g.stride ≤ g.mapPages * 4096 ∧
    g.groupAddr.toNat + g.mapPages * 4096 ≤ PURE_USER_VA_LIMIT) ∧
  (g.mapPages = 0 →
    (g.lastIdx + 1) * g.stride ≤ 0xfffff ∧
    12 + (g.lastIdx + 1) * g.stride ≤ g.nestedBytes ∧
    g.groupAddr.toNat + g.nestedBytes < PURE_USER_VA_LIMIT) ∧
  (g.sc < 48 → (g.availMask ≠ 0#32 ∨ g.freedMask ≠ 0#32) →
    sizeClassStride g.sc ≤ g.stride) ∧
  ((g.lastIdx + 1) * g.stride ≤ 0xfffff ∨ g.lastIdx = 0) ∧
  ((g.sc < 48 → g.nestingDepth + g.sc ≤ 47) ∧ g.nestingDepth ≤ 48) ∧
  g.slots.length = g.lastIdx + 1 ∧
  -- Mask / slot status agreement:
  (g.availMask &&& g.freedMask) = 0#32 ∧
  (g.availMask.toNat < 2 ^ (g.activeIdx + 1)) ∧
  (g.availMask.toNat < 2 ^ (g.lastIdx + 1)) ∧
  (g.freedMask.toNat < 2 ^ (g.lastIdx + 1)) ∧
  (∀ idx : Nat, g.activeIdx < idx → idx ≤ g.lastIdx → g.freedMask.getLsbD idx = true) ∧
  (g.sc < 48 → g.activeIdx < g.lastIdx →
    ∀ g2 ∈ st.groups, g2.sc = g.sc → g2.activeIdx < g2.lastIdx → g2.groupId = g.groupId) ∧
  (∀ idx : Nat, (hidx : idx < g.slots.length) →
    let bitSet := ((g.availMask ||| g.freedMask).getLsbD idx) || decide (g.activeIdx < idx)
    match g.slots[idx]'hidx with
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
          preq = cg.nestedBytes)

def StateInv (st : MallocngState) : Prop :=
  st.initDone ≤ 1 ∧
  st.availMetaCount ≤ META_AREA_NSLOTS ∧
  st.usageByClass.length = 48 ∧
  st.unmapSeq.length = 32 ∧
  st.bounces.length = 32 ∧
  st.activeRings.length = 48 ∧
  (st.initDone = 0 →
    st.freeMetaRing = [] ∧
    st.availMetaCount = 0 ∧
    st.availMetaAreas = 0 ∧
    st.metaAllocShift = 0 ∧
    st.metaAreas = [] ∧
    st.groups = [] ∧
    st.activeRings = List.replicate 48 []) ∧
  (0 < st.availMetaCount →
    st.availMeta ≠ 0#64 ∧
    st.availMeta.toNat % 8 = 0 ∧
    (st.availMeta.toNat % 4096) ≥ 24 ∧
    (st.availMeta.toNat % 4096) + 40 * st.availMetaCount ≤ 4096 ∧
    ∃ ma ∈ st.metaAreas,
      ma.base = BitVec.ofNat 64 (st.availMeta.toNat - (st.availMeta.toNat % 4096)) ∧
      24 + 40 * ma.carvedSlots = st.availMeta.toNat % 4096 ∧
      ma.carvedSlots + st.availMetaCount = META_AREA_NSLOTS) ∧
  (0 < st.availMetaAreas →
    st.availMetaAreaBrk.toNat % 4096 = 0 ∧
    PURE_MMAP_MIN_ADDR ≤ st.availMetaAreaBrk.toNat ∧
    st.availMetaAreaBrk.toNat + 4096 * st.availMetaAreas ≤ PURE_USER_VA_LIMIT) ∧
  PURE_MMAP_MIN_ADDR ≤ st.brkStart.toNat ∧
  st.brkStart.toNat ≤ st.brkCur.toNat ∧
  st.brkCur.toNat ≤ st.brkStart.toNat + 8192 + 4096 * st.metaAreas.length ∧
  (st.ctxBrk = 0#64 →
    st.metaAreas = [] ∧ st.availMetaAreas = 0 ∧ st.brkCur = st.brkStart) ∧
  (st.ctxBrk ≠ 0#64 ∧ st.ctxBrk ≠ -1#64 →
    st.ctxBrk = st.brkCur ∧ st.ctxBrk.toNat % 4096 = 0) ∧
  (st.metaAreas = [] ↔ st.metaAreaTail = 0#64) ∧
  (∀ ma, st.metaAreas.getLast? = some ma →
    ma.base = st.metaAreaTail ∧ ma.next = 0#64) ∧
  (st.metaAreas.map MetaAreaDesc.base).Nodup ∧
  (∀ ma ∈ st.metaAreas,
    ma.base ≠ 0#64 ∧
    ma.base.toNat % 4096 = 0 ∧
    PURE_MMAP_MIN_ADDR ≤ ma.base.toNat ∧
    ma.base.toNat + 4096 ≤ PURE_USER_VA_LIMIT ∧
    ma.carvedSlots ≤ META_AREA_NSLOTS) ∧
  st.freeMetaRing.Nodup ∧
  (∀ m ∈ st.freeMetaRing,
    m ≠ 0#64 ∧
    ∃ ma ∈ st.metaAreas, ∃ k < ma.carvedSlots,
      m = ma.base + BitVec.ofNat 64 (24 + 40 * k)) ∧
  (st.groups.map GroupDesc.groupId).Nodup ∧
  (st.groups.map GroupDesc.metaAddr).Nodup ∧
  (∀ m ∈ st.freeMetaRing, m ∉ st.groups.map GroupDesc.metaAddr) ∧
  (∀ g ∈ st.groups, GroupWf st g) ∧
  (∀ g ∈ st.groups, ∀ pid pidx, g.parentSlot = some (pid, pidx) →
    ∃ pg ∈ st.groups, pg.groupId = pid ∧
      ∃ (h : pidx < pg.slots.length) (preq off : Nat),
        pg.slots[pidx]'h = .nestedGroup g.groupId preq off) ∧
  -- Active rings invariant (`sc < 48`), including non-head `availMask = 0#32`:
  (∀ (sc : Nat) (hsc : sc < st.activeRings.length),
    let ring := st.activeRings[sc]'hsc
    ring.Nodup ∧
    (∀ gid ∈ ring, ∃ g ∈ st.groups, g.groupId = gid ∧ g.sc = sc) ∧
    (∀ gid ∈ ring.drop 1, ∀ g ∈ st.groups, g.groupId = gid →
      g.availMask = 0#32 ∧ g.freedMask ≠ 0#32) ∧
    (∀ (i : Nat) (hi : i < ring.length), ∀ g ∈ st.groups, g.groupId = ring[i]'hi →
      let ringAddrs := ring.map fun gid =>
        match st.groups.find? (fun x => x.groupId == gid) with
        | some x => x.metaAddr
        | none => 0#64
      g.prevMeta = ringPrev ringAddrs i ∧ g.nextMeta = ringNext ringAddrs i)) ∧
  ((st.groups.flatMap userAllocIds).Nodup ∧
    ∀ g ∈ st.groups,
      (g.sc ≥ 48 ∨ ∀ (hsc : g.sc < st.activeRings.length), g.groupId ∉ st.activeRings[g.sc]'hsc) →
        g.prevMeta = 0#64 ∧ g.nextMeta = 0#64 ∧
        (g.sc < 48 → g.availMask = 0#32 ∧ g.freedMask = 0#32)) ∧
  ((0 < st.metaAllocShift →
      (2 ^ (st.metaAllocShift + 1) - 2 - 2 * st.metaAllocShift) ≤
        (st.metaAreas.filter MetaAreaDesc.fromMmap).length + st.availMetaAreas) ∧
    (∀ g ∈ st.groups, g.sc = 0 → g.activeIdx = g.lastIdx) ∧
    (∀ g ∈ st.groups, g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages →
      (28 ≤ g.sc ∨ (g.sc = 27 ∧ g.mapPages = 1))) ∧
    (∀ g ∈ st.groups, g.sc < 48 → g.stride < 2 ^ 31))

end ChachaPolyCt.Mng


