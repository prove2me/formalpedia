-- Prove2me | Definitions.hex_9a.hex_61.Def_ChachaPolyCt_StateInvTrim
-- name    : ChachaPolyCt_StateInvTrim
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T10:08:11.672213+00:00
-- url     : https://prove2.me/theorems/9a61f831-7693-57f7-aa9a-ac09a95b14a3
-- title:
--   BoringSSL ChaCha20-Poly1305 constant time, heap — StateInv with trimmed groups exempt from the class stride bound
-- statement:
--   A step of milestone M1 (`ChachaPolyCt.exists_heapOk_v2`) of the BoringSSL ChaCha20-Poly1305 constant-time mission, used by `ChachaPolyCt.ml2_allocSlotOk_v3`.
--
--   - `GroupWfTrim st g` is `Mng.GroupWf st g` (bundle `Def_ChachaPolyCt_MState`) with one clause weakened. In `GroupWf`, a group of a size class (`sc < 48`) whose `avail_mask` or `freed_mask` is nonzero has a stride of at least its class's stride (`sizeClassStride g.sc ≤ g.stride`). In `GroupWfTrim` that clause reads: … at least its class's stride, or the group is a `TrimmedGroup` (bundle `Def_ChachaPolyCt_MInv_v2`: a group of a size class with one slot and its own mapping, whose mapping less the 16-byte group header is smaller than its class's stride). Every other clause is `GroupWf`'s, unchanged.
--   - `StateInvTrim st` is `Mng.StateInv st` with `GroupWfTrim` in place of `GroupWf` for every group; every other clause is unchanged.
--
--   So `StateInv st` implies `StateInvTrim st`. A trimmed group's stride is its mapping less the header (`groupStride`), below its class's stride, so `GroupWf` admits it only with both masks zero. musl 1.2.5 mallocng's `alloc_group` creates such a group with its one slot available, and `alloc_slot` returns the group in that state, before the caller marks the slot taken. `StateInvTrim` describes that state.
-- source:
--   the driver of the BoringSSL ChaCha20-Poly1305 constant-time mission, driver/script.c (https://github.com/dbenbenn/chacha20-poly1305-boringssl-ct-public/tree/26e61206), linked statically against musl 1.2.5 (mallocng), musl mallocng's pure invariant StateInv with trimmed single-slot groups exempt from the class stride bound (a step of the proof of ChachaPolyCt.exists_heapOk_v2)

import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2

/-!
# `StateInv` with trimmed groups exempt from the class stride bound (`StateInvTrim`)

`GroupWfTrim` and `StateInvTrim` are `Mng.GroupWf` and `Mng.StateInv` (bundle
`Def_ChachaPolyCt_MState`) word for word, except one clause of `GroupWf`: a group of a size class
(`sc < 48`) with a nonzero `avail_mask` or `freed_mask` has a stride of at least its class's stride
*or is a `TrimmedGroup`* (bundle `Def_ChachaPolyCt_MInv_v2`).
-/

namespace ChachaPolyCt

open Mng

/-- `Mng.GroupWf`, except that a `TrimmedGroup` with a nonzero mask need not have the stride of
its size class. -/
def GroupWfTrim (st : MallocngState) (g : GroupDesc) : Prop :=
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
    sizeClassStride g.sc ≤ g.stride ∨ TrimmedGroup g) ∧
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

/-- `Mng.StateInv` with `GroupWfTrim` in place of `GroupWf`. -/
def StateInvTrim (st : MallocngState) : Prop :=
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
  (∀ g ∈ st.groups, GroupWfTrim st g) ∧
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

end ChachaPolyCt


