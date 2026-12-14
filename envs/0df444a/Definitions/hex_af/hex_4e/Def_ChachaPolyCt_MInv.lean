-- Prove2me | Definitions.hex_af.hex_4e.Def_ChachaPolyCt_MInv
-- name    : ChachaPolyCt_MInv
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-14T10:46:27.067007+00:00
-- url     : https://prove2.me/theorems/af4e11d3-ff0f-525d-a5ac-bbdd477582f1
-- title:
--   BoringSSL ChaCha20-Poly1305 constant time, heap — a concrete representation of the allocator (MInv)
-- statement:
--   A representation `Inv` for the allocator contracts `HeapOk_v2` of milestone M1 (`ChachaPolyCt.exists_heapOk_v2`). `MInv env L R b n t s` holds when there are a pure state `st` (bundle `Def_ChachaPolyCt_MState`) and a list `rs` of `meta_area` reservations (base, pages) such that:
--
--   - `StateInv st` (upstream's invariant without its budget conjuncts) and `MExtraInv st`: an empty group (every slot free) is a slotted group with its own mapping, there is at most one per size class, and a slotted group maps at most 264 pages.
--   - `MRep s st`: the bytes of `st` in memory, byte by byte as upstream's separation-logic representation (`Inv.lean`: `mallocCtxSep`, `metaAreaSep`, `freeMetaNodeSep`, `groupSep`, `slotSep`) lays them out, every named byte mapped read-write: `__malloc_context` (`CtxRep`, with `__malloc_lock` and `__malloc_replaced` zero), each `meta_area` page (`MetaAreaRep`), each free `meta` (`FreeMetaRep`), each group's `struct meta`, header, slot headers and suffixes and end canary, with a group's own mapping wholly read-write (`GroupRep`, `SlotRep`); the uncarved pages of the current reservation are `PROT_NONE`; the program break and its start equal `st`'s.
--   - `MSep env st rs`: the allocator's regions (group mappings, `meta_area` pages, reservations, the break area from the page boundary at or above `brkStart` up to `brkCur`) lie in `[2^16, 2^48)`, off `env.others` and the image, and do not overlap; every `meta_area` page lies in a reservation or the break area; the `k`-th reservation has `2^(k+1)` pages and there are `metaAllocShift` of them.
--   - `MAbs st L`: `L` is a permutation of `st`'s user blocks (pointer `slot + 16 * off`, request).
--   - `HeapLive env L s`.
--   - `MStart`: while `initDone = 0`, `L` is empty, `HeapEnvOk_v2 env s` holds and the `auxv` vector and `AT_RANDOM` seed are as `HeapInit` asks.
--   - `MAcct`: there are high-water marks `Bh ≥ b + Σ mallocPhysCost`, `Nh ≥ n + Σ mapCountCost` and `Th ≥ t + Σ mapByteCost` (sums over `L`) with `Bh + heapInitReserve + vaReserveBytes Nh ≤ physMemAvail + mPhys st` (`mPhys`: the allocator's `meta_area` pages and group mappings); every mapped byte below `2^48` lies in one of at most `I0` intervals of total length at most `T0`, or in an allocator region, with `HeapVaFits R Nh Th I0 T0`; and `101 * (number of meta_area pages - 1) ≤ 24 * Nh + 48`.
--   - musl's `libc.need_locks` is 0 and `libc.page_size` is 4096.
-- source:
--   the driver of the BoringSSL ChaCha20-Poly1305 constant-time mission, driver/script.c (https://github.com/dbenbenn/chacha20-poly1305-boringssl-ct-public/tree/26e61206), linked statically against musl 1.2.5 (mallocng), a concrete representation of the allocator's state, with the byte layout of google-deepmind arm64-semantics v0.80.0, VerifiedLibraries/Mallocng/Proofs/Pure/Model.lean and Proofs/Inv.lean (Apache 2.0) (a step of the proof of ChachaPolyCt.exists_heapOk_v2)

import Definitions.hex_fe.hex_83.Def_ChachaPolyCt_MState
import Definitions.hex_11.hex_1a.Def_ChachaPolyCt_Heap_v2
import Definitions.hex_ca.hex_c2.Def_ChachaPolyCt_HeapReach

/-!
# A concrete representation of the allocator's state (`MInv`)

`MInv env L R b n t s` is a representation `Inv` for `HeapOk_v2` (bundle
`Def_ChachaPolyCt_Heap_v2`): in state `s` some pure `mallocng` state `st` (bundle
`Def_ChachaPolyCt_MState`, upstream's `MallocngState`) satisfies upstream's invariant
(`Mng.StateInv`, without upstream's budget conjuncts) and a few more (`MExtraInv`), its bytes are
laid out in memory as upstream's separation-logic representation (`Inv.lean`: `mallocCtxSep`,
`metaAreaSep`, `freeMetaNodeSep`, `groupSep`, `slotSep`) lays them out, written byte by byte
(`MRep`), its user blocks are the live blocks `L` (`MAbs`), its regions lie off `others` and the
image (`MSep`), and the credits `b n t` are backed by physical memory and address space
(`MAcct`).
-/

namespace ChachaPolyCt

open Arm64 Mng

/-! ## Bytes -/

/-- The bytes `bs` at `a`, each mapped read-write. -/
def BytesAt (m : Memory) (a : BitVec 64) (bs : List (BitVec 8)) : Prop :=
  ∀ i (h : i < bs.length),
    IsRw m (a + BitVec.ofNat 64 i) ∧ m.read8 (a + BitVec.ofNat 64 i) = bs[i]

/-- The `n` bytes from `a` are mapped read-write. -/
def RwAt (m : Memory) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i, i < n → IsRw m (a + BitVec.ofNat 64 i)

/-- A little-endian 64-bit word at `a`. -/
def U64At (m : Memory) (a v : BitVec 64) : Prop := BytesAt m a (leBytes64 v)

/-- A little-endian 32-bit word at `a`. -/
def U32At (m : Memory) (a : BitVec 64) (v : BitVec 32) : Prop := BytesAt m a (leBytes32 v)

/-! ## The representation of a pure state in memory -/

/-- The `meta` address of the head of `st.activeRings[sc]` (`0` if empty), upstream's
`activeHeadMetaAddr`. -/
def activeHeadMeta (st : MallocngState) (sc : Nat) : BitVec 64 :=
  match (st.activeRings.getD sc []).head? with
  | none => 0#64
  | some gid =>
      match st.groups.find? (fun g => g.groupId == gid) with
      | some g => g.metaAddr
      | none => 0#64

/-- `__malloc_context` at `mallocCtxAddr` holds `st` (upstream's `mallocCtxSep`), and
`__malloc_lock` and `__malloc_replaced` are zero. -/
def CtxRep (m : Memory) (st : MallocngState) : Prop :=
  let c := mallocCtxAddr
  U64At m c st.secret ∧
  U32At m (c + 0x08#64) (BitVec.ofNat 32 st.initDone) ∧
  U32At m (c + 0x0c#64) (BitVec.ofNat 32 st.mmapCounter) ∧
  U64At m (c + 0x10#64) (st.freeMetaRing.headD 0#64) ∧
  U64At m (c + 0x18#64) st.availMeta ∧
  U64At m (c + 0x20#64) (BitVec.ofNat 64 st.availMetaCount) ∧
  U64At m (c + 0x28#64) (BitVec.ofNat 64 st.availMetaAreas) ∧
  U64At m (c + 0x30#64) (BitVec.ofNat 64 st.metaAllocShift) ∧
  U64At m (c + 0x38#64) st.metaAreaHead ∧
  U64At m (c + 0x40#64) st.metaAreaTail ∧
  U64At m (c + 0x48#64) st.availMetaAreaBrk ∧
  (∀ sc, sc < 48 → U64At m (c + BitVec.ofNat 64 (0x50 + 8 * sc)) (activeHeadMeta st sc)) ∧
  (∀ sc, sc < 48 → U64At m (c + BitVec.ofNat 64 (0x1d0 + 8 * sc)) (st.usageByClass.getD sc 0#64)) ∧
  (∀ i, i < 32 → BytesAt m (c + BitVec.ofNat 64 (0x350 + i)) [st.unmapSeq.getD i 0#8]) ∧
  (∀ i, i < 32 → BytesAt m (c + BitVec.ofNat 64 (0x370 + i)) [st.bounces.getD i 0#8]) ∧
  BytesAt m (c + 0x390#64) [st.seq] ∧
  BytesAt m (c + 0x391#64) (List.replicate 7 0#8) ∧
  U64At m (c + 0x398#64) st.ctxBrk ∧
  U32At m mallocLockAddr 0#32 ∧ U32At m mallocReplacedAddr 0#32

/-- A `meta_area` page (upstream's `metaAreaSep`): read-write, its `check` word the secret, its
`next` link (when nonzero) and `nslots = 101`. -/
def MetaAreaRep (m : Memory) (secret : BitVec 64) (ma : MetaAreaDesc) : Prop :=
  RwAt m ma.base 4096 ∧ U64At m ma.base secret ∧
  (ma.next ≠ 0#64 → U64At m (ma.base + 8#64) ma.next) ∧
  U32At m (ma.base + 16#64) 101#32

/-- The free `meta` at index `i` of the free ring (upstream's `freeMetaNodeSep`). -/
def FreeMetaRep (m : Memory) (ring : List (BitVec 64)) (i : Nat) (a : BitVec 64) : Prop :=
  U64At m a (ringPrev ring i) ∧ U64At m (a + 8#64) (ringNext ring i)

/-- The in-band suffix of an active slot: the `remSlack` bytes from `pEnd` up to the slot's end
`slotEnd` (upstream's `activeSlotSuffixSep`). -/
def SlotSuffixRep (m : Memory) (pEnd slotEnd : BitVec 64) (remSlack : Nat) : Prop :=
  if remSlack = 0 then True
  else if remSlack ≤ 4 then BytesAt m pEnd [0#8]
  else if remSlack = 5 then BytesAt m (slotEnd - 5#64) ([0#8] ++ leBytes32 5#32)
  else BytesAt m pEnd [0#8] ∧
    BytesAt m (slotEnd - 5#64) ([0#8] ++ leBytes32 (BitVec.ofNat 32 remSlack))

/-- The in-band prefix of an active slot whose 4-byte header before `p = slot + 16 * off` is
`hdr` (upstream's `activeSlotPrefixSep` and `nestedSlotPrefixSep`). -/
def SlotPrefixRep (m : Memory) (slot : BitVec 64) (off : Nat) (hdr : List (BitVec 8)) : Prop :=
  if off = 0 then BytesAt m (slot - 4#64) hdr
  else BytesAt m (slot - 4#64) ([0#8, 0xe0#8] ++ leBytes16 (BitVec.ofNat 16 off)) ∧
    BytesAt m (slot + BitVec.ofNat 64 (16 * off) - 4#64) hdr

/-- Slot `idx` of group `g` in memory (upstream's `slotSep`). -/
def SlotRep (m : Memory) (g : GroupDesc) (sl : SlotStatus) (idx : Nat) : Prop :=
  let slot := g.slotAddr idx
  let slotEnd := g.slotEndAddr idx
  let baseOff := idx * (g.stride / 16)
  match sl with
  | .free (some (b3, off16)) => BytesAt m (slot - 4#64) ([0#8, b3] ++ leBytes16 off16)
  | .free none => BytesAt m (slot - 4#64) [0#8]
  | .userAlloc _ req off =>
      let remSlack := (g.stride - 4) - (16 * off + req)
      SlotPrefixRep m slot off (ibHeaderBytes idx remSlack (baseOff + off)) ∧
      SlotSuffixRep m (slot + BitVec.ofNat 64 (16 * off + req)) slotEnd remSlack
  | .nestedGroup _ preq off =>
      let remSlack := (g.stride - 4) - (16 * off + preq)
      SlotPrefixRep m slot off
        ([0#8, BitVec.ofNat 8 (idx % 32) ||| 0xc0#8] ++ leBytes16 (BitVec.ofNat 16 (baseOff + off))) ∧
      SlotSuffixRep m (slot + BitVec.ofNat 64 (16 * off + preq)) slotEnd remSlack

/-- A live group in memory (upstream's `groupSep`): its 40-byte `struct meta`, its 12-byte
`struct group` header, its slots, the end canary, and for a group with its own mapping
(`0 < mapPages`) the whole mapping read-write. -/
def GroupRep (m : Memory) (g : GroupDesc) : Prop :=
  let cnt := g.lastIdx + 1
  let endAll := g.groupAddr + BitVec.ofNat 64 (12 + cnt * g.stride)
  U64At m g.metaAddr g.prevMeta ∧
  U64At m (g.metaAddr + 8#64) g.nextMeta ∧
  U64At m (g.metaAddr + 16#64) g.groupAddr ∧
  U32At m (g.metaAddr + 24#64) g.availMask ∧
  U32At m (g.metaAddr + 28#64) g.freedMask ∧
  U64At m (g.metaAddr + 32#64) (packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∧
  U64At m g.groupAddr g.metaAddr ∧
  IsRw m (g.groupAddr + 8#64) ∧
  m.read8 (g.groupAddr + 8#64) &&& 0x1f#8 = BitVec.ofNat 8 (g.activeIdx % 32) ∧
  RwAt m (g.groupAddr + 9#64) 3 ∧
  (∀ idx (h : idx < g.slots.length), SlotRep m g (g.slots[idx]'h) idx) ∧
  (0 < g.mapPages → BytesAt m endAll [0#8] ∧ RwAt m g.groupAddr (g.mapPages * 4096)) ∧
  (g.mapPages = 0 → 12 + cnt * g.stride < g.nestedBytes → BytesAt m endAll [0#8])

/-- `mallocng`'s data structures for `st` in memory: the context, every `meta_area` page, every
free `meta`, every live group, the uncarved `meta_area` pages of the current reservation
(`PROT_NONE`), and the program break. -/
def MRep (s : State) (st : MallocngState) : Prop :=
  CtxRep s.mem st ∧
  (∀ ma ∈ st.metaAreas, MetaAreaRep s.mem st.secret ma) ∧
  (∀ i (h : i < st.freeMetaRing.length),
    FreeMetaRep s.mem st.freeMetaRing i (st.freeMetaRing[i]'h)) ∧
  (∀ g ∈ st.groups, GroupRep s.mem g) ∧
  (∀ i, i < 4096 * st.availMetaAreas →
    s.mem.perm (st.availMetaAreaBrk + BitVec.ofNat 64 i) = some Perm.protNone) ∧
  s.os.brk = st.brkCur ∧ s.os.brkStart = st.brkStart

/-! ## Regions -/

/-- `a` lies in the mapping of a group mapped on its own (`0 < mapPages`). -/
def InTopGroup (st : MallocngState) (a : BitVec 64) : Prop :=
  ∃ g ∈ st.groups, 0 < g.mapPages ∧ InRange g.groupAddr (g.mapPages * 4096) a

/-- `a` lies in a `meta_area` page. -/
def InMetaArea (st : MallocngState) (a : BitVec 64) : Prop :=
  ∃ ma ∈ st.metaAreas, InRange ma.base 4096 a

/-- `a` lies in one of the `meta_area` reservations `rs` (base, pages) the allocator mapped. -/
def InReserve (rs : List (BitVec 64 × Nat)) (a : BitVec 64) : Prop :=
  ∃ r ∈ rs, InRange r.1 (4096 * r.2) a

/-- `a` lies in the program-break area: from the first page boundary at or above `brkStart` up
to `brkCur`. -/
def InBrkArea (st : MallocngState) (a : BitVec 64) : Prop :=
  Arm64.pageAlignUp st.brkStart.toNat ≤ a.toNat ∧ a.toNat < st.brkCur.toNat

/-- Everything the allocator maps: group mappings, reservations, `meta_area` pages, the program
break area. -/
def InMRegion (st : MallocngState) (rs : List (BitVec 64 × Nat)) (a : BitVec 64) : Prop :=
  InTopGroup st a ∨ InMetaArea st a ∨ InReserve rs a ∨ InBrkArea st a

/-- The allocator's regions lie in `[2^16, 2^48)`, off `others` and the image, and do not overlap:
group mappings are pairwise disjoint and disjoint from reservations and the break area,
reservations are pairwise disjoint and disjoint from the break area, and every `meta_area` page
lies in a reservation or in the break area. The reservations are upstream's doubling `mmap`s:
there are `metaAllocShift` of them, the `k`-th of `2^(k+1)` pages. -/
def MSep (env : HeapEnv) (st : MallocngState) (rs : List (BitVec 64 × Nat)) : Prop :=
  (∀ a, InMRegion st rs a → 2 ^ 16 ≤ a.toNat ∧ a.toNat < 2 ^ 48 ∧ ¬ env.others a ∧ ¬ InImage a) ∧
  (∀ g₁ ∈ st.groups, ∀ g₂ ∈ st.groups, 0 < g₁.mapPages → 0 < g₂.mapPages →
    g₁.groupId ≠ g₂.groupId → ∀ a, InRange g₁.groupAddr (g₁.mapPages * 4096) a →
      ¬ InRange g₂.groupAddr (g₂.mapPages * 4096) a) ∧
  (∀ a, InTopGroup st a → ¬ InReserve rs a ∧ ¬ InBrkArea st a) ∧
  (∀ (i j : Nat) (hi : i < rs.length) (hj : j < rs.length), i ≠ j →
    ∀ a, InRange (rs[i]'hi).1 (4096 * (rs[i]'hi).2) a → ¬ InRange (rs[j]'hj).1 (4096 * (rs[j]'hj).2) a) ∧
  (∀ a, InReserve rs a → ¬ InBrkArea st a) ∧
  (∀ a, InMetaArea st a → InReserve rs a ∨ InBrkArea st a) ∧
  rs.length = st.metaAllocShift ∧
  (∀ (k : Nat) (hk : k < rs.length), (rs[k]'hk).2 = 2 ^ (k + 1))

/-! ## Abstraction and extra invariants -/

/-- The user blocks of `st`: for each `userAlloc` slot, its pointer `slot + 16 * off` and its
request. -/
def userBlocks (st : MallocngState) : List (BitVec 64 × Nat) :=
  st.groups.flatMap fun g =>
    (g.slots.zipIdx).filterMap fun x =>
      match x.1 with
      | .userAlloc _ req off => some (g.slotAddr x.2 + BitVec.ofNat 64 (16 * off), req)
      | _ => none

/-- `L` lists the user blocks of `st` (in some order). -/
def MAbs (st : MallocngState) (L : Live) : Prop :=
  L.Perm (userBlocks st)

/-- A group holds nothing: every slot is free. -/
def GroupEmpty (g : GroupDesc) : Prop :=
  ∀ sl ∈ g.slots, ∃ h, sl = .free h

/-- Invariants of `mallocng` beyond upstream's `StateInv` that our accounting uses: an empty group
is a slotted group with its own mapping (`okay_to_free` frees nested groups and individual
mappings), at most one per size class (it keeps the last group of a class only), and a slotted
group maps at most 264 pages (`1081344` bytes). -/
def MExtraInv (st : MallocngState) : Prop :=
  (∀ g ∈ st.groups, GroupEmpty g → g.sc < 48 ∧ 0 < g.mapPages) ∧
  (∀ g₁ ∈ st.groups, ∀ g₂ ∈ st.groups, GroupEmpty g₁ → GroupEmpty g₂ → g₁.sc = g₂.sc →
    g₁.groupId = g₂.groupId) ∧
  (∀ g ∈ st.groups, g.sc < 48 → g.mapPages ≤ 264)

/-- Before the first allocation (`initDone = 0`) no block is live, and the `auxv` vector and its
`AT_RANDOM` seed are as the start state had them (`HeapInit`'s clause and `HeapEnvOk_v2`). -/
def MStart (env : HeapEnv) (L : Live) (st : MallocngState) (s : State) : Prop :=
  st.initDone = 0 → L = [] ∧ HeapEnvOk_v2 env s ∧
  (∃ (auxv : BitVec 64) (pairs : List (Nat × Nat)),
    readLe s.mem (libcAddr + 8#64) 8 = auxv.toNat ∧
    (pairs ++ [(0, 0)]).length * 16 + auxv.toNat ≤ 2 ^ 48 ∧
    (∀ (i : Nat) (h : i < pairs.length),
      readLe s.mem (auxv + BitVec.ofNat 64 (16 * i)) 8 = (pairs[i]'h).1 ∧
      readLe s.mem (auxv + BitVec.ofNat 64 (16 * i + 8)) 8 = (pairs[i]'h).2 ∧
      (pairs[i]'h).1 ≠ 0) ∧
    readLe s.mem (auxv + BitVec.ofNat 64 (16 * pairs.length)) 8 = 0 ∧
    (∀ j < 16 * (pairs.length + 1), IsReadable s.mem (auxv + BitVec.ofNat 64 j)) ∧
    (∃ rnd, (25, rnd) ∈ pairs) ∧
    ∀ rnd, (25, rnd) ∈ pairs →
      rnd + 16 ≤ 2 ^ 48 ∧ ∀ j < 16, IsReadable s.mem (BitVec.ofNat 64 (rnd + j)))

/-! ## Accounting -/

/-- Physical bytes the allocator holds: its `meta_area` pages and its group mappings. -/
def mPhys (st : MallocngState) : Nat :=
  4096 * st.metaAreas.length + (st.groups.map GroupDesc.physBytes).sum

/-- The credits are backed. With high-water marks `Bh ≥ b + Σ mallocPhysCost`,
`Nh ≥ n + Σ mapCountCost` and `Th ≥ t + Σ mapByteCost` over the live blocks (credits given up
are not returned to the marks): physical memory still covers `Bh` and the start reserve; the
memory mapped below `2^48` lies in `I0` intervals of `T0` bytes (`ivs`, the start's mappings) or
in the allocator's regions, with the pigeonhole bound `HeapVaFits R Nh Th I0 T0`; and the
`meta_area` pages are no more than the groups `Nh` credits can keep (48 per live block, 48
retained) need. -/
def MAcct (L : Live) (R b n t : Nat) (st : MallocngState) (rs : List (BitVec 64 × Nat))
    (s : State) : Prop :=
  ∃ (Bh Nh Th I0 T0 : Nat) (ivs : List (Nat × Nat)),
    b + (L.map fun e => mallocPhysCost e.2).sum ≤ Bh ∧
    n + (L.map fun e => mapCountCost e.2).sum ≤ Nh ∧
    t + (L.map fun e => mapByteCost e.2).sum ≤ Th ∧
    Bh + heapInitReserve + vaReserveBytes Nh ≤ s.physMemAvail + mPhys st ∧
    ivs.length ≤ I0 ∧ (ivs.map Prod.snd).sum ≤ T0 ∧
    (∀ a : BitVec 64, a.toNat < 2 ^ 48 → (s.mem.perm a).isSome →
      (∃ iv ∈ ivs, iv.1 ≤ a.toNat ∧ a.toNat < iv.1 + iv.2) ∨ InMRegion st rs a) ∧
    HeapVaFits R Nh Th I0 T0 ∧
    101 * (st.metaAreas.length - 1) ≤ 24 * Nh + 48

/-! ## The representation -/

/-- The allocator's representation (an `Inv` for `HeapOk_v2`). -/
def MInv (env : HeapEnv) (L : Live) (R b n t : Nat) (s : State) : Prop :=
  ∃ (st : MallocngState) (rs : List (BitVec 64 × Nat)),
    StateInv st ∧ MExtraInv st ∧ MRep s st ∧ MSep env st rs ∧ MAbs st L ∧
    HeapLive env L s ∧ MStart env L st s ∧ MAcct L R b n t st rs s ∧
    s.mem.read8 (libcAddr + 3#64) = 0#8 ∧ readLe s.mem (libcAddr + 48#64) 8 = 4096

end ChachaPolyCt


