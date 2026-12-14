-- Prove2me | Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2
-- name    : ChachaPolyCt_MInvZ_v2
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-14T12:52:58.842656+00:00
-- url     : https://prove2.me/theorems/65eb3f8a-1f65-5846-8d53-a83ee73e143c
-- title:
--   BoringSSL ChaCha20-Poly1305 constant time, heap — MInv_v2 with the zero bytes calloc relies on
-- statement:
--   A step of milestone M1 (`ChachaPolyCt.exists_heapOk_v2`) of the BoringSSL ChaCha20-Poly1305 constant-time mission. `calloc` (musl 1.2.5 mallocng) returns a block without clearing it when `__malloc_allzerop` reports it as already zero. That happens for a block of an individually mapped group (size class 63) or of a trimmed single-slot group, whose mapping is fresh from `mmap`. `ZeroFresh s st p req` says that if the user slot of the pure state `st` holding the block `p` of `req` bytes is in such a group, those `req` bytes are zero in `s`. `MInvZ_v2 env L R b n t p req s` is `MInv_v2` (bundle `Def_ChachaPolyCt_MInv_v2`) together with `ZeroFresh` for that block, in the same pure state.
-- source:
--   the driver of the BoringSSL ChaCha20-Poly1305 constant-time mission, driver/script.c (https://github.com/dbenbenn/chacha20-poly1305-boringssl-ct-public/tree/26e61206), linked statically against musl 1.2.5 (mallocng), the allocator's representation after malloc with the zero bytes calloc relies on (a step of the proof of ChachaPolyCt.exists_heapOk_v2)

import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2

/-!
# The allocator's representation after `malloc`, with the zero bytes `calloc` relies on

`calloc` returns a block of an individually mapped group (size class 63) or of a trimmed single-slot
group without clearing it: `__malloc_allzerop` reports such a block as already zero, since its mapping
is fresh from `mmap`. `MInvZ_v2` is `MInv_v2` together with that fact for one block: in the same pure
state, if the user slot holding `p` with request `req` belongs to such a group, its `req` bytes are zero.
-/

namespace ChachaPolyCt

open Arm64 Mng

/-- If the user slot of `st` holding the block `p` of `req` bytes is in an individually mapped group or a
trimmed single-slot group, the block's bytes are zero in `s`. -/
def ZeroFresh (s : State) (st : MallocngState) (p : BitVec 64) (req : Nat) : Prop :=
  ∀ g ∈ st.groups, ∀ (idx : Nat) (h : idx < g.slots.length) (aid off : Nat),
    g.slots[idx]'h = .userAlloc aid req off →
    g.slotAddr idx + BitVec.ofNat 64 (16 * off) = p →
    (g.sc = MMAP_SC ∨ TrimmedGroup g) →
    ∀ i, i < req → s.mem.read8 (p + BitVec.ofNat 64 i) = 0#8

/-- `MInv_v2` with `ZeroFresh` for the block `p` of `req` bytes, in the same pure state. -/
def MInvZ_v2 (env : HeapEnv) (L : Live) (R b n t : Nat) (p : BitVec 64) (req : Nat) (s : State) :
    Prop :=
  ∃ (st : MallocngState) (rs : List (BitVec 64 × Nat)),
    StateInv st ∧ MExtraInv st ∧ NoEmptyTrimmed st ∧ MRep s st ∧ MSep env st rs ∧ MAbs st L ∧
    HeapLive env L s ∧ MStart env L st s ∧ MAcct L R b n t st rs s ∧
    s.mem.read8 (libcAddr + 3#64) = 0#8 ∧ readLe s.mem (libcAddr + 48#64) 8 = 4096 ∧
    ZeroFresh s st p req

end ChachaPolyCt


