-- Prove2me | Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4
-- name    : ChachaPolyCt_MInv_v4
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-15T02:27:38.132581+00:00
-- url     : https://prove2.me/theorems/2f0bf504-ff92-5fab-9906-a7cd52b50294
-- title:
--   BoringSSL ChaCha20-Poly1305 constant time, heap — the allocator's representation, fourth edition
-- statement:
--   A step of milestone M1 (`ChachaPolyCt.exists_heapOk_v2`) of the BoringSSL ChaCha20-Poly1305 constant-time mission. `MInv_v4` is `MInv_v3` (bundle `Def_ChachaPolyCt_MInv_v3`) with one more fact, `AvailNotLazy`, under the same pure state `st` and reservation list `rs`; `MInvZ_v4` is `MInvZ_v3` with the same fact.
--
--   - `AvailNotLazy`: no byte of the `meta_area` pages not yet carved (`4096 · availMetaAreas` bytes from `availMetaAreaBrk`) is marked lazily freed.
--
--   In the kernel model a byte is writable only when its permission is read-write and it is not marked lazily freed (`IsRw`), and `mprotect` keeps that mark. musl 1.2.5 mallocng's `alloc_meta` carves a new `meta_area` page from the reservation with `mprotect` and then writes its header, so under `MInv_v3`, which says nothing of the mark on those pages, the write can fault and the allocating statements over `MInv_v3` can fail. The fact is true at the start (the reservations do not exist yet), kept by the allocator's calls (only `madvise` sets the mark, and the program never calls it; new reservations come fresh from `mmap`) and by other code's work between calls (`HeapFrame` keeps all VM metadata). The statements over `MInv_v3` that allocate are restated over `MInv_v4`.
-- source:
--   the driver of the BoringSSL ChaCha20-Poly1305 constant-time mission, driver/script.c (https://github.com/dbenbenn/chacha20-poly1305-boringssl-ct-public/tree/26e61206), linked statically against musl 1.2.5 (mallocng), the allocator's representation, fourth edition: MInv_v3 with the meta_area pages not yet carved never marked lazily freed (a step of the proof of ChachaPolyCt.exists_heapOk_v2)

import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3

/-!
# The allocator's representation, fourth edition (`MInv_v4`, `MInvZ_v4`)

`MInv_v3` (and `MInvZ_v3`) with one more fact: no byte of the `meta_area` pages not yet carved is
lazily freed. `__malloc_alloc_meta` makes the next such page read-write with `mprotect`, which keeps a
byte's VM metadata, and then needs the whole page read-write.
-/

namespace ChachaPolyCt

open Arm64 Mng

/-- No byte of the `availMetaAreas` pages from `availMetaAreaBrk` is lazily freed. -/
def AvailNotLazy (s : State) (st : MallocngState) : Prop :=
  ∀ i, i < 4096 * st.availMetaAreas →
    s.mem.isLazyFree (st.availMetaAreaBrk + BitVec.ofNat 64 i) = false

/-- The allocator's representation (an `Inv` for `HeapOk_v2`), fourth edition: `MInv_v3`'s
conjuncts and `AvailNotLazy`, for the same pure state. -/
def MInv_v4 (env : HeapEnv) (L : Live) (R b n t : Nat) (s : State) : Prop :=
  ∃ (st : MallocngState) (rs : List (BitVec 64 × Nat)),
    StateInv st ∧ MExtraInv st ∧ NoEmptyTrimmed st ∧ MRep s st ∧ MSep env st rs ∧ MAbs st L ∧
    HeapLive env L s ∧ MStart env L st s ∧ MAcct L R b n t st rs s ∧
    s.mem.read8 (libcAddr + 3#64) = 0#8 ∧ readLe s.mem (libcAddr + 48#64) 8 = 4096 ∧
    MExtra3 env s st rs ∧ AvailNotLazy s st

/-- `MInv_v4` with `ZeroFresh` for the block `p` of `req` bytes, in the same pure state. -/
def MInvZ_v4 (env : HeapEnv) (L : Live) (R b n t : Nat) (p : BitVec 64) (req : Nat) (s : State) :
    Prop :=
  ∃ (st : MallocngState) (rs : List (BitVec 64 × Nat)),
    StateInv st ∧ MExtraInv st ∧ NoEmptyTrimmed st ∧ MRep s st ∧ MSep env st rs ∧ MAbs st L ∧
    HeapLive env L s ∧ MStart env L st s ∧ MAcct L R b n t st rs s ∧
    s.mem.read8 (libcAddr + 3#64) = 0#8 ∧ readLe s.mem (libcAddr + 48#64) 8 = 4096 ∧
    MExtra3 env s st rs ∧ AvailNotLazy s st ∧ ZeroFresh s st p req

end ChachaPolyCt


