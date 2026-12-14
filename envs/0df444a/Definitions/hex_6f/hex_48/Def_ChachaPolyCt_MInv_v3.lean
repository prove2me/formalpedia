-- Prove2me | Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3
-- name    : ChachaPolyCt_MInv_v3
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-14T19:32:46.156412+00:00
-- url     : https://prove2.me/theorems/6f48dde2-7d2d-5188-a24c-4df022028c0b
-- title:
--   BoringSSL ChaCha20-Poly1305 constant time, heap — the allocator's representation, third edition
-- statement:
--   A step of milestone M1 (`ChachaPolyCt.exists_heapOk_v2`) of the BoringSSL ChaCha20-Poly1305 constant-time mission. `MInv_v3` is `MInv_v2` (bundle `Def_ChachaPolyCt_MInv_v2`) with five more facts, `MExtra3`, about the mappings and the `meta` bookkeeping of musl 1.2.5 mallocng, under the same pure state `st` and reservation list `rs`; `MInvZ_v3` is `MInvZ_v2` (bundle `Def_ChachaPolyCt_MInvZ_v2`) with the same five facts.
--
--   - `MAnon`: every byte of a group with its own mapping is anonymous memory. The kernel model's `mremap` stops with an exception on non-anonymous memory, and `realloc` calls `mremap` on such groups.
--   - `OthersMapped`: every byte of `env.others` is mapped. A new `mmap`, `mremap` or `brk` range lands only on unmapped memory, so it then lies off `others`. (`HeapEnvOk` gives this at the start; `MInv_v2` kept it only before the first allocation.)
--   - `AvailInReserve`: the `meta_area` pages not yet carved (`availMetaAreas` pages from `availMetaAreaBrk`) lie in the last reservation, past its first page, as mallocng's `alloc_meta` lays them out. This bounds the reservations' size.
--   - `RegionsMapped`: the reservations and the program-break area are mapped, so no new mapping lands inside them.
--   - `MetaAccounted`: `101` times the number of `meta_area` pages equals the number of groups plus the free `meta` ring plus the `meta` slots not yet handed out: no `meta` slot is lost.
--
--   Each is true at the start and kept by the allocator's calls and by other code's work between calls (`HeapFrame` keeps every permission and all VM metadata). `MInv_v2` admits states without them on which `realloc` or `malloc` cannot meet its contract (for instance an `mremap` on non-anonymous memory, or a new mapping placed on unmapped bytes of `others`), so the statements over `MInv_v2` are restated over `MInv_v3`.
-- source:
--   the driver of the BoringSSL ChaCha20-Poly1305 constant-time mission, driver/script.c (https://github.com/dbenbenn/chacha20-poly1305-boringssl-ct-public/tree/26e61206), linked statically against musl 1.2.5 (mallocng), the allocator's representation, third edition: MInv_v2 with anonymous group mappings, others kept mapped, and the meta_area bookkeeping (a step of the proof of ChachaPolyCt.exists_heapOk_v2)

import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2

/-!
# The allocator's representation, third edition (`MInv_v3`, `MInvZ_v3`)

`MInv_v2` (and `MInvZ_v2`) with five more facts about the allocator's mappings and its `meta`
bookkeeping: group mappings are anonymous memory (the kernel's `mremap` refuses other memory), the
memory other code owns stays mapped (so no new mapping lands on it), the `meta_area` pages not yet
carved lie in the last reservation past its first page, the reservations and the program-break area
are mapped, and every `meta` slot of every carved `meta_area` page is a group's, on the free ring, or
not yet handed out.
-/

namespace ChachaPolyCt

open Arm64 Mng

/-- Every byte of a group with its own mapping is anonymous memory. -/
def MAnon (s : State) (st : MallocngState) : Prop :=
  ∀ g ∈ st.groups, 0 < g.mapPages → ∀ i, i < g.mapPages * 4096 →
    s.mem.isAnon (g.groupAddr + BitVec.ofNat 64 i) = true

/-- The memory other code owns is mapped. -/
def OthersMapped (env : HeapEnv) (s : State) : Prop :=
  ∀ a, env.others a → (s.mem.perm a).isSome

/-- The `meta_area` pages not yet carved lie in the last reservation, past its first page. -/
def AvailInReserve (st : MallocngState) (rs : List (BitVec 64 × Nat)) : Prop :=
  0 < st.availMetaAreas → ∃ r, rs.getLast? = some r ∧
    r.1.toNat + 4096 ≤ st.availMetaAreaBrk.toNat ∧
    st.availMetaAreaBrk.toNat + 4096 * st.availMetaAreas ≤ r.1.toNat + 4096 * r.2

/-- The reservations and the program-break area are mapped. -/
def RegionsMapped (s : State) (st : MallocngState) (rs : List (BitVec 64 × Nat)) : Prop :=
  ∀ a, (InReserve rs a ∨ InBrkArea st a) → (s.mem.perm a).isSome

/-- Every `meta` slot of the carved `meta_area` pages (101 each) belongs to a group, is on the free
ring, or is not yet handed out. -/
def MetaAccounted (st : MallocngState) : Prop :=
  101 * st.metaAreas.length = st.groups.length + st.freeMetaRing.length + st.availMetaCount

/-- The five facts together. -/
def MExtra3 (env : HeapEnv) (s : State) (st : MallocngState) (rs : List (BitVec 64 × Nat)) : Prop :=
  MAnon s st ∧ OthersMapped env s ∧ AvailInReserve st rs ∧ RegionsMapped s st rs ∧ MetaAccounted st

/-- The allocator's representation (an `Inv` for `HeapOk_v2`), third edition: `MInv_v2`'s
conjuncts and `MExtra3`. -/
def MInv_v3 (env : HeapEnv) (L : Live) (R b n t : Nat) (s : State) : Prop :=
  ∃ (st : MallocngState) (rs : List (BitVec 64 × Nat)),
    StateInv st ∧ MExtraInv st ∧ NoEmptyTrimmed st ∧ MRep s st ∧ MSep env st rs ∧ MAbs st L ∧
    HeapLive env L s ∧ MStart env L st s ∧ MAcct L R b n t st rs s ∧
    s.mem.read8 (libcAddr + 3#64) = 0#8 ∧ readLe s.mem (libcAddr + 48#64) 8 = 4096 ∧
    MExtra3 env s st rs

/-- `MInv_v3` with `ZeroFresh` for the block `p` of `req` bytes, in the same pure state. -/
def MInvZ_v3 (env : HeapEnv) (L : Live) (R b n t : Nat) (p : BitVec 64) (req : Nat) (s : State) :
    Prop :=
  ∃ (st : MallocngState) (rs : List (BitVec 64 × Nat)),
    StateInv st ∧ MExtraInv st ∧ NoEmptyTrimmed st ∧ MRep s st ∧ MSep env st rs ∧ MAbs st L ∧
    HeapLive env L s ∧ MStart env L st s ∧ MAcct L R b n t st rs s ∧
    s.mem.read8 (libcAddr + 3#64) = 0#8 ∧ readLe s.mem (libcAddr + 48#64) 8 = 4096 ∧
    MExtra3 env s st rs ∧ ZeroFresh s st p req

end ChachaPolyCt


