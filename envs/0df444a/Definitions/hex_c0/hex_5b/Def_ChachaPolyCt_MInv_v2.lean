-- Prove2me | Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
-- name    : ChachaPolyCt_MInv_v2
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-14T12:33:08.502208+00:00
-- url     : https://prove2.me/theorems/c05bec1a-581e-5b97-8a2a-62ce797e671c
-- title:
--   BoringSSL ChaCha20-Poly1305 constant time, heap — the allocator's representation MInv_v2
-- statement:
--   A step of milestone M1 (`ChachaPolyCt.exists_heapOk_v2`) of the BoringSSL ChaCha20-Poly1305 constant-time mission. `MInv_v2 env L R b n t s` is the representation `MInv` (bundle `Def_ChachaPolyCt_MInv`) with one more invariant of the pure state, `NoEmptyTrimmed`: a trimmed single-slot group is never empty. Such a group is a slotted group of one slot with its own mapping, whose stride is below its size class's; this is upstream arm64-semantics v0.80.0's `isTrimmedSingleMmapGroup`.
--
--   musl 1.2.5 mallocng frees such a group as soon as its slot is freed: `okay_to_free` returns 1 when `get_stride(g) < UNIT*size_classes[sc]`. `calloc` relies on this. `__malloc_allzerop` reports a block of such a group as already zero, and `calloc` then skips the `memset`. Without the invariant, `MInv` admits a retained empty trimmed group whose slot holds nonzero bytes, from which `calloc` would return a block that is not zero.
-- source:
--   the driver of the BoringSSL ChaCha20-Poly1305 constant-time mission, driver/script.c (https://github.com/dbenbenn/chacha20-poly1305-boringssl-ct-public/tree/26e61206), linked statically against musl 1.2.5 (mallocng), the allocator's representation, second edition: MInv with trimmed single-slot groups never empty (a step of the proof of ChachaPolyCt.exists_heapOk_v2)

import Definitions.hex_af.hex_4e.Def_ChachaPolyCt_MInv

/-!
# The allocator's representation, second edition (`MInv_v2`)

`MInv` (bundle `Def_ChachaPolyCt_MInv`) with one more invariant of the pure state: a trimmed
single-slot group (a slotted group of one slot with its own mapping, smaller than its size class's
stride) is never empty. `mallocng` frees such a group as soon as its slot is freed (`okay_to_free`), and
`calloc` relies on it: `__malloc_allzerop` reports a block of such a group as already zero, since its
mapping is then fresh.
-/

namespace ChachaPolyCt

open Arm64 Mng

/-- A slotted group of one slot with its own mapping whose stride is below its size class's
(upstream's `isTrimmedSingleMmapGroup`). -/
def TrimmedGroup (g : GroupDesc) : Prop :=
  g.sc < 48 ∧ g.lastIdx = 0 ∧ 0 < g.mapPages ∧ g.mapPages * 4096 - 16 < sizeClassStride g.sc

/-- No trimmed group is empty. -/
def NoEmptyTrimmed (st : MallocngState) : Prop :=
  ∀ g ∈ st.groups, TrimmedGroup g → ¬ GroupEmpty g

/-- The allocator's representation (an `Inv` for `HeapOk_v2`): `MInv`'s conjuncts and
`NoEmptyTrimmed`. -/
def MInv_v2 (env : HeapEnv) (L : Live) (R b n t : Nat) (s : State) : Prop :=
  ∃ (st : MallocngState) (rs : List (BitVec 64 × Nat)),
    StateInv st ∧ MExtraInv st ∧ NoEmptyTrimmed st ∧ MRep s st ∧ MSep env st rs ∧ MAbs st L ∧
    HeapLive env L s ∧ MStart env L st s ∧ MAcct L R b n t st rs s ∧
    s.mem.read8 (libcAddr + 3#64) = 0#8 ∧ readLe s.mem (libcAddr + 48#64) 8 = 4096

end ChachaPolyCt


