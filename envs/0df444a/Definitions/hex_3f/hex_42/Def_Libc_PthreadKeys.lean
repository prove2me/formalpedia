-- Prove2me | Definitions.hex_3f.hex_42.Def_Libc_PthreadKeys
-- name    : Libc_PthreadKeys
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-04T14:38:06.030117+00:00
-- url     : https://prove2.me/theorems/3f425322-90c5-5aeb-b6ab-5201f850e959
-- title:
--   pthread_key_create drawing on the keys the C library can still create
-- statement:
--   A hook contract (`cExtern`, as in bundle `Libc_Pthread`) for the POSIX.1-2024 function `pthread_key_create`, for a single calling thread, in which creating a key spends a resource. `PthreadKeys` is a threads interface of bundle `Libc_Pthread` (`Libc.Pthread`: `T.onceDone`, `T.tsd k d v`, the mutexes) together with `T.keyFree`, an abstract separation-logic assertion: the C library's capacity to create one more thread-specific data key. The contracts hold for every such interface.
--   - `keyCreateFreeSpec T`: `pthread_key_create(kp, d)`, given the 4 bytes at `kp` and `T.keyFree`, stores a new key `k` at `kp` and returns 0 with `T.tsd k d NULL` (destructor `d`, the value `NULL` for the calling thread) in place of `T.keyFree`; or returns a nonzero error number with the 4 bytes at `kp` unspecified and `T.keyFree` given back. A caller that creates several keys needs `T.keyFree` once for each.
--   - `keyCreateFreeNoFailSpec T`: the same with, in addition, the return value 0: the contract of a reliable threads implementation, the hypothesis under which a caller's failure branch for this call is unreachable.
--
--   The other functions of bundle `Libc_Pthread` (`pthread_once`, `pthread_getspecific`, `pthread_setspecific`, the mutexes) keep that bundle's contracts, applied to `T.toPthread`. This bundle replaces that bundle's `keyCreateSpec` and `keyCreateNoFailSpec`, whose precondition is the 4 bytes at `kp` alone: since every hook must work under a frame owning all other memory, a reliable `pthread_key_create` could only produce a `T.tsd k d NULL` that holds of empty memory, and then no interface meets `keyCreateNoFailSpec`, `setSpecificNoFailSpec` and `getSpecificSpec` together (the first edition of this mission's non-vacuity statement was disproved on exactly this).
--
--   POSIX.1-2024, `pthread_key_create`: “The pthread_key_create() function shall create a thread-specific data key visible to all threads in the process.”, “Upon key creation, the value NULL shall be associated with the new key in all active threads.”, “If successful, the pthread_key_create() function shall store the newly created key value at *key and shall return zero. Otherwise, an error number shall be returned to indicate the error.”, and among its errors “[EAGAIN] The system lacked the necessary resources to create another thread-specific data key, or the system-imposed limit on the total number of keys per process {PTHREAD_KEYS_MAX} has been exceeded.” `T.keyFree` is the resource that sentence speaks of. `ENOMEM` (“Insufficient memory exists to create the key.”) gives it back too. That a failed call gives `T.keyFree` back is an assumption on the C library, which POSIX does not state.
-- source:
--   IEEE Std 1003.1-2024 (POSIX.1-2024), The Open Group Base Specifications Issue 8 (https://pubs.opengroup.org/onlinepubs/9799919799/), pthread_key_create (its error EAGAIN: no resources for another key), as a hook contract drawing on the keys the C library can still create

import Definitions.hex_d4.hex_e0.Def_Libc_Pthread

/-!
# `pthread_key_create` drawing on the keys the C library can still create

POSIX.1-2024 lists for `pthread_key_create` the error `EAGAIN`: "The system lacked the necessary
resources to create another thread-specific data key, or the system-imposed limit on the total number
of keys per process {PTHREAD_KEYS_MAX} has been exceeded." This bundle gives that resource a name:
`PthreadKeys` is a `Libc.Pthread` (bundle `Libc_Pthread`) together with `keyFree`, the C library's
capacity for one more key, and the contract of `pthread_key_create(kp, d)` takes `keyFree` with the 4
bytes at `kp`: on success it turns them into the stored key `k` and the key's thread-specific data
`tsd k d NULL`; on failure (any nonzero error number) it gives both back, the 4 bytes unspecified.
A caller that creates several keys holds `keyFree` once per key.

The reliable form (`keyCreateFreeNoFailSpec`, return 0) is the hypothesis under which a caller's
failure branch is unreachable. It replaces `Libc.keyCreateNoFailSpec` of `Libc_Pthread`, whose
success post creates `tsd k d NULL` from the 4 bytes at `kp` alone; with `pthread_setspecific`
(reliable) and `pthread_getspecific` no `Libc.Pthread` meets all three. The other contracts of
`Libc_Pthread` (`pthread_once`, `pthread_getspecific`, `pthread_setspecific`, the mutexes) are used
as they are, on `T.toPthread`.
-/

namespace Libc

open Arm64 ProofLib VerifiedLibraries.Musl

/-- What a C library keeps for POSIX threads, seen from one thread, together with its capacity to
create thread-specific data keys. -/
structure PthreadKeys extends Pthread where
  /-- The C library can create one more thread-specific data key. -/
  keyFree : SepProp

/-- The contract of `pthread_key_create(kp, d)` for `T`; ghost `(kp, d)`: with the 4 bytes at `kp`
and `T.keyFree`, it returns 0 with a new key `k` stored at `kp`, created with destructor `d` and the
value `NULL` for the calling thread; or it returns an error number with the 4 bytes at `kp`
unspecified and `T.keyFree` back. -/
def keyCreateFreeSpec (T : PthreadKeys) : Spec (BitVec 64 × BitVec 64) :=
  cExtern
    (fun (kp, d) s => s.readReg64 .x0 = kp ∧ s.readReg64 .x1 = d)
    (fun (kp, _) => memRegion kp 4 ∗ T.keyFree)
    (fun (kp, d) sf =>
      let r := sf.readReg32 .x0
      if r = 0#32 then ∃∗ k : BitVec 32, (kp ↦₃₂ k) ∗ T.tsd k d 0#64
      else memRegion kp 4 ∗ T.keyFree)

/-- `keyCreateFreeSpec` for a reliable implementation: returns 0. -/
def keyCreateFreeNoFailSpec (T : PthreadKeys) : Spec (BitVec 64 × BitVec 64) :=
  let s := keyCreateFreeSpec T
  { s with post := fun g s0 sf => ⌜sf.readReg32 .x0 = 0#32⌝ ∗ s.post g s0 sf }

end Libc


