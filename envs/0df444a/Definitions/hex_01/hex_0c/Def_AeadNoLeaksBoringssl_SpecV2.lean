-- Prove2me | Definitions.hex_01.hex_0c.Def_AeadNoLeaksBoringssl_SpecV2
-- name    : AeadNoLeaksBoringssl_SpecV2
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-09T15:07:12.128156+00:00
-- url     : https://prove2.me/theorems/010cabc0-d9b3-5aab-9ed5-5f006aa8f683
-- title:
--   Allocation contracts of BoringSSL's ChaCha20-Poly1305 EVP_AEAD API on AArch64, second edition (no GOT access to an undefined weak reference relaxed)
-- statement:
--   The judgments of bundle [`AeadNoLeaksBoringssl_Spec`](https://prove2.me/theorems/46115906-24b3-58aa-9aee-f3e952d429b2) under one more link hypothesis. The function contracts (`opensslMallocSpec`, `opensslFreeSpec`, `ctxNewSpec`, …), the library-state representation and `LibcWorks` are that bundle's, unchanged.
--   - **`WeakGotUnrelaxed pl`**: for every offset `off` where the text block has a GOT pair (`gotPairAt`: an `ADRP` + `LDR` of one symbol's GOT slot) whose symbol is a weak reference `pl` leaves undefined (`pl.undefWeak`), the placement relaxes it neither to `NOP` + `ADR` (`pl.relax off = false`) nor to `ADRP` + `ADD` (`pl.relax (off + 4) = false`). The code then loads the GOT slot, which for an undefined weak reference holds 0. In this library the only such pair is `OPENSSL_free`'s load of `OPENSSL_memory_free` at text offset 10028; `OPENSSL_malloc`'s load of `OPENSSL_memory_alloc` is not a pair (its two instructions are not adjacent), so no placement relaxes it.
--   - **`EnvOkV2 cpu env externs`** $=$ `EnvOk cpu env externs` $\wedge$ `WeakGotUnrelaxed env.pl`.
--   - **Judgments.** `codeOkV2`, `codeOkAllV2`, `internalOkV2`, `internalOkAllV2`, `publicOkV2`, `publicOkAllV2` are `codeOk`, …, `publicOkAll` with `EnvOkV2` in place of `EnvOk`; each is implied by its first-edition form.
--   - **`StartOk env externs`**: some state, its trace recording no allocator event, its `sp` 16-byte aligned and the library's code loaded in its memory (`(lib.program env.pl externs).CodeLoaded`, which every contract assumes), whose memory satisfies, all separately at once, the load image of the writable data objects (`bssInit`), the capacity for one more thread-specific data key (`env.T.keyFree`), the allocator's pool after the empty log (`env.A.pool []`), the calling thread's `errno` (`Libc.errnoAny env.ea`), the read-only data objects and the weak references' GOT slots (`roData`, `weakGot`, what `withData` lends every call), and `startStack` $= 8192$ bytes of stack below `sp` (every contract's frame is at most 6,144 bytes). With `InitOk`, which turns `bssInit` and `keyFree` into the library state with no blocks, it is a state a thread's first call can start from, so the environment's assertions cannot exclude one another.
--   - **Goal.** `ApiOkV2`, `CommonOkV2` are `ApiOk`, `CommonOk` with the `V2` judgments; `NonVacuousV2` is `NonVacuous` with `EnvOkV2` and with `StartOk env externs`; `GoalOkV2` $=$ `NonVacuousV2` $\wedge\ \exists$ `Rep`, `InitOk Rep` $\wedge$ `CommonOkV2 Rep` $\wedge$ `ApiOkV2 .chacha Rep` $\wedge$ `ApiOkV2 .xchacha Rep`.
--
--   Why the clause: in a link an undefined weak reference has the value 0. In the semantics (bundle [`Arm64_Object_Placed`](https://prove2.me/theorems/54c44d66-86c5-40fe-a966-f95a39a97ae5), `Placement`) its GOT accesses load the GOT slot at `pl.ρ sym`, which then holds 0, but a relaxed access yields `pl.ρ sym` itself, an address that may be nonzero; `EnvOk` asks that `OPENSSL_memory_free` be undefined and says nothing about relaxation. With the pair relaxed, `crypto/mem.cc`, line 252, “`if (OPENSSL_memory_free != nullptr) {`”, takes the branch that calls `OPENSSL_memory_free`, which as an undefined weak reference is a branch to the next instruction, and `OPENSSL_free` returns without freeing. The first contract of `OPENSSL_free` was Disproved this way (`internalOkAll_OPENSSL_malloc_free`).
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/mem.cc (OPENSSL_free: the weak reference OPENSSL_memory_free), with the link of the objects (an undefined weak reference resolves to 0)

import Definitions.hex_46.hex_11.Def_AeadNoLeaksBoringssl_Spec

/-!
# Allocation contracts of BoringSSL's ChaCha20-Poly1305 `EVP_AEAD` API on AArch64, second edition

The contracts of bundle `AeadNoLeaksBoringssl_Spec`, under one more link hypothesis: a GOT access to a weak
reference the link leaves undefined is not relaxed (`WeakGotUnrelaxed`), so it loads the GOT slot, which
holds `0`. `EnvOkV2` is `EnvOk` with this clause, and the judgments, `CommonOkV2`, `ApiOkV2`,
`NonVacuousV2` and `GoalOkV2` are those of `AeadNoLeaksBoringssl_Spec` with `EnvOkV2` in place of `EnvOk`.
The function contracts themselves (`opensslFreeSpec`, `ctxNewSpec`, …) are those of
`AeadNoLeaksBoringssl_Spec`.
-/

namespace AeadNoLeaksBoringssl

open Arm64 Arm64.Obj
open ChachaPolyBoringsslV2 (lib Kind withData)

/-- No GOT pair of the text block (`gotPairAt`) whose symbol is a weak reference left undefined by
`pl` (`pl.undefWeak`) is relaxed, to `NOP` + `ADR` (`pl.relax off`) or to `ADRP` + `ADD`
(`pl.relax (off + 4)`). -/
def WeakGotUnrelaxed (pl : Placement) : Prop :=
  ∀ (off : Nat) (r : RelocEntry), lib.text.gotPairAt off = true → lib.text.relocAt? off = some r →
    pl.undefWeak r.sym = true → pl.relax off = false ∧ pl.relax (off + 4) = false

/-- `EnvOk`, and the placement relaxes no GOT access to an undefined weak reference
(`WeakGotUnrelaxed`). -/
def EnvOkV2 (cpu : V2.Cpu) (env : LibEnv) (externs : String → Option (State → State)) : Prop :=
  EnvOk cpu env externs ∧ WeakGotUnrelaxed env.pl

/-- `codeOk` under `EnvOkV2`. -/
def codeOkV2 {α : Type} (entry : Placement → BitVec 64) (spec : V2.Cpu → LibEnv → Spec α) : Prop :=
  ∀ (cpu : V2.Cpu) (env : LibEnv) (externs : String → Option (State → State)), EnvOkV2 cpu env externs →
    V2.subroutine_ok V2.isa cpu (lib.program env.pl externs) (entry env.pl)
      (UserSpace.Spec.within (withData env.pl (spec cpu env)))

/-- `codeOkAll` under `EnvOkV2`. -/
def codeOkAllV2 {α : Type} (entry : Placement → BitVec 64) (spec : V2.Cpu → LibEnv → Spec α) : Prop :=
  ∀ (cpu : V2.Cpu) (env : LibEnv) (externs : String → Option (State → State)), EnvOkV2 cpu env externs →
    V2.subroutine_ok V2.isa cpu (lib.program env.pl externs) (entry env.pl) (withData env.pl (spec cpu env))

/-- `internalOk` under `EnvOkV2`. -/
def internalOkV2 {α : Type} (fnName : String) (spec : V2.Cpu → LibEnv → Spec α) : Prop :=
  fnName ∈ lib.text.symbols.map Prod.fst ∧ codeOkV2 (fun pl => lib.fnAddr pl fnName) spec

/-- `internalOkAll` under `EnvOkV2`. -/
def internalOkAllV2 {α : Type} (fnName : String) (spec : V2.Cpu → LibEnv → Spec α) : Prop :=
  fnName ∈ lib.text.symbols.map Prod.fst ∧ codeOkAllV2 (fun pl => lib.fnAddr pl fnName) spec

/-- `publicOk` under `EnvOkV2`. -/
def publicOkV2 {α : Type} (fnName : String) (spec : V2.Cpu → LibEnv → Spec α) : Prop :=
  fnName ∈ lib.exports ∧ internalOkV2 fnName spec

/-- `publicOkAll` under `EnvOkV2`. -/
def publicOkAllV2 {α : Type} (fnName : String) (spec : V2.Cpu → LibEnv → Spec α) : Prop :=
  fnName ∈ lib.exports ∧ internalOkAllV2 fnName spec

/-- `ApiOk` under `EnvOkV2`. -/
def ApiOkV2 (k : Kind) (Rep : LibRep) : Prop :=
  publicOkAllV2 (match k with | .chacha => "EVP_aead_chacha20_poly1305" | .xchacha => "EVP_aead_xchacha20_poly1305")
    (getAeadSpec k) ∧
  publicOkAllV2 "EVP_AEAD_key_length" (aeadQuerySpec k) ∧
  publicOkAllV2 "EVP_AEAD_nonce_length" (aeadQuerySpec k) ∧
  publicOkAllV2 "EVP_AEAD_max_overhead" (aeadQuerySpec k) ∧
  publicOkAllV2 "EVP_AEAD_max_tag_len" (aeadQuerySpec k) ∧
  publicOkAllV2 "EVP_AEAD_CTX_zero" (ctxZeroSpec (fr "EVP_AEAD_CTX_zero")) ∧
  publicOkAllV2 "EVP_AEAD_CTX_new" (ctxNewSpec (fr "EVP_AEAD_CTX_new") Rep k) ∧
  publicOkAllV2 "EVP_AEAD_CTX_free" (ctxFreeSpec (fr "EVP_AEAD_CTX_free") Rep) ∧
  publicOkAllV2 "EVP_AEAD_CTX_init" (ctxInitSpec (fr "EVP_AEAD_CTX_init") Rep k) ∧
  publicOkAllV2 "EVP_AEAD_CTX_init_with_direction" (ctxInitSpec (fr "EVP_AEAD_CTX_init_with_direction") Rep k) ∧
  publicOkAllV2 "EVP_AEAD_CTX_cleanup" (ctxCleanupSpec (fr "EVP_AEAD_CTX_cleanup")) ∧
  publicOkV2 "EVP_AEAD_CTX_seal" (ctxSealSpec (fr "EVP_AEAD_CTX_seal") Rep k) ∧
  publicOkV2 "EVP_AEAD_CTX_open" (ctxOpenSpec (fr "EVP_AEAD_CTX_open") Rep k) ∧
  publicOkV2 "EVP_AEAD_CTX_seal_scatter" (ctxSealScatterSpec (fr "EVP_AEAD_CTX_seal_scatter") Rep k) ∧
  publicOkV2 "EVP_AEAD_CTX_open_gather" (ctxOpenGatherSpec (fr "EVP_AEAD_CTX_open_gather") Rep k) ∧
  publicOkV2 "EVP_AEAD_CTX_sealv" (ctxSealvSpec (fr "EVP_AEAD_CTX_sealv") Rep k) ∧
  publicOkV2 "EVP_AEAD_CTX_openv" (ctxOpenvSpec (fr "EVP_AEAD_CTX_openv") Rep k) ∧
  publicOkV2 "EVP_AEAD_CTX_openv_detached" (ctxOpenvDetachedSpec (fr "EVP_AEAD_CTX_openv_detached") Rep k) ∧
  publicOkAllV2 "EVP_AEAD_CTX_aead" ctxAeadSpec ∧
  publicOkAllV2 "EVP_AEAD_CTX_get_iv" (ctxGetIvSpec (fr "EVP_AEAD_CTX_get_iv") Rep k) ∧
  publicOkAllV2 "EVP_AEAD_CTX_tag_len" (ctxTagLenSpec (fr "EVP_AEAD_CTX_tag_len") Rep k)

/-- `CommonOk` under `EnvOkV2`. -/
def CommonOkV2 (Rep : LibRep) : Prop :=
  publicOkAllV2 "ERR_get_error" (errQueueSpec (fr "ERR_get_error") Rep) ∧
  publicOkAllV2 "ERR_clear_error" (errQueueSpec (fr "ERR_clear_error") Rep) ∧
  internalOkAllV2 "ERR_put_error" (putErrorSpec (fr "ERR_put_error") Rep) ∧
  internalOkAllV2 "OPENSSL_malloc" (opensslMallocSpec (fr "OPENSSL_malloc") Rep) ∧
  internalOkAllV2 "OPENSSL_free" (opensslFreeSpec (fr "OPENSSL_free") Rep) ∧
  internalOkAllV2 ChachaPolyBoringsslV2.tldSym (exitSpec (fr "thread_local_destructor") Rep)

/-- The stack a thread's first call is given in `StartOk`: 8,192 bytes below `sp`, more than the frame of
any contract of the mission (`fr`, at most 6,144). -/
def startStack : Nat := 8192

/-- Some state holds, in one memory, everything a thread's first call into the library starts from: the
load image of the writable data objects, the C library's capacity for one more thread-specific data key,
the allocator's pool after the empty log, the calling thread's `errno`, the read-only data objects and the
weak references' GOT slots (`withData`), and `startStack` bytes of stack below an aligned `sp`; the
library's code is loaded in that memory (`Program.CodeLoaded`, which every contract's `subroutine_ok`
assumes); the trace records no allocator event. -/
def StartOk (env : LibEnv) (externs : String → Option (State → State)) : Prop :=
  ∃ s : State, Libc.AllocLog.allocLog s.trace = [] ∧ s.spAligned = true ∧
    (lib.program env.pl externs).CodeLoaded s.mem ∧
    s.mem ⊨ ChachaPolyBoringsslV2.bssInit env.pl ∗ env.T.keyFree ∗ env.A.pool [] ∗ Libc.errnoAny env.ea ∗
      ChachaPolyBoringsslV2.roData env.pl ∗ ChachaPolyBoringsslV2.weakGot env.pl ∗ stackFrame s startStack

/-- `NonVacuous` with `EnvOkV2`, and a joint start state: some CPU, environment with `reliable` set, and
hooks satisfy `EnvOkV2`, `LibcWorks` and `StartOk`. -/
def NonVacuousV2 : Prop :=
  ∃ (cpu : V2.Cpu) (env : LibEnv) (externs : String → Option (State → State)),
    env.reliable = true ∧ EnvOkV2 cpu env externs ∧ LibcWorks env externs ∧ StartOk env externs

/-- `GoalOk` under `EnvOkV2`: `NonVacuousV2`, and one representation of the library state, holding no
blocks in the load image (`InitOk`), with `CommonOkV2` and `ApiOkV2` for both AEADs. -/
def GoalOkV2 : Prop :=
  NonVacuousV2 ∧ ∃ Rep : LibRep, InitOk Rep ∧ CommonOkV2 Rep ∧ ApiOkV2 .chacha Rep ∧ ApiOkV2 .xchacha Rep

end AeadNoLeaksBoringssl


