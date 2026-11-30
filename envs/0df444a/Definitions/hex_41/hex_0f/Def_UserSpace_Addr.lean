-- Prove2me | Definitions.hex_41.hex_0f.Def_UserSpace_Addr
-- name    : UserSpace_Addr
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-29T10:14:18.842625+00:00
-- url     : https://prove2.me/theorems/410f76b5-a3bb-4985-a05a-1f467b00288f
-- title:
--   Memory owned by a contract lies below 2^48 — the AArch64 Linux user address space
-- statement:
--   A hypothesis for contracts of AArch64 machine code on the republished DeepMind semantics (bundles `Arm64_*`). It is not from DeepMind: it is written for prove2.me.
--
--   **Why.** The semantics' memory is a flat space of $2^{64}$ byte addresses, and a region of $n$ bytes from $b$ wraps modulo $2^{64}$ (`Arm64.InRegion`). So a contract that bounds no address admits buffers that cross $2^{63}$ or wrap past $2^{64}$. No Linux process has such a buffer: the semantics' own loader rejects any region ending above $2^{48}$ (`Arm64.Process.regionAlignedValid`, bundle `Arm64_Process_Loader`), and its `mmap` maps nothing there (bundle `Arm64_Syscalls_Mm_Mmap`). Code may rely on this: OpenSSL's AArch64 AES-GCM kernels compare input pointers with signed branches, and the contract `AesGcmDebian.publicOk_armv8_aes_gcm_encrypt_decrypt`, which bounded no address, was disproved with an input buffer at $2^{63} - 128$.
--
--   **The definitions.**
--   - `UserSpace.Addr a`: the address $a$ is below $2^{48}$.
--   - `UserSpace.Range a n`: $a + n \le 2^{48}$, as natural numbers, so the $n$ bytes from $a$ neither reach $2^{48}$ nor wrap. It is for an address the contract does not own as memory, such as the base of a placed code block.
--   - `UserSpace.HeapOk h`: every byte of the partial heap $h$ that $h$ owns (`phys`) or whose mapping it reserves (`mapped`) satisfies `Addr`.
--   - `UserSpace.within P`: the separation-logic assertion $P$ on a heap satisfying `HeapOk`.
--   - `UserSpace.Spec.within S`: the contract $S$ with `within` applied to its precondition; its postcondition and its other fields are those of $S$.
--
--   **Use.** State a contract as `Spec.within S`. The bound applies to the heap of the precondition, which is the part of memory the function is given; the caller's frame and the rest of memory are not constrained. A caller can therefore establish it for a callee from the memory it owns itself, also after calling an external function whose contract only preserves the caller's memory. A bound on the whole memory would not survive such a call. `UserSpace.range_of_owns` turns it into the bound on each buffer: a heap satisfying `HeapOk` that owns the $n > 0$ bytes from $b$ has $b + n \le 2^{48}$.
--
--   What it leaves out: pointers whose top byte holds a tag. The semantics translates no address, so a tagged pointer names a different, high address, which `within` excludes. Contracts stated with `within` are about untagged pointers.
-- source:
--   Google DeepMind, code-verification (arm64-semantics), Apache License 2.0, commit 8c8d371f1962ac73435c8eb148678991f5c3470d, a bound for contracts on the semantics' flat 64-bit memory: the bytes a precondition owns lie below 2^48, the limit of the semantics' own loader (Arm64/Trusted/Process/Loader.lean, regionAlignedValid, https://github.com/google-deepmind/code-verification/blob/8c8d371f1962ac73435c8eb148678991f5c3470d/arm64-semantics/Arm64/Trusted/Process/Loader.lean) and mmap; ours, not DeepMind's

import Definitions.hex_1c.hex_27.Def_Arm64_Spec_Hoare

/-!
# Memory owned by a contract lies in the AArch64 Linux user address space

The semantics' memory is a flat space of `2^64` byte addresses, and a region `[base, base + len)`
wraps modulo `2^64` (`InRegion`). A contract that bounds no address therefore admits buffers that
cross `2^63` or wrap past `2^64`. No Linux process has such a buffer: the semantics' loader
(`regionAlignedValid`, bundle `Arm64_Process_Loader`) and `mmap` (bundle `Arm64_Syscalls_Mm_Mmap`)
map nothing at or above `2^48`.

`within P` is `P` with every byte of its heap below `2^48`: the bytes it owns (`phys`) and the bytes
whose mapping it reserves (`mapped`). `Spec.within S` asks that of the precondition of `S`. The bound
is on the precondition's own heap, not on the whole memory, so a caller re-establishes it for a
callee from what it owns.
-/

namespace UserSpace

open Arm64

/-- The address `a` is below `2^48`. -/
def Addr (a : BitVec 64) : Prop :=
  a.toNat < 2 ^ 48

/-- The `n` bytes from `a` end at or below `2^48`, with no wrap: `a.toNat + n ≤ 2^48`. -/
def Range (a : BitVec 64) (n : Nat) : Prop :=
  a.toNat + n ≤ 2 ^ 48

/-- Every byte the heap `h` owns or reserves is below `2^48`. -/
def HeapOk (h : Heap) : Prop :=
  ∀ a, ((h.phys a).isSome = true ∨ h.mapped a = true) → Addr a

/-- `P`, on a heap whose every byte is below `2^48`. -/
def within (P : SepProp) : SepProp :=
  ⟨fun h => P.holds h ∧ HeapOk h⟩

/-- `S` with `within` applied to its precondition; the other fields are those of `S`. -/
def Spec.within {α : Type} (S : Spec α) : Spec α :=
  { S with pre := fun x s0 => UserSpace.within (S.pre x s0) }

end UserSpace


