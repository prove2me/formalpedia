-- Prove2me | Definitions.hex_63.hex_11.Def_Arm64V2_Isa
-- name    : Arm64V2_Isa
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-30T22:16:20.985925+00:00
-- url     : https://prove2.me/theorems/6311805c-2bbf-5800-b37a-7bce3167658e
-- title:
--   Arm64 semantics v2 — Arm64.V2.isa: the v2 instruction set
-- statement:
--   Part of semantics v2 of the AArch64 Linux user-process model on prove2.me: the CPU as a parameter (what Linux reports to a process: `AT_HWCAP`, `AT_HWCAP2`, the emulated `MIDR_EL1`), four further instruction groups, and `SIGILL` for an instruction whose capability bit the CPU does not report. New for prove2.me, not part of google-deepmind/code-verification; it extends DeepMind's `Arm64.Trusted` (the `Def_Arm64_*` bundles) without changing it. Source: [Def_Arm64V2_Isa.lean](https://github.com/dbenbenn/arm64-semantics-p2m/blob/44dee51eb6a96ef0e9a9c13b90d17265a1f1a976/Definitions/Def_Arm64V2_Isa.lean); design and the checks behind it (differential tests against qemu-user and Unicorn, capability tables against LLVM and QEMU): the repository's [README](https://github.com/dbenbenn/arm64-semantics-p2m/blob/44dee51eb6a96ef0e9a9c13b90d17265a1f1a976/README.md) and [DESIGN-v2.md](https://github.com/dbenbenn/arm64-semantics-p2m/blob/44dee51eb6a96ef0e9a9c13b90d17265a1f1a976/DESIGN-v2.md).
-- source:
--   dbenbenn/arm64-semantics-p2m, semantics v2 (new for prove2.me; extends google-deepmind/code-verification Arm64.Trusted, Apache License 2.0), https://github.com/dbenbenn/arm64-semantics-p2m/blob/main/Definitions/Def_Arm64V2_Isa.lean

/-
New for prove2.me (semantics v2); not part of upstream google-deepmind/code-verification.
Licensed under the Apache License, Version 2.0, like the rest of this repository.
-/

module

public import Definitions.hex_90.hex_95.Def_Arm64V2_SimdScalar
public import Definitions.hex_5c.hex_02.Def_Arm64V2_SimdElem
public import Definitions.hex_c6.hex_71.Def_Arm64V2_SimdLane
public import Definitions.hex_64.hex_6d.Def_Arm64V2_CryptoSm
public import Definitions.hex_94.hex_f0.Def_Arm64V2_Hoare

/-!
# `Arm64.V2.isa`: the v2 instruction set

The four groups agreed on 2026-11-30, each an `Ext` that decodes only words v1's `Arm64.decode`
rejects, and whose encoding classes are disjoint from each other:

- `simdScalar`: Advanced SIMD scalar shift by immediate, three same, three different,
  two-register miscellaneous, pairwise (`Def_Arm64V2_SimdScalar`);
- `simdElem`: Advanced SIMD vector and scalar x indexed element (`Def_Arm64V2_SimdElem`);
- `simdLane`: Advanced SIMD load/store single structure (`Def_Arm64V2_SimdLane`);
- `cryptoSm`: SM3 and SM4 (`Def_Arm64V2_CryptoSm`).

Statements on v2 use `Arm64.V2.subroutine_ok isa cpu ...` and the other judgments of
`Def_Arm64V2_Hoare` with `E := isa`.
-/

@[expose] public section

namespace Arm64.V2

/-- The v2 instruction set extension. -/
def isa : Ext :=
  (simdScalar.append simdElem).append (simdLane.append cryptoSm)

end Arm64.V2


