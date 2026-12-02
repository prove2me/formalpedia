-- Prove2me | Definitions.hex_57.hex_76.Def_AesGcmDebianAll_GhashWordWitness
-- name    : AesGcmDebianAll_GhashWordWitness
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-02T10:54:47.60515+00:00
-- url     : https://prove2.me/theorems/5776c50d-515f-576a-969d-1547962193fa
-- title:
--   A GCM128_CONTEXT representation meeting the every-CPU gcm128 contracts, and a placement of the library (witnesses of AesGcmDebianAll.exists_gcmOk and exists_placement_hooks)
-- statement:
--   Names for objects whose existence two Proved statements of the mission on AES-GCM in Debian's OpenSSL 3.5.9 AArch64 object code assert.
--
--   - `AesGcmDebianAll.GhashWordWitness.witnessRep` is a representation predicate for `GCM128_CONTEXT` (`GcmRep`) with `GcmOk`, the every-CPU contracts of the `gcm128.c` functions, chosen from `AesGcmDebianAll.exists_gcmOk`.
--   - `AesGcmDebianAll.GhashWordWitness.witnessPl` is a placement of the library, chosen from `AesGcmDebianAll.exists_placement_hooks` for the CPU whose `hwcap`, `hwcap2` and `midr` are all $0$. By that statement there are hooks with which this placement satisfies `EnvOk`.
--
--   Each is chosen with `Classical.choose`, so the bundle imports the two statements, and the properties above hold by `Classical.choose_spec`. The bundle exists so that a disproof, which may import definitions but not theorems, can refer to these objects.
-- source:
--   Witnesses of the prove2.me statements AesGcmDebianAll.exists_gcmOk and AesGcmDebianAll.exists_placement_hooks (mission: AES-GCM in Debian OpenSSL 3.5.9 AArch64 on every CPU), Debian OpenSSL 3.5.9-1~deb13u1 (arm64), libssl-dev_3.5.9-1~deb13u1_arm64.deb, libcrypto.a

import Theorems.hex_c5.hex_8d.Thm_AesGcmDebianAll_exists_gcmOk
import Theorems.hex_be.hex_93.Thm_AesGcmDebianAll_exists_placement_hooks

/-!
# Witnesses for the `gcm128` contracts and their environment

Names for objects whose existence is proved: a representation of `GCM128_CONTEXT` meeting the
`gcm128` contracts (`AesGcmDebianAll.exists_gcmOk`), and a placement of the library for which hooks
satisfying `EnvOk` exist (`AesGcmDebianAll.exists_placement_hooks`, for the CPU reporting no
capabilities).
-/

namespace AesGcmDebianAll.GhashWordWitness

/-- A representation predicate for `GCM128_CONTEXT` with `GcmOk`, chosen from `exists_gcmOk`. -/
noncomputable def witnessRep : GcmRep :=
  Classical.choose exists_gcmOk

/-- A placement of the library, chosen from `exists_placement_hooks` for the CPU with
`hwcap = hwcap2 = midr = 0`. -/
noncomputable def witnessPl : Arm64.Obj.Placement :=
  Classical.choose (exists_placement_hooks ⟨0, 0, 0⟩)

end AesGcmDebianAll.GhashWordWitness


