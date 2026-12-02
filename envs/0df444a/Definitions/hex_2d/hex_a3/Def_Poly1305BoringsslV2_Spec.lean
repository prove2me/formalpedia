-- Prove2me | Definitions.hex_2d.hex_a3.Def_Poly1305BoringsslV2_Spec
-- name    : Poly1305BoringsslV2_Spec
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-02T09:10:52.938229+00:00
-- url     : https://prove2.me/theorems/2da3546d-66b7-523d-916f-bfb8e48d51e8
-- title:
--   Judgments for BoringSSL's Poly1305 at commit 18d1ab4f on AArch64
-- statement:
--   The judgments that the statements about `Poly1305BoringsslV2.boringsslPoly1305Lib` (BoringSSL's `poly1305.cc` at commit `18d1ab4f`, compiled for AArch64) are made of. The contracts themselves are those of the bundle `Poly1305Boringssl_Spec`, which does not depend on the compiled object: the layout of BoringSSL's state and the invariant `StateOk`, `blocksSpec` for the internal block routine, the representation predicates `StateRep`, and `initSpec`, `updateSpec`, `finishSpec` for the three exported functions. That bundle's natural-language statement describes them, with the source lines they come from.
--
--   - `internalOk fnName spec` is `subroutineOk` for a function of `boringsslPoly1305Lib` that is a symbol of the code block but need not be exported (the internal `poly1305_update` is not): `fnName` is a symbol of the code block, and for every placement `pl` under which the library is `Placeable`, `subroutine_ok` holds for the placed program at the address of `fnName` with the contract `spec pl`.
--   - `initOk Rep`, `updateOk Rep`, `finishOk Rep` are `boringsslPoly1305Lib.subroutineOk` of `CRYPTO_poly1305_init`, `CRYPTO_poly1305_update` and `CRYPTO_poly1305_finish` with the contracts `initSpec Rep`, `updateSpec Rep` and `finishSpec Rep`. poly1305.h documents the three functions (lines 30–33, 37–38 and 42–43): “CRYPTO_poly1305_init sets up \`state\` so that it can be used to calculate an authentication tag with the one-time key \`key\`. Note that \`key\` is a one-time key and therefore there is no \`reset' method because that would enable several messages to be authenticated with the same key.” “CRYPTO_poly1305_update processes \`in_len\` bytes from \`in\`. It can be called zero or more times after poly1305_init.” “CRYPTO_poly1305_finish completes the poly1305 calculation and writes a 16 byte authentication tag to \`mac\`.”
--
--   A statement `boringsslPoly1305Lib.subroutineOk "f" spec` (from the `Arm64` bundles) is total correctness of `f` under `spec` for every valid placement of the library, with `f` among the library's exports. For every ghost value, every frame $R$ and every entry state at `f` with a 16-byte-aligned stack pointer whose memory satisfies the precondition separately from $R$, execution terminates. It returns to the link register with the stack pointer and the AAPCS64 callee-saved registers restored, and the memory satisfies the postcondition, again with $R$ separate. Panics, process exits and running out of memory are excluded. Arguments are in `x0`, `x1`, `x2` (AAPCS64).
--
--   These are the definitions of the `Poly1305Boringssl_Spec` bundle with `boringsslPoly1305Lib` the library of `Poly1305BoringsslV2_PlacedObj` in place of the one at commit `f8b3e234`.
-- source:
--   BoringSSL commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), include/openssl/poly1305.h lines 28–45 and crypto/poly1305/poly1305.cc lines 36–56

import Definitions.hex_6f.hex_a5.Def_Poly1305Boringssl_Spec
import Definitions.hex_a0.hex_1f.Def_Poly1305BoringsslV2_PlacedObj

/-!
# Contracts of BoringSSL's Poly1305 at commit 18d1ab4f on AArch64

The judgments of `Poly1305Boringssl` (`internalOk`, `initOk`, `updateOk`, `finishOk`), restated for
the placed library `Poly1305BoringsslV2.boringsslPoly1305Lib`: `crypto/poly1305/poly1305.cc` at
BoringSSL commit 18d1ab4f. The contracts themselves (`Poly1305Boringssl.blocksSpec`,
`initSpec`, `updateSpec`, `finishSpec`), the state layout and `StateOk` are those of the
`Poly1305Boringssl` bundle, which do not depend on the library.
-/

namespace Poly1305BoringsslV2

open Arm64

/-- `Obj.PlacedLib.subroutineOk` for a function of `boringsslPoly1305Lib` that need not be
exported: `fnName` is a symbol of the text block, and for every placement `pl` under which the
library is `Placeable`, `subroutine_ok` holds for the placed program at the address of `fnName`. -/
def internalOk {S α : Type} [ToBaseSpec S α] (fnName : String) (spec : Obj.Placement → S) : Prop :=
  fnName ∈ Poly1305BoringsslV2.boringsslPoly1305Lib.text.symbols.map Prod.fst ∧
  ∀ pl : Obj.Placement, Poly1305BoringsslV2.boringsslPoly1305Lib.Placeable pl →
    subroutine_ok (Poly1305BoringsslV2.boringsslPoly1305Lib.program pl) (Poly1305BoringsslV2.boringsslPoly1305Lib.fnAddr pl fnName)
      (ToBaseSpec.toSpec (spec pl) pl.base)

/-- `CRYPTO_poly1305_init` meets `initSpec Rep` under every placement. -/
def initOk (Rep : Poly1305Boringssl.StateRep) : Prop :=
  Poly1305BoringsslV2.boringsslPoly1305Lib.subroutineOk "CRYPTO_poly1305_init" (fun _ => Poly1305Boringssl.initSpec Rep)

/-- `CRYPTO_poly1305_update` meets `updateSpec Rep` under every placement. -/
def updateOk (Rep : Poly1305Boringssl.StateRep) : Prop :=
  Poly1305BoringsslV2.boringsslPoly1305Lib.subroutineOk "CRYPTO_poly1305_update" (fun _ => Poly1305Boringssl.updateSpec Rep)

/-- `CRYPTO_poly1305_finish` meets `finishSpec Rep` under every placement. -/
def finishOk (Rep : Poly1305Boringssl.StateRep) : Prop :=
  Poly1305BoringsslV2.boringsslPoly1305Lib.subroutineOk "CRYPTO_poly1305_finish" (fun _ => Poly1305Boringssl.finishSpec Rep)

end Poly1305BoringsslV2


