-- Prove2me | Definitions.hex_42.hex_bb.Def_AesGcmDebian_IomBridge
-- name    : AesGcmDebian_IomBridge
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-28T15:48:00.938116+00:00
-- url     : https://prove2.me/theorems/42bb6868-1fcc-5a2a-9470-5791f817f081
-- title:
--   Byte strings as bit strings, and AES as a block function, for the bridge to Iwata–Ohashi–Minematsu's GCM
-- statement:
--   The two maps under which SP 800-38D's GCM with AES (bundle `AesGcmDebian_Ref`, on byte strings) is compared with GCM-ℰ and GCM-𝒟 of Iwata, Ohashi and Minematsu, *Breaking and Repairing GCM Security Proofs* (CRYPTO 2012, [doi:10.1007/978-3-642-32009-5_3](https://doi.org/10.1007/978-3-642-32009-5_3); bundle `IOM_GCM`, on bit strings, `IOM.Bits = List Bool`, `IOM.Block = BitVec 128`).
--   - `bitsOfBytes bs` is the bit string of the byte string `bs`: the bytes in order, each byte's eight bits most significant first. This is the usual reading of a byte string as a bit string, a byte's most significant bit leftmost; SP 800-38D's own examples (§6.1) are bit strings and fix no byte order, and the bundle `AesGcmDebian_Ref` uses the same convention for blocks (`blockOfBytes`).
--   - `aesBlock key X` is AES under `key` as a function on 128-bit blocks: the block's 16 bytes, leftmost first (`Sp80038D.bytesOfBlock`), encrypted by `Fips197.encrypt key`, and read back as a block (`blockOfBytes`). It is the block cipher $E = \mathrm{CIPH}_K$ that IOM's GCM takes as a parameter. It is AES only for a key of 16, 24 or 32 bytes; the milestone that uses it assumes `Fips197.KeyLenOk`.
--
--   Source: SP 800-38D, §7.1, Algorithm 4, p. 15, whose prerequisite is an “approved block cipher CIPH with a 128-bit block size”; IOM, Fig. 1 (GCM-ℰ and GCM-𝒟 for a block cipher $E$).
-- source:
--   M. Dworkin, Recommendation for Block Cipher Modes of Operation: Galois/Counter Mode (GCM) and GMAC, NIST SP 800-38D, November 2007 (https://doi.org/10.6028/NIST.SP.800-38D), §7.1, Algorithm 4 (p. 15), and T. Iwata, K. Ohashi, K. Minematsu, Breaking and Repairing GCM Security Proofs, CRYPTO 2012, Fig. 1 (https://doi.org/10.1007/978-3-642-32009-5_3)

import Definitions.hex_76.hex_0a.Def_AesGcmDebian_Ref
import Definitions.hex_98.hex_24.Def_IOM_GCM

/-!
# From SP 800-38D's byte strings to Iwata–Ohashi–Minematsu's bit strings

The two maps under which NIST SP 800-38D's GCM-AE and GCM-AD with AES (bundle `AesGcmDebian_Ref`)
are compared with GCM-ℰ and GCM-𝒟 of Iwata, Ohashi and Minematsu (bundle `IOM_GCM`): a byte string
as a bit string, and AES under a key as a block function.
-/

namespace AesGcmDebian

/-- The bit string of a byte string, each byte's most significant bit first. -/
def bitsOfBytes (bs : List (BitVec 8)) : IOM.Bits :=
  bs.flatMap fun b => List.ofFn fun i : Fin 8 => b.getMsbD i

/-- AES (FIPS 197) under `key` as a function on 128-bit blocks, bytes taken big-endian. -/
def aesBlock (key : List (BitVec 8)) (X : IOM.Block) : IOM.Block :=
  Sp80038D.blockOfBytes (Fips197.encrypt key (Sp80038D.bytesOfBlock X))

end AesGcmDebian


