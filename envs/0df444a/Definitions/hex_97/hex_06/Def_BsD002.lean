-- Prove2me | Definitions.hex_97.hex_06.Def_BsD002
-- name    : BsD002
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-02T08:15:38.689485+00:00
-- url     : https://prove2.me/theorems/97065cf9-ad81-569b-821c-bdf1f812544b
-- title:
--   Definitions bundle BsD002
-- statement:
--   A definitions bundle of the split of the formal proof of `AesGcmDebianAll.publicOk_ossl_bsaes_ctr32_encrypt_blocks`, carved for this platform from the Lean development *Machine-code proof of ossl_bsaes_ctr32_encrypt_blocks (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library, bit-sliced NEON AES-CTR) against its GCTR contract on semantics v2 (onCpu BaseCpu (bsCtrSpec (128 Nr - 16)))* by the submitter, written with Claude (bit-sliced circuit = FIPS 197 AES, machine walks of _bsaes_encrypt8_alt, _bsaes_key_convert and the CTR driver). The declarations and their proofs are that development's. It formalizes the milestone AesGcmDebianAll.publicOk_ossl_bsaes_ctr32_encrypt_blocks of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 10 declarations of that development: 10 definitions. The definitions and types are `AesGcmDebianAll.Bs.checkL`, `AesGcmDebianAll.Bs.checkM`, `AesGcmDebianAll.Bs.initT`, `AesGcmDebianAll.Bs.tOp`, `AesGcmDebianAll.Bs.tRun`, `AesGcmDebianAll.CaesKey.W`, `AesGcmDebianAll.CaesKey.kfold`, `AesGcmDebianAll.CaesKey.kstep`, `AesGcmDebianAll.CaesKey.kw0`, `AesGcmDebianAll.CaesKey.temp`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Bsaes.MathL`, `Bsaes.MathM`, `Bsaes.MathS`, `CaesMath.KeyMath`.
--
--   **Imports.** It imports the published bundles `Def_AesGcmDebian_Ref` and `Def_AesGcmDebian_Spec`; the bundles `BsD000` and `BsD001` of this split.
--
--   **Imported by** (directly, in this split): the proofs of `AesGcmDebianAll.Bs.Main.big_loop_bs`, `AesGcmDebianAll.Bs.e8run_correct_bs`, `AesGcmDebianAll.Bs.layerL_pf_bs`, `AesGcmDebianAll.Bs.rnd_last_bs`, `AesGcmDebianAll.Bs.rnd_mid_bs` and `AesGcmDebianAll.publicOk_ossl_bsaes_ctr32_encrypt_blocks`.
-- source:
--   the submitter, written with Claude (bit-sliced circuit = FIPS 197 AES, machine walks of _bsaes_encrypt8_alt, _bsaes_key_convert and the CTR driver), Machine-code proof of ossl_bsaes_ctr32_encrypt_blocks (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library, bit-sliced NEON AES-CTR) against its GCTR contract on semantics v2 (onCpu BaseCpu (bsCtrSpec (128 Nr - 16))); after the milestone AesGcmDebianAll.publicOk_ossl_bsaes_ctr32_encrypt_blocks of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU; definitions carved from that development

import Mathlib.Tactic.IntervalCases
import Definitions.hex_76.hex_0a.Def_AesGcmDebian_Ref
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_78.hex_c0.Def_BsD000
import Definitions.hex_3f.hex_94.Def_BsD001

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MathL
/-! # `layerL_pf`: un-bit-slice and the last round key -/

set_option autoImplicit false

namespace AesGcmDebianAll.Bs

open AesGcmDebian AesGcmDebian.Fips197

def checkL : Bool :=
  let S := symRun segL initL
  (List.range 8).all fun r => (List.range 128).all fun i => decide (gt S (outReg r) i = some (EL r i))

end AesGcmDebianAll.Bs
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MathM
/-! # `layerM_pf`: MixColumns on the planes -/

set_option autoImplicit false

namespace AesGcmDebianAll.Bs

open AesGcmDebian AesGcmDebian.Fips197

def checkM : Bool :=
  let S := symRun segM initM
  ((List.range 8).all fun j => (List.range 128).all fun i => decide (gt S j i = some (EM j i))) &&
  (List.range 128).all fun i => decide (gt S 28 i = some (2 ^ (4096 + i)))

end AesGcmDebianAll.Bs
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MathS
attribute [-instance] _root_.AesGcmDebianAll.Bs.E8.instDecidableEqVOp
/-! # `layerS_pf`: the S-box gates, by truth tables

`segS` only uses bitwise operations, so at every bit position the registers are Boolean
functions of the eight input bits at that position; we track them as 256-bit truth tables. -/

set_option autoImplicit false

namespace AesGcmDebianAll.Bs

open AesGcmDebian AesGcmDebian.Fips197

def tOp (S : TSt) : VOp → TSt
  | .eor d n m => S.set d (o2 (· ^^^ ·) (tget S n) (tget S m))
  | .and_ d n m => S.set d (o2 (· &&& ·) (tget S n) (tget S m))
  | .orr d n m => S.set d (o2 (· ||| ·) (tget S n) (tget S m))
  | .bsl d n m => S.set d (o3 (fun dd nn mm => ((nn ^^^ mm) &&& dd) ^^^ mm) (tget S d) (tget S n) (tget S m))
  | op => S.set op.dst none

def tRun (ops : List VOp) (S : TSt) : TSt := ops.foldl tOp S

def initT : TSt := (List.range 32).map fun n => if n < 8 then some (ttv n) else none

end AesGcmDebianAll.Bs
end

section
-- module Solutions.AesGcmDebianAllBsC.CaesMath.KeyMath
/-! # AES key expansion: FIPS 197 `KEYEXPANSION` word by word, and OpenSSL's register steps -/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace AesGcmDebianAll.CaesKey

open AesGcmDebian.Fips197

/-- The temporary word of Algorithm 2 for index `i`. -/
def temp (nk i : Nat) (prev : Word) : Word :=
  if i % nk = 0 then xorBytes (subWord (rotWord prev)) (rcon (i / nk))
  else if 6 < nk ∧ i % nk = 4 then subWord prev
  else prev

def kstep (nk : Nat) (w : List Word) (k : Nat) : List Word :=
  w ++ [xorBytes (w.getD (nk + k - nk) []) (temp nk (nk + k) (w.getLastD []))]

def kw0 (key : List (BitVec 8)) : List Word :=
  (List.range (key.length / 4)).map fun i => (key.drop (4 * i)).take 4

def kfold (key : List (BitVec 8)) (n : Nat) : List Word :=
  (List.range n).foldl (kstep (key.length / 4)) (kw0 key)

/-- Word `i` of the expanded key (independent of how far the fold has run). -/
def W (key : List (BitVec 8)) (i : Nat) : Word := (kfold key i).getD i []

end AesGcmDebianAll.CaesKey
end


