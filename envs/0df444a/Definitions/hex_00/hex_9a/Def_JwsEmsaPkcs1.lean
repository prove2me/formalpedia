-- Prove2me | Definitions.hex_00.hex_9a.Def_JwsEmsaPkcs1
-- name    : JwsEmsaPkcs1
-- status  : Definition
-- author  : @Brian Carpenter
-- created : 2026-12-17T19:55:15.990903+00:00
-- url     : https://prove2.me/theorems/009aa6df-479d-559e-93a1-e8a53e42b5ad
-- title:
--   EMSA-PKCS1-v1_5 and RSASSA-PKCS1-v1_5 sign and verify
-- statement:
--   **EMSA-PKCS1-v1_5 and RSASSA-PKCS1-v1_5 (RFC 8017).** Octet strings are lists of bytes, first octet first. The hash function, the hash's input limit (the "message too long" case) and the DER prefix of the `DigestInfo` structure are parameters; errors of the source are modelled as "no value".
--
--   * $\mathrm{OS2IP}(X)$ is the big-endian value of $X$; $\mathrm{I2OSP}(x,k)$ is the $k$-octet big-endian representation of $x$, or an error when $x\ge 256^k$.
--   * **Encoding** $\mathrm{EMSA\text{-}PKCS1\text{-}v1\_5}(M,\mathrm{emLen})$: if the hash reports "message too long", error. Otherwise $T=\mathrm{prefix}\Vert \mathrm{Hash}(M)$ with length $t$; if $\mathrm{emLen}<t+11$, error; else
--   $$\mathrm{EM}=\texttt{00}\,\Vert\,\texttt{01}\,\Vert\,\texttt{ff}^{\,\mathrm{emLen}-t-3}\,\Vert\,\texttt{00}\,\Vert\,T .$$
--   * **Signing** with a modulus $n$ of octet length $k$ and private exponent $d$: $\mathrm{EM}$ of length $k$, $m=\mathrm{OS2IP}(\mathrm{EM})$, $s=m^d\bmod n$ (error if $m\ge n$), output $\mathrm{I2OSP}(s,k)$.
--   * **Verification** with public exponent $e$: signature of length $k$, $s<n$, $m=s^e\bmod n$, $\mathrm{EM}=\mathrm{I2OSP}(m,k)$, recompute the encoding and compare; "valid", "invalid" or an error.
--
--   Constants for the `DigestInfo` prefixes of SHA-256, SHA-384 and SHA-512 (RFC 8017 note 1 of section 9.2) are included. The octet length of $n$ is the $k$ with $256^{k-1}\le n<256^k$. Only the $(n,d)$ and $(n,e)$ key forms are modelled. Used for JOSE RS256, RS384 and RS512 (RFC 7518 section 3.3). Nothing here concerns key generation, side channels or deployed software.
-- source:
--   RFC 8017 (Moriarty, Kaliski, Jonsson, Rusch, Nov 2016), https://www.rfc-editor.org/rfc/rfc8017.html#section-9.2, section 9.2 (EMSA-PKCS1-v1_5), sections 8.2.1 and 8.2.2 (RSASSA-PKCS1-V1_5-SIGN and -VERIFY), sections 4.1, 4.2, 5.2 (I2OSP, OS2IP, RSASP1, RSAVP1); JOSE use RFC 7518 section 3.3

import Mathlib

/-!
# EMSA-PKCS1-v1_5 and RSASSA-PKCS1-v1_5 (RFC 8017 sections 4.1, 4.2, 5.2, 8.2, 9.2)

Octet strings are `List UInt8`, first octet first.  The hash function, the hash input
limit ("message too long" case of the hash) and the DER prefix of `DigestInfo` are parameters.
Errors of the source are modelled as `none`.
-/

namespace JwsEmsaPkcs1

/-- RFC 8017 section 4.2, OS2IP: big-endian value of an octet string. -/
def os2ip (X : List UInt8) : ℕ := X.foldl (fun acc b => acc * 256 + b.toNat) 0

/-- The `k` low base-256 digits of `x`, most significant first (the list `X_1 ... X_k` of
RFC 8017 section 4.1, step 2 and 3). -/
def digits256 : ℕ → ℕ → List UInt8
  | 0, _ => []
  | k + 1, x => digits256 k (x / 256) ++ [UInt8.ofNat (x % 256)]

/-- RFC 8017 section 4.1, I2OSP: `none` is the error "integer too large". -/
def i2osp (x xLen : ℕ) : Option (List UInt8) :=
  if x < 256 ^ xLen then some (digits256 xLen x) else none

/-- `k` is the length in octets of the modulus `n`: `256^(k-1) ≤ n < 256^k`. -/
def OctetLen (n k : ℕ) : Prop := 256 ^ (k - 1) ≤ n ∧ n < 256 ^ k

/-- RFC 8017 section 9.2, steps 2 to 6, starting from a hash value `H`.
`pfx` is the DER prefix of `DigestInfo` that precedes `H` (note 1 of section 9.2),
so `T = pfx ++ H` and `tLen = T.length`.  `none` is "intended encoded message length
too short" (step 3). -/
def encodeDigest (pfx H : List UInt8) (emLen : ℕ) : Option (List UInt8) :=
  if emLen < (pfx ++ H).length + 11 then none
  else some ([0x00, 0x01] ++ List.replicate (emLen - (pfx ++ H).length - 3) (0xff : UInt8)
    ++ [0x00] ++ (pfx ++ H))

/-- RFC 8017 section 9.2, EMSA-PKCS1-v1_5-ENCODE.  `tooLong M = true` is the case in which
the hash function outputs "message too long" (step 1).  Both errors are `none`. -/
def encode (Hash : List UInt8 → List UInt8) (tooLong : List UInt8 → Bool)
    (pfx : List UInt8) (M : List UInt8) (emLen : ℕ) : Option (List UInt8) :=
  if tooLong M then none else encodeDigest pfx (Hash M) emLen

/-- RFC 8017 section 5.2.1, RSASP1 on canonical representatives.  `none` is
"message representative out of range". -/
def rsasp1 (n d m : ℕ) : Option ℕ := if m < n then some (m ^ d % n) else none

/-- RFC 8017 section 5.2.2, RSAVP1 on canonical representatives.  `none` is
"signature representative out of range". -/
def rsavp1 (n e s : ℕ) : Option ℕ := if s < n then some (s ^ e % n) else none

/-- RFC 8017 section 8.2.1, RSASSA-PKCS1-V1_5-SIGN with private exponent `d`, modulus `n` of
octet length `k`.  `none` stands for any error output of the source. -/
def sign (Hash : List UInt8 → List UInt8) (tooLong : List UInt8 → Bool) (pfx : List UInt8)
    (n d k : ℕ) (M : List UInt8) : Option (List UInt8) :=
  match encode Hash tooLong pfx M k with
  | none => none
  | some EM =>
    match rsasp1 n d (os2ip EM) with
    | none => none
    | some s => i2osp s k

/-- RFC 8017 section 8.2.2, RSASSA-PKCS1-V1_5-VERIFY.  `some true` is "valid signature",
`some false` is "invalid signature", `none` is one of the error outputs
("message too long", "RSA modulus too short"). -/
def verify (Hash : List UInt8 → List UInt8) (tooLong : List UInt8 → Bool) (pfx : List UInt8)
    (n e k : ℕ) (M S : List UInt8) : Option Bool :=
  if S.length ≠ k then some false
  else
    match rsavp1 n e (os2ip S) with
    | none => some false
    | some m =>
      match i2osp m k with
      | none => some false
      | some EM =>
        match encode Hash tooLong pfx M k with
        | none => none
        | some EM' => some (decide (EM = EM'))

/-- DER prefix of `DigestInfo` for SHA-256 (RFC 8017 section 9.2, note 1); `T = pfxSha256 ++ H`. -/
def pfxSha256 : List UInt8 :=
  [0x30, 0x31, 0x30, 0x0d, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x01,
   0x05, 0x00, 0x04, 0x20]

/-- DER prefix of `DigestInfo` for SHA-384 (RFC 8017 section 9.2, note 1). -/
def pfxSha384 : List UInt8 :=
  [0x30, 0x41, 0x30, 0x0d, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x02,
   0x05, 0x00, 0x04, 0x30]

/-- DER prefix of `DigestInfo` for SHA-512 (RFC 8017 section 9.2, note 1). -/
def pfxSha512 : List UInt8 :=
  [0x30, 0x51, 0x30, 0x0d, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x03,
   0x05, 0x00, 0x04, 0x40]

end JwsEmsaPkcs1


