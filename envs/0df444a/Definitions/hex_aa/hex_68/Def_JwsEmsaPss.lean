-- Prove2me | Definitions.hex_aa.hex_68.Def_JwsEmsaPss
-- name    : JwsEmsaPss
-- status  : Definition
-- author  : @Brian Carpenter
-- created : 2026-12-17T19:56:49.531877+00:00
-- url     : https://prove2.me/theorems/aa680a13-6641-5bf4-950f-474091fe8601
-- title:
--   EMSA-PSS, MGF1 and RSASSA-PSS sign and verify
-- statement:
--   **EMSA-PSS and RSASSA-PSS (RFC 8017 sections 8.1, 9.1, B.2.1).** Octet strings are lists of bytes. The hash function (output length $h$ octets), the mask generation function, the salt length $s$ and the hash input limit are parameters; the salt itself is an input, and errors of the source are modelled as distinguished results.
--
--   * $\mathrm{emLen}=\lceil \mathrm{emBits}/8\rceil$ and $z=8\,\mathrm{emLen}-\mathrm{emBits}\in\{0,\dots,7\}$ is the number of leftmost bits that are forced to zero.
--   * **EMSA-PSS-ENCODE** $(M,\mathrm{emBits})$: error if $M$ exceeds the input limit; $\mathrm{mHash}=\mathrm{Hash}(M)$; error if $\mathrm{emLen}<h+s+2$; $M'=0^{8}\Vert\mathrm{mHash}\Vert\mathrm{salt}$; $H=\mathrm{Hash}(M')$; $DB=0^{\mathrm{emLen}-s-h-2}\Vert \texttt{01}\Vert\mathrm{salt}$; $\mathrm{maskedDB}=DB\oplus \mathrm{MGF}(H,\mathrm{emLen}-h-1)$ with its $z$ leftmost bits set to zero; $\mathrm{EM}=\mathrm{maskedDB}\Vert H\Vert\texttt{bc}$.
--   * **EMSA-PSS-VERIFY** $(M,\mathrm{EM},\mathrm{emBits})$ follows the fourteen steps of section 9.1.2: it checks the length conditions, the trailer octet $\texttt{bc}$, that the leftmost $z$ bits are zero, unmasks $DB$, checks the zero padding and the $\texttt{01}$ separator, extracts the salt, recomputes $H'$ and answers "consistent" iff $H=H'$.
--   * **MGF1** (B.2.1): the first $\mathrm{maskLen}$ octets of $\mathrm{Hash}(\mathrm{seed}\Vert I2OSP(c,4))$ for $c=0,1,\dots$; error if $\mathrm{maskLen}>2^{32}h$.
--   * **RSASSA-PSS-SIGN and -VERIFY** (8.1.1, 8.1.2) for a modulus $n$ of $\mathrm{modBits}$ bits with $\mathrm{emBits}=\mathrm{modBits}-1$, using canonical representatives $m^d\bmod n$ and $s^e\bmod n$.
--
--   JOSE use: RFC 7518 section 3.5 (PS256, PS384, PS512). Nothing here concerns security of the scheme, salt generation, key generation or implementations.
-- source:
--   RFC 8017 (Moriarty, Kaliski, Jonsson, Rusch, Nov 2016), https://www.rfc-editor.org/rfc/rfc8017.html#section-9.1, sections 9.1.1 (EMSA-PSS-ENCODE), 9.1.2 (EMSA-PSS-VERIFY), 8.1.1 and 8.1.2 (RSASSA-PSS-SIGN, -VERIFY), appendix B.2.1 (MGF1); JOSE use RFC 7518 section 3.5

import Mathlib

/-!
# EMSA-PSS and RSASSA-PSS (RFC 8017 §§8.1, 9.1, B.2.1), as used by JWS PS256/PS384/PS512

Source: IETF RFC 8017 (PKCS #1 v2.2), https://www.rfc-editor.org/rfc/rfc8017.html
 * §8.1.1 RSASSA-PSS-SIGN, §8.1.2 RSASSA-PSS-VERIFY,
 * §9.1.1 EMSA-PSS-ENCODE, §9.1.2 EMSA-PSS-VERIFY,
 * §B.2.1 MGF1, §4.1 I2OSP, §4.2 OS2IP, §5.2.1 RSASP1, §5.2.2 RSAVP1.
JWS parameters: RFC 7518 §3.5 (MGF1 with the same hash, salt length = hash length).

Octet strings are `List UInt8`.  The hash function `Hash` and the mask generation function `MGF`
are ordinary functions `Octets → Octets` and `Octets → ℕ → Octets`; all properties the source
assumes of them (output lengths) are hypotheses of the theorems, not part of these definitions.
The salt of step 4 of EMSA-PSS-ENCODE is an argument (the randomness is not modelled).
`inputLimit` is the hash input limitation of step 1 (`2^61 - 1` for SHA-1).
-/

namespace JwsEmsaPss

/-- An octet string. -/
abbrev Octets := List UInt8

/-- `\xor` of two octet strings (RFC 8017 §2); the RFC only applies it to equal lengths. -/
def xorOct (a b : Octets) : Octets := List.zipWith (fun x y => x ^^^ y) a b

/-- `0x00` repeated `n` times. -/
def zeroOctets (n : ℕ) : Octets := List.replicate n 0

/-! ### Bits of an octet -/

/-- The octet mask that keeps the low `8 - z` bits and clears the leftmost `z` bits
(`z ≥ 8` clears the whole octet; `255 / 2^z` is `0xFF`, `0x7F`, `0x3F`, …, `0x01`, `0`). -/
def lowMask (z : ℕ) : UInt8 := UInt8.ofNat (255 / 2 ^ z)

/-- Set the leftmost `z` bits of an octet to zero. -/
def clearLeft (z : ℕ) (b : UInt8) : UInt8 := b &&& lowMask z

/-- The leftmost `z` bits of an octet are all equal to zero. -/
def leftBitsZero (z : ℕ) (b : UInt8) : Bool := (b &&& ~~~ lowMask z) == 0

/-- Set the leftmost `z` bits of the leftmost octet of a string to zero. -/
def clearLeftHead (z : ℕ) : Octets → Octets
  | [] => []
  | b :: t => clearLeft z b :: t

/-- The leftmost `z` bits of the leftmost octet of a string are all zero. -/
def headLeftBitsZero (z : ℕ) : Octets → Bool
  | [] => true
  | b :: _ => leftBitsZero z b

/-! ### Lengths (RFC 8017 §9.1.1) -/

/-- `emLen = ⌈emBits / 8⌉`. -/
def emLen (emBits : ℕ) : ℕ := (emBits + 7) / 8

/-- The number `8 emLen - emBits ∈ {0,…,7}` of leftmost bits that are zeroed (steps 11 and 6, 9). -/
def zeroBits (emBits : ℕ) : ℕ := 8 * emLen emBits - emBits

/-! ### Integer / octet string conversion (RFC 8017 §4) -/

/-- OS2IP: big-endian value of an octet string. -/
def os2ip (l : Octets) : ℕ := l.foldl (fun acc b => acc * 256 + b.toNat) 0

/-- I2OSP `(x, len)`: the `len` low-order octets of `x`, big-endian (the RFC outputs an error
when `x ≥ 256^len`; callers below check this explicitly). -/
def i2osp : ℕ → ℕ → Octets
  | _, 0 => []
  | x, len + 1 => i2osp (x / 256) len ++ [UInt8.ofNat x]

/-! ### MGF1 (RFC 8017 §B.2.1) -/

/-- `MGF1 (mgfSeed, maskLen)` over the hash `Hash` with output length `hLen`;
`none` is the error "mask too long". -/
def mgf1 (Hash : Octets → Octets) (hLen : ℕ) (seed : Octets) (maskLen : ℕ) : Option Octets :=
  if 2 ^ 32 * hLen < maskLen then none
  else some (((List.range ((maskLen + hLen - 1) / hLen)).flatMap
    (fun counter => Hash (seed ++ i2osp counter 4))).take maskLen)

/-- MGF1 as a total function (the error case is mapped to the empty string; it is never used
under the length hypotheses of the theorems). -/
def mgf1Total (Hash : Octets → Octets) (hLen : ℕ) (seed : Octets) (maskLen : ℕ) : Octets :=
  (mgf1 Hash hLen seed maskLen).getD []

/-! ### EMSA-PSS (RFC 8017 §9.1) -/

/-- Output of EMSA-PSS-ENCODE. -/
inductive EncodeResult
  | ok (em : Octets)
  | messageTooLong
  | encodingError
  deriving DecidableEq

/-- EMSA-PSS-ENCODE `(M, emBits)` with options `Hash`, `MGF`, `sLen`, given the salt of step 4. -/
def encode (Hash : Octets → Octets) (MGF : Octets → ℕ → Octets) (hLen sLen inputLimit : ℕ)
    (M salt : Octets) (emBits : ℕ) : EncodeResult :=
  if inputLimit < M.length then .messageTooLong                                  -- step 1
  else
    let mHash := Hash M                                                          -- step 2
    if emLen emBits < hLen + sLen + 2 then .encodingError                        -- step 3
    else
      let M' := zeroOctets 8 ++ mHash ++ salt                                    -- step 5
      let H := Hash M'                                                           -- step 6
      let PS := zeroOctets (emLen emBits - sLen - hLen - 2)                      -- step 7
      let DB := PS ++ [0x01] ++ salt                                             -- step 8
      let dbMask := MGF H (emLen emBits - hLen - 1)                              -- step 9
      let maskedDB := clearLeftHead (zeroBits emBits) (xorOct DB dbMask)         -- steps 10, 11
      .ok (maskedDB ++ H ++ [0xbc])                                              -- step 12

/-- EMSA-PSS-VERIFY `(M, EM, emBits)`; `true` is "consistent", `false` is "inconsistent".
Specified by the RFC for `EM` of length `emLen emBits`. -/
def verify (Hash : Octets → Octets) (MGF : Octets → ℕ → Octets) (hLen sLen inputLimit : ℕ)
    (M EM : Octets) (emBits : ℕ) : Bool :=
  if inputLimit < M.length then false                                            -- step 1
  else
    let mHash := Hash M                                                          -- step 2
    if emLen emBits < hLen + sLen + 2 then false                                 -- step 3
    else if EM.getLast? ≠ some 0xbc then false                                   -- step 4
    else
      let maskedDB := EM.take (emLen emBits - hLen - 1)                          -- step 5
      let H := (EM.drop (emLen emBits - hLen - 1)).take hLen
      if ¬ (headLeftBitsZero (zeroBits emBits) maskedDB = true) then false       -- step 6
      else
        let dbMask := MGF H (emLen emBits - hLen - 1)                            -- step 7
        let DB := clearLeftHead (zeroBits emBits) (xorOct maskedDB dbMask)       -- steps 8, 9
        let psLen := emLen emBits - hLen - sLen - 2
        if ¬ (DB.take psLen = zeroOctets psLen ∧ DB[psLen]? = some 0x01)
        then false                                                               -- step 10
        else
          let salt := DB.drop (DB.length - sLen)                                 -- step 11
          let M' := zeroOctets 8 ++ mHash ++ salt                                -- step 12
          let H' := Hash M'                                                      -- step 13
          decide (H = H')                                                        -- step 14

/-! ### RSASSA-PSS (RFC 8017 §8.1) -/

/-- Number `k` of octets of a modulus of `modBits` bits. -/
def modOctets (modBits : ℕ) : ℕ := (modBits + 7) / 8

/-- RSASP1 (§5.2.1): `none` is "message representative out of range". -/
def rsasp1 (n d m : ℕ) : Option ℕ := if m < n then some (m ^ d % n) else none

/-- RSAVP1 (§5.2.2): `none` is "signature representative out of range". -/
def rsavp1 (n e s : ℕ) : Option ℕ := if s < n then some (s ^ e % n) else none

/-- RSASSA-PSS-SIGN `(K, M)` with `K = (n, d)`, `modBits` the bit length of `n`;
`none` collects the errors "message too long", "encoding error" and out-of-range. -/
def pssSign (Hash : Octets → Octets) (MGF : Octets → ℕ → Octets) (hLen sLen inputLimit : ℕ)
    (n d modBits : ℕ) (M salt : Octets) : Option Octets :=
  match encode Hash MGF hLen sLen inputLimit M salt (modBits - 1) with
  | .ok em => (rsasp1 n d (os2ip em)).map (fun s => i2osp s (modOctets modBits))
  | _ => none

/-- RSASSA-PSS-VERIFY `((n, e), M, S)`; `true` is "valid signature". -/
def pssVerify (Hash : Octets → Octets) (MGF : Octets → ℕ → Octets) (hLen sLen inputLimit : ℕ)
    (n e modBits : ℕ) (M S : Octets) : Bool :=
  if S.length ≠ modOctets modBits then false                                     -- step 1
  else
    match rsavp1 n e (os2ip S) with                                              -- step 2a, 2b
    | none => false
    | some m =>
      if 256 ^ emLen (modBits - 1) ≤ m then false                                -- step 2c
      else verify Hash MGF hLen sLen inputLimit M (i2osp m (emLen (modBits - 1))) (modBits - 1)

end JwsEmsaPss


