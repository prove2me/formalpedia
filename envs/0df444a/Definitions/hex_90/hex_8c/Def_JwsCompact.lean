-- Prove2me | Definitions.hex_90.hex_8c.Def_JwsCompact
-- name    : JwsCompact
-- status  : Definition
-- author  : @Brian Carpenter
-- created : 2026-12-18T17:06:23.757517+00:00
-- url     : https://prove2.me/theorems/908c706b-baf1-5e91-92cd-52baf8c26983
-- title:
--   JWS Compact Serialization: unpadded base64url, strict decoding, signing input and parsing
-- statement:
--   **JWS Compact Serialization and base64url.** Octets are bytes, the integers $0,\dots,255$ (type `Fin 256`); text is a list of characters. A *symbol* is an integer $0,\dots,63$. The alphabet is the list of the 64 characters `A`–`Z`, `a`–`z`, `0`–`9`, `-`, `_` in this order (RFC 4648 §5, Table 2); the character of symbol $i$ is the $i$-th entry (counting from $0$), and `symOf` sends a character to the first symbol whose character it is, or to nothing if the character is not in the alphabet (in particular for `=`, `.`, `+`, `/` and whitespace). The 64 entries are distinct, so `symOf` inverts `charOf`.
--
--   **Encoding.** Write $a,b,c$ for bytes. `encodeSyms` reads the octets three at a time. A full group $(a,b,c)$ gives the four symbols
--   $$\lfloor a/4\rfloor,\quad 16\,(a \bmod 4)+\lfloor b/16\rfloor,\quad 4\,(b \bmod 16)+\lfloor c/64\rfloor,\quad c \bmod 64 .$$
--   A final group of two bytes $(a,b)$ gives the three symbols $\lfloor a/4\rfloor,\ 16(a\bmod 4)+\lfloor b/16\rfloor,\ 4(b\bmod 16)$, and a final single byte $a$ gives the two symbols $\lfloor a/4\rfloor,\ 16(a\bmod 4)$. The empty list gives the empty list. `encode` applies `charOf` to every symbol, so $n$ octets give $\lceil 4n/3\rceil$ characters and no padding character `=` is ever written (RFC 7515 §2: trailing `=` omitted; the encoding of the empty octet string is the empty string).
--
--   **Strict decoding.** `symsOf` turns a string into its symbols, or fails if some character is outside the alphabet. `decodeSyms` reads the symbols four at a time. A full group $(w,x,y,z)$ gives the three bytes $4w+\lfloor x/16\rfloor,\ 16(x\bmod 16)+\lfloor y/4\rfloor,\ 64(y\bmod 4)+z$ (each is at most 255), followed by the decoding of the rest, and fails if the rest fails. If exactly three symbols remain, $(w,x,y)$ gives the two bytes $4w+\lfloor x/16\rfloor,\ 16(x\bmod 16)+\lfloor y/4\rfloor$ provided $y \bmod 4=0$, and fails otherwise. If exactly two remain, $(w,x)$ gives the one byte $4w+\lfloor x/16\rfloor$ provided $x\bmod 16=0$, and fails otherwise. If exactly one symbol remains it fails. No symbols give no bytes. `decode` is `symsOf` followed by `decodeSyms`. Hence `decode` rejects a character outside the alphabet (RFC 4648 §3.3), a length that is $1 \bmod 4$ (RFC 7515 Appendix C), and a final group whose unused low bits are not zero (RFC 4648 §3.5 permits a decoder to reject these).
--
--   **Serialization.** For header octets $h$, payload octets $p$ and signature octets $s$:
--   $$\mathrm{signingInput}(h,p)=\mathrm{encode}(h)\,\Vert\,\texttt{.}\,\Vert\,\mathrm{encode}(p),\qquad \mathrm{compact}(h,p,s)=\mathrm{signingInput}(h,p)\,\Vert\,\texttt{.}\,\Vert\,\mathrm{encode}(s),$$
--   which are the JWS Signing Input and the JWS Compact Serialization of RFC 7515 §2, §5.1 (steps 5 and 8) and §7.1. The header is given as the octets of its UTF-8 text; UTF-8 and JSON are not modelled.
--
--   **Parsing.** `parse t` drops from $t$ the longest prefix without a period and requires a period next; then does the same on the remainder and again requires a period next. The three parts are the text before the first period, the text between the first and second periods, and everything after the second period. `parse` decodes them with the strict decoder and returns the three octet strings, or fails if there are fewer than two periods or any part fails to decode. A third period in the last part makes the decoder fail, since `.` is not in the alphabet. The string `..` parses to three empty octet strings, and `compact [] [] []` is `..`.
--
--   **Not modelled:** UTF-8, JSON and the JOSE header parameters, any signature or MAC algorithm, the JWS JSON Serialization, and a lenient decoder.
-- source:
--   RFC 7515 (Jones, Bradley, Sakimura, May 2015), https://www.rfc-editor.org/rfc/rfc7515.html, section 2 (Base64url Encoding, JWS Signing Input), section 5.1 steps 4 to 8, section 7.1 (JWS Compact Serialization), Appendix C (length mod 4 is 1 is malformed); RFC 4648 (Josefsson, Oct 2006), https://www.rfc-editor.org/rfc/rfc4648.html, section 3.3 (reject non-alphabet characters), section 3.5 (canonical encoding), section 5 (URL and filename safe alphabet, Table 2)

import Mathlib

/-!
# JWS Compact Serialization: base64url without padding and the three-part string

Sources: RFC 7515 (JSON Web Signature) section 2 (Base64url Encoding, JWS Signing Input),
section 5.1 steps 4 to 8 (signing input and compact serialization), section 7.1 (JWS Compact
Serialization), Appendix C (a base64url string whose length mod 4 is 1 is malformed);
RFC 4648 section 5 (the URL and filename safe alphabet, Table 2), section 3.3 (a decoder MUST
reject characters outside the alphabet), section 3.5 (canonical encoding: the unused pad bits
are zero, and a decoder MAY reject an encoding whose pad bits are not zero).

Octet strings are lists of bytes `Fin 256`; text is a list of characters.  The JSON header is
taken as its UTF-8 octets, so UTF-8 itself is not modelled.

`encode` is base64url without padding: every three bytes become four symbols and a final group
of one or two bytes becomes two or three symbols; a symbol is an index `0..63` of the alphabet
`A-Z a-z 0-9 - _`.  `decode` is a strict decoder: it rejects a character outside the alphabet
(this includes `=` and `.`), a length that is `1 mod 4`, and a final group whose unused low bits
are not zero.  Strictness in the last point is a modelling choice that RFC 4648 section 3.5
allows; a lenient decoder would accept several strings for the same octets.

`signingInput h p` is `BASE64URL(h) || '.' || BASE64URL(p)` (RFC 7515 section 2).
`compact h p s` is `BASE64URL(h) || '.' || BASE64URL(p) || '.' || BASE64URL(s)`
(RFC 7515 sections 5.1 step 8 and 7.1).  `parse` takes a string apart at its first two periods
and decodes the three parts; it fails if the string does not have exactly two periods or if a
part is not a strict base64url string.

Not modelled: UTF-8, JSON, the JOSE header parameters, the signature algorithms, the JWS JSON
Serialization, and the empty protected header of that serialization.
-/

namespace JwsCompact

/-- A byte. -/
abbrev Byte := Fin 256

/-- The base64url alphabet (RFC 4648 section 5, Table 2), in the order of the symbol values
`0..63`: `A-Z`, `a-z`, `0-9`, `-`, `_`. -/
def alphabet : List Char :=
  ['A', 'B', 'C', 'D', 'E', 'F', 'G', 'H', 'I', 'J', 'K', 'L', 'M',
   'N', 'O', 'P', 'Q', 'R', 'S', 'T', 'U', 'V', 'W', 'X', 'Y', 'Z',
   'a', 'b', 'c', 'd', 'e', 'f', 'g', 'h', 'i', 'j', 'k', 'l', 'm',
   'n', 'o', 'p', 'q', 'r', 's', 't', 'u', 'v', 'w', 'x', 'y', 'z',
   '0', '1', '2', '3', '4', '5', '6', '7', '8', '9', '-', '_']

/-- The character of a symbol value. -/
def charOf (i : Fin 64) : Char := alphabet.getD i.val 'A'

/-- The symbol value of a character, or `none` for a character outside the alphabet. -/
def symOf (c : Char) : Option (Fin 64) := (List.finRange 64).find? (fun i => charOf i == c)

/-- The symbol `n mod 64`. -/
def sym (n : ℕ) : Fin 64 := Fin.ofNat 64 n

/-- The byte `n mod 256`. -/
def byteOf (n : ℕ) : Byte := Fin.ofNat 256 n

/-- Base64url encoding without padding, as symbol values: three bytes give four symbols, a
final group of two bytes gives three symbols and of one byte gives two symbols. -/
def encodeSyms : List Byte → List (Fin 64)
  | a :: b :: c :: rest =>
      sym (a.val / 4) :: sym ((a.val % 4) * 16 + b.val / 16) ::
        sym ((b.val % 16) * 4 + c.val / 64) :: sym (c.val % 64) :: encodeSyms rest
  | [a, b] => [sym (a.val / 4), sym ((a.val % 4) * 16 + b.val / 16), sym ((b.val % 16) * 4)]
  | [a] => [sym (a.val / 4), sym ((a.val % 4) * 16)]
  | [] => []

/-- Strict decoding of symbol values: four symbols give three bytes; a final group of three
symbols gives two bytes and needs its last two bits to be zero; a final group of two symbols
gives one byte and needs its last four bits to be zero; a single final symbol is rejected. -/
def decodeSyms : List (Fin 64) → Option (List Byte)
  | w :: x :: y :: z :: rest =>
      (decodeSyms rest).map fun r =>
        byteOf (w.val * 4 + x.val / 16) :: byteOf ((x.val % 16) * 16 + y.val / 4) ::
          byteOf ((y.val % 4) * 64 + z.val) :: r
  | [w, x, y] =>
      if y.val % 4 = 0 then
        some [byteOf (w.val * 4 + x.val / 16), byteOf ((x.val % 16) * 16 + y.val / 4)]
      else none
  | [w, x] => if x.val % 16 = 0 then some [byteOf (w.val * 4 + x.val / 16)] else none
  | [_] => none
  | [] => some []

/-- Symbol values of a string, or `none` if some character is outside the alphabet. -/
def symsOf : List Char → Option (List (Fin 64))
  | [] => some []
  | c :: cs => (symOf c).bind fun i => (symsOf cs).map (i :: ·)

/-- `BASE64URL(bs)` of RFC 7515 section 2: base64url of the octets without padding. -/
def encode (bs : List Byte) : List Char := (encodeSyms bs).map charOf

/-- Strict base64url decoding. -/
def decode (s : List Char) : Option (List Byte) := (symsOf s).bind decodeSyms

/-- The JWS Signing Input `BASE64URL(header) || '.' || BASE64URL(payload)`
(RFC 7515 section 2 and section 5.1 step 5; the characters are ASCII). -/
def signingInput (hdr pay : List Byte) : List Char := encode hdr ++ '.' :: encode pay

/-- The JWS Compact Serialization
`BASE64URL(header) || '.' || BASE64URL(payload) || '.' || BASE64URL(signature)`
(RFC 7515 section 5.1 step 8 and section 7.1). -/
def compact (hdr pay sig : List Byte) : List Char := signingInput hdr pay ++ '.' :: encode sig

/-- Taking a string apart at its first two periods and decoding the three parts.  A third period
in the last part makes `decode` fail, since `.` is not in the alphabet. -/
def parse (t : List Char) : Option (List Byte × List Byte × List Byte) :=
  match t.dropWhile (· != '.') with
  | '.' :: rest1 =>
      match rest1.dropWhile (· != '.') with
      | '.' :: rest2 =>
          (decode (t.takeWhile (· != '.'))).bind fun hdr =>
          (decode (rest1.takeWhile (· != '.'))).bind fun pay =>
          (decode rest2).map fun sig => (hdr, pay, sig)
      | _ => none
  | _ => none

end JwsCompact


