-- Prove2me | Definitions.hex_d0.hex_fd.Def_APSCounting893_Main_ExtendedCRTQueryEncoding
-- name    : APSCounting893_Main_ExtendedCRTQueryEncoding
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T11:01:20.668636+00:00
-- url     : https://prove2.me/theorems/d0fdede6-e102-5156-a5cf-457ebb9fed94
-- title:
--   Binary headers and oracle queries for extended CRT data
-- statement:
--   An extended CRT data header encodes a word $w$ and nonnegative integers $B,q,p$ by nested self-delimiting framing:
--   $$
--   \operatorname{header}(w,B,q,p)=\operatorname{pair}\bigl(w,\operatorname{pair}(B,\operatorname{pair}(q,p))\bigr).
--   $$
--   The scalar components use binary digits. Total projection functions recover the word, the old basis bound, the optional new prime, and the selected modulus on canonical headers.
--
--   The oracle-query language interprets two leading bits as a positive membership query, a negative membership query, or a Boolean constant. This interface lets the uniform CRT construction use one underlying integer graph while expressing its residue and membership checks.
--
--   **Formalization Note** The framing and query tags are the finite binary representation used to implement the CRT data in the source; they impose no extra arithmetic promise on the represented integers.
-- source:
--   Hesse, Allender and Barrington, Uniform Constant-Depth Threshold Circuits for Division and Iterated Multiplication, JCSS 65(4), 2002, Section 4, Lemmas 4.3–4.4, pp. 9–10, https://www.cs.rutgers.edu/~allender/papers/division.pdf. Binary interface for the source CRT representations and oracle-based implicit computation in Agarwal–Hari–Pandey–Shukla submission #893, Theorem 6.4.

import Definitions.hex_08.hex_80.Def_APSCounting893_Main_ExtendedCRTPrimeProducts
import Definitions.hex_90.hex_b4.Def_APSCounting893_Main_OracleProofPrimitives
import Definitions.hex_3a.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Frame_Basic
import Definitions.hex_49.hex_b4.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Nat_Words
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM

def oracleQueryLanguage (A : Language) : Language
  | false::false::rest => A rest
  | false::true::rest => ¬ A rest
  | true::b::_ => b=true
  | _ => False

def extendedQueryWord (z : Word) : Word := Turing.MultiTapeTM.unframe z
def extendedQueryBound (z : Word) : ℕ := ofBits (Turing.MultiTapeTM.unframe (Turing.MultiTapeTM.dropFrame z))
def extendedQueryExtra (z : Word) : ℕ :=
  ofBits (Turing.MultiTapeTM.unframe (Turing.MultiTapeTM.dropFrame (Turing.MultiTapeTM.dropFrame z)))
def extendedQueryModulus (z : Word) : ℕ :=
  ofBits (Turing.MultiTapeTM.dropFrame (Turing.MultiTapeTM.dropFrame (Turing.MultiTapeTM.dropFrame z)))
def extendedQueryDataWord (w : Word) (B q p : ℕ) : Word := pairWord w (pairWord B.bits (pairWord q.bits p.bits))

end APSCounting893.Main


