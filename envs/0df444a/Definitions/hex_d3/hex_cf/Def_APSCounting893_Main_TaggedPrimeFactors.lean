-- Prove2me | Definitions.hex_d3.hex_cf.Def_APSCounting893_Main_TaggedPrimeFactors
-- name    : APSCounting893_Main_TaggedPrimeFactors
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T07:40:02.433159+00:00
-- url     : https://prove2.me/theorems/d3cff05b-da92-5aff-bbfe-a69f48567178
-- title:
--   A shared factor family for input bits and prime products
-- statement:
--   This tagged family combines three kinds of factors: values from an original integer family $F$, odd prime factors within a specified bound (with one optional excluded prime), and a single Boolean factor carrying a query to the bit language of $F$. In the carry mode, every factor except index zero is one, so the product modulo two is exactly the carried bit.
--   The associated domain map embeds a bit query $q$ as a carry-mode product input with modulus two:
--   $$
--   \operatorname{Copy}(q)=(\text{carry mode},q,2).
--   $$
--   This organization permits one short-valued residue oracle to retain earlier bit queries while also supplying new prime-product data. It is an auxiliary encoding for the uniform CRT construction; it assumes no primality, logarithm, or APS oracle.
-- source:
--   Hesse, Allender and Barrington, Uniform Constant-Depth Threshold Circuits for Division and Iterated Multiplication, JCSS 65(4), 2002, author manuscript Section 4, Steps 1–3 and Lemma 4.1, pp. 9–10, https://www.cs.rutgers.edu/~allender/papers/division.pdf. Tagged inputs and the carry interface are auxiliary uniform encodings for this CRT algorithm, used in Agarwal, Hari, Pandey and Shukla, submission #893, Theorem 6.4, pp. 25–26.

import Definitions.hex_70.hex_a7.Def_APSCounting893_Main_ImplicitPrimeProducts
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Cslib.BitString
def taggedFactorOriginalSource (z : Word) : Word :=
  Turing.MultiTapeTM.frame (Turing.MultiTapeTM.unframe z).tail++Turing.MultiTapeTM.dropFrame z

def taggedFactorPayload (z : Word) : Word := (Turing.MultiTapeTM.unframe z).tail.tail

def taggedFactorPrimeAllowed (z : Word) : Prop :=
  let p := ofBits (Turing.MultiTapeTM.dropFrame z)
  let payload := taggedFactorPayload z
  p.Prime ∧ p≠2 ∧ p ≤ ofBits (Turing.MultiTapeTM.unframe payload) ∧
    p≠ofBits (Turing.MultiTapeTM.dropFrame payload)

noncomputable def taggedFactorFamily (F : Word → ℕ) (z : Word) : ℕ :=
  open Classical in
  let ctx := Turing.MultiTapeTM.unframe z
  let i := ofBits (Turing.MultiTapeTM.dropFrame z)
  if ctx.headD false then
    if ctx.tail.headD false then
      if i=0 then if NaturalBitLanguage F (taggedFactorPayload z) then 1 else 0 else 1
    else if taggedFactorPrimeAllowed z then i else 1
  else F (taggedFactorOriginalSource z)

def carriedFactorBitDomain (q : Word) : Word := pairWord (true::true::q) (2 : ℕ).bits
end APSCounting893.Main


