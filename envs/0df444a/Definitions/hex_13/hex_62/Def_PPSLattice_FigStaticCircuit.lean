-- Prove2me | Definitions.hex_13.hex_62.Def_PPSLattice_FigStaticCircuit
-- name    : PPSLattice_FigStaticCircuit
-- status  : Definition
-- author  : @studer
-- created : 2026-12-08T21:20:56.626456+00:00
-- url     : https://prove2.me/theorems/13625f13-0228-55e7-902b-89f7926c8a16
-- title:
--   The two-gate circuit for the static prefix of Figure 1
-- statement:
--   A Figure 1 parameter word determines the static output prefix $(c,P)$, where the randomness supplied with the parameters is used in the encoding from Remark 4.9. This module decodes the fields used by that prefix and builds a two-gate NAND circuit whose output wires encode the prefix as constants. The decoding function is total on bit strings.
-- source:
--   Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices, STOC 2027 submission #1347 (manuscript sha256 7f9c493f…), Figure 1 and Remark 4.9, p.22; Claim 4.11, p.22.

import Definitions.hex_09.hex_18.Def_PPSLattice_FigParts

set_option autoImplicit false
open QAlgorithms.Complexity

namespace PPSLattice

def figStaticPrefixFromFields (lam N n q : ℕ) (A s e P : Str) (i : ℕ)
    (r : List ℕ) : Str :=
  let wd := Nat.clog 2 q
  let m := n * wd
  figPreOut q n m N lam
    (decMat q n (Nat.clog 2 N * m) A) (decVec q wd n s)
    (decVec q wd (Nat.clog 2 N * m) e) (decMat q n lam P) 0 0 i [] r []

/-- Decode the parameters used by the input-independent part of Figure 1. -/
def figStaticPrefixFromCode (w : Str) : Str :=
  let fields := BeyondDS.untup w
  figStaticPrefixFromFields (BeyondDS.decNat (fields.getD 0 [])) (decBin (fields.getD 1 []))
    (BeyondDS.decNat (fields.getD 2 [])) (decBin (fields.getD 3 []))
    (fields.getD 4 []) (fields.getD 5 []) (fields.getD 6 []) (fields.getD 7 [])
    (decBin (fields.getD 10 [])) ((BeyondDS.untup (fields.getD 12 [])).map decBin)

/-- Emit the two-gate circuit that hardwires the static prefix decoded from `w`. -/
def figStaticCircuit (w : Str) : RestrictedDec.Circuit :=
  constCircuit (figInputLen w) (figStaticPrefixFromCode w)

end PPSLattice


