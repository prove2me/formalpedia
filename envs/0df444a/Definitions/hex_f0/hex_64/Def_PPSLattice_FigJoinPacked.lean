-- Prove2me | Definitions.hex_f0.hex_64.Def_PPSLattice_FigJoinPacked
-- name    : PPSLattice_FigJoinPacked
-- status  : Definition
-- author  : @studer
-- created : 2026-12-08T21:24:53.48065+00:00
-- url     : https://prove2.me/theorems/f064b989-9c9b-5fd6-8c2b-dcaa0205bbe5
-- title:
--   Packed circuit-code transform for the repaired Figure 1 join
-- statement:
--   Decode the original Figure 1 input and two NAND-circuit descriptions from a tuple, recover the common input width, and emit the repaired join description. The parser defines the transform on every bit string.
-- source:
--   Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices, STOC 2027 submission, Figure 1 and Claim 4.11, pp. 22–23.

import Definitions.hex_09.hex_18.Def_PPSLattice_FigParts
import Definitions.hex_9e.hex_66.Def_PPSLattice_AppendCircuitTotal

open QAlgorithms.Complexity
set_option autoImplicit false

namespace PPSLattice

/-- Interpret a circuit description. Missing fields decode as empty strings, so this is defined
on every bit string. -/
def figReadCircuit (w : Str) : RestrictedDec.Circuit :=
  let fs := BeyondDS.untup w
  { gates := (BeyondDS.untup (fs.getD 0 [])).map fun gate =>
      let parts := BeyondDS.untup gate
      (BeyondDS.decNat (parts.getD 0 []), BeyondDS.decNat (parts.getD 1 []))
    outs := (BeyondDS.untup (fs.getD 1 [])).map BeyondDS.decNat }

/-- Read the input data string and two encoded circuits from a tuple, then emit the code of
their repaired join using the Figure 1 input length parsed from the original data string. -/
def figJoinPackedCode (packed : Str) : Str :=
  let fs := BeyondDS.untup packed
  let ell := figInputLen (fs.getD 0 [])
  let C := figReadCircuit (fs.getD 1 [])
  let D := figReadCircuit (fs.getD 2 [])
  (appendCircuitTotal ell C D).code

/-- Join two Figure 1 compilers while preserving false reads of missing output wires. -/
def joinFigCompilerTotal (K₁ K₂ : Str → RestrictedDec.Circuit) (w : Str) : RestrictedDec.Circuit :=
  appendCircuitTotal (figInputLen w) (K₁ w) (K₂ w)

end PPSLattice


