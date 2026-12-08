-- Prove2me | Definitions.hex_9e.hex_66.Def_PPSLattice_AppendCircuitTotal
-- name    : PPSLattice_AppendCircuitTotal
-- status  : Definition
-- author  : @studer
-- created : 2026-12-08T21:17:20.185149+00:00
-- url     : https://prove2.me/theorems/9e663c8f-3627-5d1b-8a40-728155eeae84
-- title:
--   Circuit concatenation preserving missing-wire outputs
-- statement:
--   Given two NAND circuits with a common input of length $\ell$, concatenate their gate lists after shifting the second circuit’s non-input wire references. In the first output list, preserve in-range indices and move each missing index to the position immediately after the last joined wire. This preserves the evaluator’s default value of zero for a missing wire. The output list is followed by the shifted outputs of the second circuit.
-- source:
--   Original supporting formalization of Figure 1 and Claim 4.11, pp. 22–23, in Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices, https://eprint.iacr.org/2026/2791. The circuit assembly operation is a repair of the Prove2Me formalization and is not a separate claim in the manuscript.

import Definitions.hex_d1.hex_8a.Def_PPSLattice_FigCircuitOps

set_option autoImplicit false

namespace PPSLattice

/-- Join circuits while ensuring that each missing first-circuit output still reads false. -/
def appendCircuitTotal (ell : ℕ) (C D : RestrictedDec.Circuit) : RestrictedDec.Circuit where
  gates := (appendCircuit ell C D).gates
  outs := C.outs.map (fun o => if o < ell + C.gates.length then o
    else ell + (appendCircuit ell C D).gates.length) ++ (shiftCircuit ell C.gates.length D).outs

end PPSLattice


