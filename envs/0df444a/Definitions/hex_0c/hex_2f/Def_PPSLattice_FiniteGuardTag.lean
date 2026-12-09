-- Prove2me | Definitions.hex_0c.hex_2f.Def_PPSLattice_FiniteGuardTag
-- name    : PPSLattice_FiniteGuardTag
-- status  : Definition
-- author  : @studer
-- created : 2026-12-08T22:54:13.653814+00:00
-- url     : https://prove2.me/theorems/0c2ff4f9-5c18-5297-97a0-aa3c3106a289
-- title:
--   Finite-coin guarded tag law for Construction 4.6
-- statement:
--   Draw a dyadic rank modulo the number of allowed residues, then map it to one of the three contiguous intervals outside the two forbidden guard bands. On out-of-range parameters the implementation has a fixed fallback.
-- source:
--   Construction 4.6 in Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices.

import Definitions.hex_11.hex_ad.Def_PPSLattice_decBin
import Definitions.hex_8f.hex_96.Def_AvgPHETH_uniformDist

open QAlgorithms.Complexity
open scoped ENNReal
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

/-- Number of allowed representatives when the two guard intervals are non-wrapping
and disjoint. -/
def guardCount (q B : ℕ) : ℕ := q - (4*B+2)

/-- Increasing enumeration of the three contiguous intervals outside the guards. -/
def unrankGuard (q B k : ℕ) : ℕ :=
  let a := q/4
  let w := 2*B+1
  if k < a-B then k
  else if k < q-a-B-w then k+w
  else k+2*w

def emitTag (q B k : ℕ) : ℕ :=
  if 4*B+3 < q then unrankGuard q B k else 0

/-- The implemented guarded tag chooses a rank modulo the count of admissible residues and
unranks it by arithmetic on the two guard intervals. -/
noncomputable def finiteGuardTag (q B lam : ℕ) : PMF (ZMod q) :=
  (AvgPHETH.uniformDist (Nat.clog 2 (guardCount q B)+lam)).map
    (fun w => ((emitTag q B (decBin w % guardCount q B) : ℕ) : ZMod q))

end PPSLattice.FiniteCoins


