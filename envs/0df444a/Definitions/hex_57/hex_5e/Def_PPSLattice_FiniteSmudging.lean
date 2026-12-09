-- Prove2me | Definitions.hex_57.hex_5e.Def_PPSLattice_FiniteSmudging
-- name    : PPSLattice_FiniteSmudging
-- status  : Definition
-- author  : @studer
-- created : 2026-12-08T23:19:27.115918+00:00
-- url     : https://prove2.me/theorems/575e0a91-9567-5889-b316-5b33590b95f2
-- title:
--   Finite-coin signed smudging law with binary radius computation
-- statement:
--   Compute the integer square root of m times the square of the smudging parameter, take a dyadic modulo rank in the interval’s size, and shift the rank to the centered signed interval.
-- source:
--   The smudging draw in Construction 4.6 of Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices.

import Definitions.hex_11.hex_ad.Def_PPSLattice_decBin
import Definitions.hex_87.hex_cb.Def_PPSLattice_encBin
import Definitions.hex_8f.hex_96.Def_AvgPHETH_uniformDist
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime

open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

/-- The exact integer radius used by the Construction 4.6 smudging draw. -/
def smudgeRadius (m chi : ℕ) : ℕ := (m*chi^2).sqrt

/-- The exact finite fair-coin approximation to the paper's uniform signed smudging draw. -/
noncomputable def finiteSmudging (m chi lam : ℕ) : PMF ℤ :=
  let R := smudgeRadius m chi
  let d := 2*R+1
  (AvgPHETH.uniformDist (Nat.clog 2 d + lam)).map
    (fun w => ((decBin w % d : ℕ) : ℤ) - (R : ℤ))

/-- A leading sign bit followed by the usual binary absolute value. -/
def signedBits (z : ℤ) : Str := Signed.sign z :: encBin z.natAbs

end PPSLattice.FiniteCoins


