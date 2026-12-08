-- Prove2me | Definitions.hex_88.hex_6f.Def_PPSLattice_Construction46FiniteGSetup
-- name    : PPSLattice_Construction46FiniteGSetup
-- status  : Definition
-- author  : @studer
-- created : 2026-12-08T22:44:46.620927+00:00
-- url     : https://prove2.me/theorems/886f9aba-1c22-5e8a-900d-1693ff93f62e
-- title:
--   Exact finite-coin CRS law for Construction 4.6
-- statement:
--   The CRS is a row-major fixed-width encoding of a matrix with independent entries, each drawn by modulo reduction of fair bits with security-parameter precision. At zero indices the CRS encoding is empty.
-- source:
--   Finite-coin global setup in Construction 4.6 of Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices.

import Definitions.hex_26.hex_45.Def_PPSLattice_Params
import Definitions.hex_da.hex_69.Def_PPSLattice_iidVec
import Definitions.hex_a4.hex_ba.Def_PPSLattice_encMat
import Definitions.hex_11.hex_ad.Def_PPSLattice_decBin
import Definitions.hex_8f.hex_96.Def_AvgPHETH_uniformDist

open QAlgorithms.Complexity
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

/-- The finite-coin distribution of a matrix with independent modulo-reduction entries. -/
noncomputable def finiteMatrix (q precision a b : ℕ) : PMF (Matrix (Fin a) (Fin b) (ZMod q)) :=
  (iidVec (iidVec ((AvgPHETH.uniformDist (Nat.clog 2 q + precision)).map
    (fun w => ((decBin w % q : ℕ) : ZMod q))) b) a).map Matrix.of


/-- Exact finite-coin CRS law for Construction 4.6 using independent modulo-reduced entries. -/
noncomputable def construction46FiniteGSetup (P : Params) (lam N : ℕ) : PMF Str :=
  (finiteMatrix (P.q lam N) lam (if N = 0 then 0 else P.n lam N)
    (Nat.clog 2 N * P.m lam N)).map (encMat (P.q lam N))

end PPSLattice.FiniteCoins


