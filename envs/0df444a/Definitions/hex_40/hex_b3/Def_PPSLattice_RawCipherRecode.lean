-- Prove2me | Definitions.hex_40.hex_b3.Def_PPSLattice_RawCipherRecode
-- name    : PPSLattice_RawCipherRecode
-- status  : Definition
-- author  : @studer
-- created : 2026-12-08T22:34:19.363475+00:00
-- url     : https://prove2.me/theorems/40b33688-855b-511f-a5ef-c648aed28208
-- title:
--   Raw ciphertext representation for PPS
-- statement:
--   Re-encode both ciphertext samplers by concatenating the two tuple fields and reconstruct the original tuple before decoding. The public security parameter specifies the first field width.
-- source:
--   Remark 4.7 and Construction 4.6 of Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices.

import Definitions.hex_9b.hex_46.Def_PPSLattice_PPS
import Definitions.hex_91.hex_1f.Def_BeyondDS_tup

open QAlgorithms.Complexity
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

/-- Parse a raw ciphertext at its public first-field length, so that the original tuple
ciphertext representation can be restored before running the existing decoder. -/
def rawToCipherTuple (lam : ℕ) (w : Str) : Str := BeyondDS.tup [w.take lam, w.drop lam]

/-- Remove the two self-delimiting field wrappers from a ciphertext. -/
def tupleCipherToRaw (w : Str) : Str := (BeyondDS.untup w).getD 0 [] ++ (BeyondDS.untup w).getD 1 []

/-- Replace only the ciphertext representation of a PPS by raw concatenation. Its decoder
reconstructs the original tuple using the public first-field width. -/
noncomputable def rawCipherRecode (E : PPS) : PPS where
  gsetup := E.gsetup
  mskgen := E.mskgen
  pkEnc lam N crs i := (E.pkEnc lam N crs i).map tupleCipherToRaw
  kgen := E.kgen
  skEnc lam N crs msk i mu := (E.skEnc lam N crs msk i mu).map tupleCipherToRaw
  decode lam N crs S sk i ct := E.decode lam N crs S sk i (rawToCipherTuple lam ct)

end PPSLattice.FiniteCoins


