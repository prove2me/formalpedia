-- Prove2me | Definitions.hex_e8.hex_57.Def_P05_CalibrationSquareModel
-- name    : P05_CalibrationSquareModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-19T03:46:54.318075+00:00
-- url     : https://prove2.me/theorems/e857d19d-f0e5-5cd9-8203-f4751f390d55
-- title:
--   Integer calibration weights and oriented acceptance difference
-- statement:
--   For integers m,p,q,tie,c, signedWeight m p q = p*(m-q) - (m-p)*q and orientedAccept m p q tie c = 2*(p*(m-q)*c + (m-p)*q*(m-c)) + tie*m. The Statement asserts the calibration identity and the exact squared-advantage identity.
-- source:
--   P13 workbench A/P05-calibration-square-195300/Proof.lean and README.md; original P05 event P05-20261208T193900Z. Only the integer calibration identity is proved; probability-space independence, runtime, uniform reductions, and PRG existence are not formalized.

namespace P05CalibrationSquare

def signedWeight (m p q : Int) : Int :=
  p * (m - q) - (m - p) * q

def orientedAccept (m p q tie c : Int) : Int :=
  2 * (p * (m - q) * c + (m - p) * q * (m - c)) + tie * m

def Statement : Prop :=
  (∀ m p q : Int, signedWeight m p q = m * (p - q)) ∧
  (∀ m p q tie : Int,
    orientedAccept m p q tie p - orientedAccept m p q tie q =
      2 * m * ((p - q) * (p - q)))

end P05CalibrationSquare


