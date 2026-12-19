-- Prove2me | Definitions.hex_ad.hex_d4.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_VaryingPowerTrace
-- name    : HlawkaDiagonal_v1_Data_AboveExponent_Checks_VaryingPowerTrace
-- status  : Definition
-- author  : @savarin
-- created : 2026-12-15T03:53:08.571849+00:00
-- url     : https://prove2.me/theorems/add497c9-4352-5d55-9c1f-4b000b244989
-- title:
--   Arithmetic checker interface: VaryingPowerTrace
-- statement:
--   The exact rational data, witness types and computational interfaces from HlawkaSchatten.AboveExponent.Checks.VaryingPowerTrace. Only the audited required interface is exported; substantive certificate facts are separate theorem items.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/VaryingPowerTrace.lean; Git blob d2d890f7239eb456143d13bc340c4877ee5116ba; source SHA-256 6a5805012dd7def69b8a8a9242f5931bd7365acec0ee6a8415cb5662a184a854; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact original declaration types/data; mechanical module/public header, namespace/import and previously checked compatibility translations only.

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_d8.hex_2d.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_HalfPowerTrace
import Definitions.hex_b1.hex_75.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_Intervals
import Definitions.hex_29.hex_25.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_VaryingExponent
import Definitions.hex_01.hex_0a.Def_HlawkaDiagonal_v1_IntervalPredicates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.VaryingPowerTrace
open HlawkaSchatten.BelowExponent.Vertex

open RationalInterval HalfPowerTrace

structure FixedPowerWitness where
  lowerNumerator : ℕ
  lowerInteger : ℕ
  lowerTrace : List (Bool × RatBounds)
  lowerResult : RatBounds
  upperNumerator : ℕ
  upperInteger : ℕ
  upperTrace : List (Bool × RatBounds)
  upperResult : RatBounds

def enclosureCheck (I J : RatBounds) : Bool :=
  validCheck J && decide (J.lo ≤ I.lo ∧ I.hi ≤ J.hi)

def fixedPowerOutput (x : ℚ) (W : FixedPowerWitness) : RatBounds :=
  if x ≤ 1 then ⟨W.upperResult.lo, W.lowerResult.hi⟩
    else ⟨W.lowerResult.lo, W.upperResult.hi⟩

def dyadicEndpointCheck (x : ℚ) (m h : ℕ) (ts : List (Bool × RatBounds)) (R : RatBounds) : Bool :=
  (validCheck R && decide (0 ≤ x)) &&
  (if m = 0 ∨ x = 1 then decide (ts = [] ∧ h = 0 ∧ R = RatBounds.point 1) else
    if x = 0 then decide (ts = [] ∧ h = 0 ∧ R = RatBounds.point 0) else
      (traceCheck (RatBounds.point x) (RatBounds.point 1) ts &&
        enclosureCheck (dyadicOutput (RatBounds.point x) h ts) R) &&
      decide (h ≤ 16 ∧ ts.length = 40 ∧ m = h * 2 ^ 40 + bitValue (ts.map Prod.fst)))

def fixedPowerCheck (x q : ℚ) (W : FixedPowerWitness) : Bool :=
  (dyadicEndpointCheck x W.lowerNumerator W.lowerInteger W.lowerTrace W.lowerResult &&
    dyadicEndpointCheck x W.upperNumerator W.upperInteger W.upperTrace W.upperResult) &&
  decide (0 ≤ q ∧ (W.lowerNumerator : ℚ) / (2 : ℚ) ^ 40 ≤ q ∧
    q < ((W.lowerNumerator : ℚ) + 1) / (2 : ℚ) ^ 40 ∧
    q ≤ (W.upperNumerator : ℚ) / (2 : ℚ) ^ 40 ∧
    (if W.upperNumerator = 0 then q = 0 else
      ((W.upperNumerator : ℚ) - 1) / (2 : ℚ) ^ 40 < q))

def lowerEndpointExponent (X Q : RatBounds) : ℚ :=
  if X.lo ≤ 1 then Q.hi else Q.lo

def upperEndpointExponent (X Q : RatBounds) : ℚ :=
  if X.hi ≤ 1 then Q.lo else Q.hi

def positivePowerOutput (X Q : RatBounds) (P : FixedPowerWitness × FixedPowerWitness) : RatBounds :=
  ⟨(fixedPowerOutput X.lo P.1).lo, (fixedPowerOutput X.hi P.2).hi⟩

def positivePowerCheck (X Q : RatBounds) (P : FixedPowerWitness × FixedPowerWitness) : Bool :=
  (validCheck X && validCheck Q && decide (0 ≤ X.lo ∧ 0 ≤ Q.lo)) &&
  (fixedPowerCheck X.lo (lowerEndpointExponent X Q) P.1 &&
    fixedPowerCheck X.hi (upperEndpointExponent X Q) P.2)

def signedPowerOutput (X Q : RatBounds)
    (P N : FixedPowerWitness × FixedPowerWitness) : RatBounds :=
  if 0 ≤ Q.lo then positivePowerOutput X Q P else
    if Q.hi ≤ 0 then positiveInverse (positivePowerOutput X (negate Q) N) else
      RationalPower.joined (positivePowerOutput X ⟨0, Q.hi⟩ P)
        (positiveInverse (positivePowerOutput X ⟨0, -Q.lo⟩ N))

def signedPowerCheck (X Q : RatBounds)
    (P N : FixedPowerWitness × FixedPowerWitness) : Bool :=
  (validCheck X && validCheck Q) &&
  (if 0 ≤ Q.lo then positivePowerCheck X Q P else
    decide (0 < X.lo) &&
    (if Q.hi ≤ 0 then
      positivePowerCheck X (negate Q) N &&
        decide (0 < (positivePowerOutput X (negate Q) N).lo)
    else
      (positivePowerCheck X ⟨0, Q.hi⟩ P && positivePowerCheck X ⟨0, -Q.lo⟩ N) &&
        decide (0 < (positivePowerOutput X ⟨0, -Q.lo⟩ N).lo)))
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.VaryingPowerTrace


