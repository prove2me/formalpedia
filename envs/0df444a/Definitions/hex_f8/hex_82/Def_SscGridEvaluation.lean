-- Prove2me | Definitions.hex_f8.hex_82.Def_SscGridEvaluation
-- name    : SscGridEvaluation
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:59:13.452705+00:00
-- url     : https://prove2.me/theorems/f88294da-6c67-589b-8640-96e61c9f7474
-- title:
--   Computing grid weights from signed integer coefficients
-- statement:
--   Form the integer numerator by successive linear factors, normalize its coefficients as rational numbers, and evaluate their residues in the finite coefficient ring.

import Definitions.hex_35.hex_b4.Def_SscArrayInterpolation
import Definitions.hex_08.hex_f2.Def_SscExplicitRows

namespace Ssc.D1

abbrev integerCode : RingCode ℤ := ⟨0,(·+·),(·-·),(·*·)⟩

/-- Coefficient list of (b+mZ)P, retaining all integer coefficients exactly. -/
def multiplyLinear (b m : ℤ) (xs : List ℤ) : List ℤ :=
  RingCode.addCoefficients integerCode (xs.map (b*·)) (0::xs.map (m*·))

def gridNumerator {a : ℕ} (t r : Grid a) : List ℤ :=
  (List.range (2^(a+1))).foldr (fun (j : ℕ) (xs : List ℤ) =>
    let q := (j:Grid a)
    if q=r then xs else multiplyLinear ((t.val:ℤ)-q.val) ((2:ℤ)^(a+1)) xs) [1]

/-- Divide by the integer derivative in rational arithmetic. Each resulting reduced
fraction has odd denominator, even if the original derivative is even. -/
def gridCoefficients {a : ℕ} (center shift r : Grid a) : List ℚ :=
  (gridNumerator (center+shift) r).map (fun x : ℤ => (derivativeAt center:ℚ)⁻¹*(x:ℚ))

/-- Compute a selected grid weight at a finite-ring sample by Horner evaluation. -/
def RingCode.gridEvaluation {X : Type} {a : ℕ} (ops : RingCode X) (p : ℕ)
    (scalar : ZMod (2^p) → X) (center shift r : Grid a) (z : X) : X :=
  (gridCoefficients center shift r).foldr (fun u w =>
    ops.add (scalar (rationalResidue p u)) (ops.mul z w)) ops.zero

end Ssc.D1


