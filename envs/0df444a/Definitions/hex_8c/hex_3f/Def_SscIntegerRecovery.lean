-- Prove2me | Definitions.hex_8c.hex_3f.Def_SscIntegerRecovery
-- name    : SscIntegerRecovery
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:19.244502+00:00
-- url     : https://prove2.me/theorems/8c3ff710-e489-5c3f-9b5c-37a0c73e97af
-- title:
--   Signed common-denominator Hermite arithmetic
-- statement:
--   The denominator, scaled numerators, bit bound, intermediate subtotals and two-lane signed representation for the quantitative contraction interpolation.

import Definitions.hex_b0.hex_c7.Def_SscRecoveryTerms
import Definitions.hex_48.hex_69.Def_SscArithmetic
import Mathlib.Data.ZMod.ValMinAbs

namespace Ssc.D1.RationalJet

def sharedDen (a u M : ℕ) : ℕ :=
  let h := (3*M+u-1)/u
  let K := h*u
  let N := 2^(a+1)
  let L := N*K
  N.factorial^(L+L*K+K)

/-- Integer numerator with a single fixed denominator throughout a sum. -/
def scaled (D : ℕ) (x : ℚ) : ℤ := x.num*(D/x.den : ℕ)

def subtotal {a : ℕ} (b : Grid a) (u M p : ℕ)
    (data : ∀ t : Grid a, ℕ→ZMod (2^nodePrecision u M p t))
    (A : Finset (Grid a × Fin (((3*M+u-1)/u)*u))) : ℤ :=
  A.sum (fun x => scaled (sharedDen a u M) (gridTerm b u M p data x.1 x.2.val))

/-- Bits sufficient for signed integer addition at every intermediate subset of terms. -/
def numeratorBound (a u M p : ℕ) : ℕ :=
  let h := (3*M+u-1)/u
  let K := h*u
  let N := 2^(a+1)
  let L := N*K
  let V := p+8*h*2^a+8*M*(a+1)
  let d := (a+1)*N*(L+L*K+K)
  let B := d+(a+1)+K+(a+1)*L+K+V+(2+(a+2)*L)*K
  B+d

def residuePairs (w : ℕ) (x y : ℤ) : List (Bool × Bool) :=
  (List.finRange w).map (fun i => (((x : ZMod (2^w)).val).testBit i.val,((y : ZMod (2^w)).val).testBit i.val))

end Ssc.D1.RationalJet


