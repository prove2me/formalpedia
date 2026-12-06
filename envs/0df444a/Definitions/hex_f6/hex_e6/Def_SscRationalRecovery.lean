-- Prove2me | Definitions.hex_f6.hex_e6.Def_SscRationalRecovery
-- name    : SscRationalRecovery
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:59:30.842215+00:00
-- url     : https://prove2.me/theorems/f6e66e54-c3ff-556c-af46-6e1355c72e8c
-- title:
--   Finite rational Hermite recovery
-- statement:
--   Dense ascending rational coefficient lists implement the local Hermite weights, geometric inverses and reconstruction from variable-precision residues.

import Definitions.hex_f8.hex_82.Def_SscGridEvaluation

namespace Ssc.D1

namespace RationalJet

abbrev scalar : RingCode ℚ := ⟨0,(·+·),(·-·),(·*·)⟩
abbrev add (x y : List ℚ) := RingCode.addCoefficients scalar x y

/-- Multiply ascending lists of rational coefficients by convolution. -/
def mul : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | a::as, bs => add (bs.map (a*·)) (0::mul as bs)

def ops : RingCode (List ℚ) := ⟨[],add,fun x y => add x (y.map Neg.neg),mul⟩

/-- Compute the truncated geometric inverse using the recurrence U_{k+1}=1+(1-E)U_k.
The resulting polynomial has the correct inverse coefficients through order k-1. -/
def inverse (E : List ℚ) : ℕ → List ℚ
  | 0 => []
  | k+1 => add [1] (mul (ops.sub [1] E) (inverse E k))

/-- Each factor is a normalized linear function in the local coordinate. The code loops
over the consecutive integer representatives of the binary grid. -/
def localWeight {a : ℕ} (rep : Grid a → ℤ) (u h : ℕ) (t : Grid a) : List ℚ :=
  (List.range (2^(a+1))).foldr (fun (j : ℕ) (acc : List ℚ) =>
    let q := (j:Grid a)
    if q=0 ∨ q=t then acc else
      let slope := (2:ℚ)^(a+1)/((rep t:ℚ)-rep q)
      mul (ops.power [1] [1,slope] (h*(u-gridLevel q))) acc) [1]

def inputJet {p : ℕ} (order : ℕ) (data : ℕ → ZMod (2^p)) : List ℚ :=
  (List.range order).map (fun i => ((data i).val:ℚ))

def quotientJet {a p : ℕ} (rep : Grid a → ℤ) (u h : ℕ) (t : Grid a) (data : ℕ → ZMod (2^p)) : List ℚ :=
  let order := h*(u-gridLevel t)
  mul (inputJet order data) (inverse (localWeight rep u h t) order)

/-- Recombine the finite Taylor data using only lists, exact rational numbers and the
final modular reduction, coordinate by coordinate. -/
def recover {a : ℕ} (u M p : ℕ) (rep : Grid a → ℤ)
    (data : ∀ t : Grid a, ℕ → ZMod (2^nodePrecision u M p t)) : ZMod (2^p) :=
  let h := (3*M+u-1)/u
  let order := fun t => h*(u-gridLevel t)
  let active := (Finset.univ.erase 0).filter (fun t => 0<order t)
  rationalResidue p (active.sum (fun t =>
    let jet := quotientJet rep u h t (data t)
    let w := gridWeight rep u h t
    let z := -(rep t:ℚ)/(2:ℚ)^(a+1)
    (Finset.range (order t)).sum (fun i => w*jet[i]?.getD 0*z^i)))

end RationalJet
end Ssc.D1


