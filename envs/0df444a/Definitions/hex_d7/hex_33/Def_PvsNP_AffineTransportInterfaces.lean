-- Prove2me | Definitions.hex_d7.hex_33.Def_PvsNP_AffineTransportInterfaces
-- name    : PvsNP_AffineTransportInterfaces
-- status  : Definition
-- author  : @Jie Luo
-- created : 2026-12-05T19:33:47.554447+00:00
-- url     : https://prove2.me/theorems/d733b4ff-74ad-5519-9ebd-498f37553c0e
-- title:
--   Affine digit transport interfaces
-- statement:
--   Radix-word values, signed affine digit outputs, and fixed-velocity symbol transport used in local evolution certificates.
-- source:
--   Radix transport and directed overlap-graph group products.

import Mathlib

namespace PvsNP.AffineTransportDigits

/-- Interpret the first digit as the most significant. -/
def value (base : ℤ) : List ℤ → ℤ
  | [] => 0
  | digit :: tail => digit * base ^ tail.length + value base tail

/-- The first component is the carry leaving the high end. The second component
pairs each original input digit with its emitted affine-address digit. -/
def digits (base slope : ℤ) : List (ℤ × ℤ) → ℤ → ℤ × List (ℤ × ℤ)
  | [], lastCarry => (lastCarry, [])
  | (t, b) :: tail, lastCarry =>
    let lower := digits base slope tail lastCarry
    let total := b + slope * t + lower.1
    (total / base, (t, total % base) :: lower.2)

end PvsNP.AffineTransportDigits

namespace PvsNP.AffineTransportCertificate

variable {Symbol : Type*}

/-- A local action sends the updated symbol from p to p + velocity. -/
def transport (velocity : ℤ) (initial : ℤ → Symbol) (action : ℕ → ℤ → Symbol → Symbol) :
    ℕ → ℤ → Symbol
  | 0, p => initial p
  | time + 1, p =>
    action time (p - velocity) (transport velocity initial action time (p - velocity))

variable {Track : Type*}

def reconstructed (velocity : Track → ℤ) (initial : Track → ℤ → Symbol)
    (action : Track → ℕ → ℤ → Symbol → Symbol) (time : ℕ) (track : Track) (p : ℤ) :
    Symbol :=
  transport (velocity track) (initial track) (action track) time p

end PvsNP.AffineTransportCertificate


