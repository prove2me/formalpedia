-- Prove2me | Definitions.hex_b6.hex_43.Def_B66P0618
-- name    : B66P0618
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T05:25:10.056557+00:00
-- url     : https://prove2.me/theorems/b64390f6-fe18-54ec-83dc-0abdd33af87b
-- title:
--   Supported total exponents and characteristic-two Pascal layers
-- statement:
--   The template acts diagonally on the specified formal monomial support. This proves the sharp cutoff of that template only, not a lower bound on arbitrary certificates.
-- source:
--   Formalized research result, inventory entry P06-18.

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.CharP.Lemmas
namespace PositiveFlow
abbrev F := ZMod 2
def Bweight (exponents : List ℕ) : ℕ := (exponents.map (fun j => 2^j)).sum
def appears (r h : ℕ) := ∃ exponents : List ℕ, exponents.length≤r ∧ h=Bweight exponents+1
def cutoff (r : ℕ) := 2^(r+1)-1
def filterAt (q : ℕ) (a : ℕ → F) (h : ℕ) : F := ∑ i∈Finset.range q, a (i+1)*(h.choose (i+1):F)
def works (r q : ℕ) := ∃ a : ℕ → F, ∀ h, appears r h → filterAt q a h=1
end PositiveFlow


