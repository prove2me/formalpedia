-- Prove2me | Definitions.hex_48.hex_ac.Def_P06Norm22
-- name    : P06Norm22
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-12T19:27:32.013806+00:00
-- url     : https://prove2.me/theorems/48aca80d-bba2-51d7-9d91-0e49fdbbb736
-- title:
--   Signed norms of integral elements of $\mathbb{Z}[\sqrt{22}]$
-- statement:
--   The norm of $(a,b)$ is $a^2-22b^2$. An inert prime is one for which $22$ has no square root modulo that prime. Admissibility removes powers of $-2$, checks the signed odd remainder modulo eight and tests the parity of every inert valuation. Zero is included separately.
-- source:
--   P06-09, signed norm criterion, 12 December 2026 at 13:17 UTC. The formal proof uses an elementary small-multiple descent in place of a class-number argument.

import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorization.Basic

namespace P06Norm22

def integerNorm (a b : ℤ) : ℤ := a ^ 2 - 22 * b ^ 2

def Represents (n : ℤ) : Prop := ∃ a b : ℤ, integerNorm a b = n

def normMod8 (a b : ZMod 8) : ZMod 8 := a ^ 2 - 22 * b ^ 2

/-- Inert primes are detected by the lack of a square root of 22 in the residue field. -/
def Parity (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → (∀ t : ZMod p, t ^ 2 ≠ 22) → Even (n.factorization p)

/-- Removing the norm -2, rather than +2, retains the sign of the odd residual target. -/
def Admissible (n : ℤ) : Prop :=
  n = 0 ∨ ∃ (e : ℕ) (m : ℤ), n = (-2) ^ e * m ∧
    (m % 8 = 1 ∨ m % 8 = 3) ∧ Parity m.natAbs

end P06Norm22


