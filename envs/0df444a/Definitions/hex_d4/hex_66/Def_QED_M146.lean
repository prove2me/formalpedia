-- Prove2me | Definitions.hex_d4.hex_66.Def_QED_M146
-- name    : QED_M146
-- status  : Definition
-- author  : @floration
-- created : 2026-11-28T10:56:09.438679+00:00
-- url     : https://prove2.me/theorems/d466ce29-3a95-40f1-a44e-53610abc828e
-- title:
--   QED-M146 statement definitions
-- statement:
--   Definitions for the QED problem QED-M146, ending with the proposition `Claim`.
--
--   Let $\mathcal A=\{n\ge1:\ 9\text{ is not a base-}10\text{ digit of }n\text{ and }10\text{ is not a base-}11\text{ digit of }n\}$. Prove that $\mathcal A$ contains infinitely many primes; more strongly, prove $\#\{p\le x: p\in\mathcal A\}=x^{\gamma+o(1)}$ with $\gamma=\frac{\log 9}{\log 10}+\frac{\log 10}{\log 11}-1\approx0.9145$. Board target (the Lean Claim): infinitude only; the exponent $\gamma$ is conjectural.
-- source:
--   QED open problem QED-M146, https://floration.github.io/QED/#QED-M146

import Mathlib
/-! QED-M146: Primes with a missing digit in bases 10 and 11 at once
Are there infinitely many primes that have no digit 9 when written in base 10 and also no digit 10
(the digit 'A') when written in base 11?
Informal statement: Let 𝒜 = {n ≥ 1 : 9 is not a base-10 digit of n and 10 is not a base-11 digit of n}.
Prove that 𝒜 contains infinitely many primes. (A stronger goal is
#{p ≤ x : p ∈ 𝒜} = x^{γ+o(1)} with γ = log 9/log 10 + log 10/log 11 − 1 ≈ 0.9145; it is not part of
this Claim.)
Formalization notes: Base-b digits are `Nat.digits b n` (least significant first, no leading zeros,
so "9 is not a digit" is exactly `9 ∉ Nat.digits 10 p`). Primes are ≥ 2, so the condition n ≥ 1 is
automatic. `Claim` is the infinitude statement; proving it answers the question positively, `¬Claim`
means only finitely many such primes exist. The asymptotic count is not formalized.
-/
namespace OpenProblems.QEDM146

noncomputable section

def Claim : Prop :=
  Set.Infinite {p : ℕ | p.Prime ∧ 9 ∉ Nat.digits 10 p ∧ 10 ∉ Nat.digits 11 p}

end

end OpenProblems.QEDM146


