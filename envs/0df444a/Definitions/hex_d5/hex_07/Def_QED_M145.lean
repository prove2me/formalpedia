-- Prove2me | Definitions.hex_d5.hex_07.Def_QED_M145
-- name    : QED_M145
-- status  : Definition
-- author  : @floration
-- created : 2026-11-28T10:56:14.729044+00:00
-- url     : https://prove2.me/theorems/d50709be-7328-4962-a1f6-3a1f02297489
-- title:
--   QED-M145 statement definitions
-- statement:
--   Definitions for the QED problem QED-M145, ending with the proposition `Claim`.
--
--   Let $s_q(n)$ be the sum of the base-$q$ digits of $n$. Prove that there are infinitely many primes $p$ with $s_2(p)=s_3(p)$. (Stronger target: $\#\{p\le N:s_2(p)=s_3(p)\}\ge N^{c}$ for some $c>0$; heuristically the count is $N^{\log3/\log4+o(1)}$-type up to the $1/\log N$ prime density.) Board target (the Lean Claim): infinitude only. The counting exponent above is a heuristic and is conjectural; no prime-sensitive large-deviation calculation supports it yet.
-- source:
--   QED open problem QED-M145, https://floration.github.io/QED/#QED-M145

import Mathlib
/-! QED-M145: Primes with equal binary and ternary digit sums
Show that there are infinitely many primes whose binary digit sum equals their ternary digit sum.
Informal statement: Let $s_q(n)$ be the sum of the base-$q$ digits of $n$. Prove that there are infinitely many primes $p$ with $s_2(p)=s_3(p)$. (Stronger target, not formalized here: $\#\{p\le N:s_2(p)=s_3(p)\}\ge N^{c}$ for some $c>0$.)
Formalization notes:
* `Nat.digits q n` is the list of base-`q` digits of `n` (least significant first), so
  `(Nat.digits q n).sum = s_q(n)`.
* `Claim` is the main statement (infinitely many such primes). Proving `¬Claim` means only finitely
  many primes have equal binary and ternary digit sums. The stronger counting target is a remark.
-/
namespace OpenProblems.QEDM145
noncomputable section

/-- Sum of the base-`q` digits of `n`. -/
def digitSum (q n : ℕ) : ℕ := (Nat.digits q n).sum

def Claim : Prop :=
  {p : ℕ | p.Prime ∧ digitSum 2 p = digitSum 3 p}.Infinite

end
end OpenProblems.QEDM145


