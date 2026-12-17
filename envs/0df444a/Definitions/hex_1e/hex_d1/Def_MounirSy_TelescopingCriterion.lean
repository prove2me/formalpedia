-- Prove2me | Definitions.hex_1e.hex_d1.Def_MounirSy_TelescopingCriterion
-- name    : MounirSy_TelescopingCriterion
-- status  : Definition
-- author  : @NeedMoCompute
-- created : 2026-12-17T19:15:57.86725+00:00
-- url     : https://prove2.me/theorems/1ed19b9e-497c-525e-9397-d6cd446484b5
-- title:
--   A Boolean checker for finite rational telescoping certificates
-- statement:
--   The test accepts $F,G:\mathbb N\to\mathbb Q$ at length $N$ when $G(N)=G(0)$ and $F(k)=G(k+1)-G(k)$ for all $0\le k<N$.
-- source:
--   https://github.com/MounirSY4/mathematical-research/blob/325106c7574c879bc8d9bcb8e0bad9064581dd7b/results/009-sum-certificates/SumCertificates.lean#L18-L20

-- Mounir Sy directed this work with OpenAI Codex.
-- https://github.com/MounirSY4/mathematical-research/blob/325106c7574c879bc8d9bcb8e0bad9064581dd7b/results/009-sum-certificates/SumCertificates.lean


import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

noncomputable section

namespace SumCertificates
open Finset
def accept (N : ℕ) (F G : ℕ → ℚ) : Bool :=
  decide (G N = G 0) &&
    (List.range N).all fun k => decide (F k = G (k+1) - G k)
end SumCertificates

end


