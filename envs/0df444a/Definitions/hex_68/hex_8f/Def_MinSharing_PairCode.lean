-- Prove2me | Definitions.hex_68.hex_8f.Def_MinSharing_PairCode
-- name    : MinSharing_PairCode
-- status  : Definition
-- author  : @Jie Luo
-- created : 2026-12-12T01:19:09.218061+00:00
-- url     : https://prove2.me/theorems/688f2069-90f4-5e85-8f55-328cb1b6661d
-- title:
--   Pairwise threshold and ternary codes for candidate consumption graphs
-- statement:
--   For a valuation matrix $v$ and each unordered pair of agents $i<j$, an anchor object selects its positive valuation ratio $t$, with default value one if the ratio is nonpositive or undefined. At each object $o$, compare $v_{io}$ to $t v_{jo}$. The larger side is permitted, and a tie consumes a ternary digit specifying left, right, or both. This gives
--   $$3^{|\{o:v_{io}=t v_{jo}\}|}$$
--   digit strings at that anchor. The digits are read by successive ternary shifts on a fraction in $[0,1)$. An agent is allowed at an object if every pair containing that agent permits it.
--
--   This is a simultaneous encoding of the pairwise choices in the fPO enumeration. Candidate graphs may still require a feasibility test.
-- source:
--   Sandomirskiy and Segal-Halevi, Efficient Fair Division with Minimal Sharing, https://arxiv.org/pdf/1908.01669v3, pp.16–18, proofs of Lemmas 3.8 and 3.9, with Corollary 2.4 on p.10. Auxiliary simultaneous pair encoding.

import Definitions.hex_4e.hex_25.Def_MinSharing_Setting
set_option autoImplicit false

/-! Pairwise threshold codes for the fPO graph enumeration of Sandomirskiy
and Segal-Halevi (arXiv:1908.01669v3, Corollary 2.4, Lemmas 3.8 and 3.9).
A threshold is the ratio on an anchor object, or 1 if that ratio is
nonpositive. Tied objects take one ternary digit apiece. -/
namespace MinSharing.PairCode
noncomputable section

abbrev Pair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

variable {n m : ℕ}

def threshold (v : Fin n → Fin m → ℝ) (p : Pair n) (a : Fin m) : ℝ :=
  let r := v p.val.1 a / v p.val.2 a
  if 0 < r then r else 1

def shift (c : ℝ) : ℝ :=
  if 3*c < 1 then 3*c else if 3*c < 2 then 3*c-1 else 3*c-2

def tail (v : Fin n → Fin m → ℝ) (p : Pair n) (t c : ℝ) : ℕ → ℝ
  | 0 => c
  | j+1 =>
    let u := tail v p t c j
    if hj : j < m then
      if v p.val.1 ⟨j,hj⟩ = t * v p.val.2 ⟨j,hj⟩ then shift u else u
    else u

def permits (v : Fin n → Fin m → ℝ) (p : Pair n) (t c : ℝ) (i : Fin n) (j : Fin m) : Prop :=
  let x := v p.val.1 j
  let y := t * v p.val.2 j
  let d := 3 * tail v p t c j.val
  (i = p.val.1 → y < x ∨ (x = y ∧ (d < 1 ∨ 2 ≤ d))) ∧
  (i = p.val.2 → x < y ∨ (x = y ∧ 1 ≤ d))

def allows (v : Fin n → Fin m → ℝ) (a : Pair n → Fin m) (c : Pair n → ℝ)
    (i : Fin n) (j : Fin m) : Prop :=
  ∀ p : Pair n, permits v p (threshold v p (a p)) (c p) i j

def count (v : Fin n → Fin m → ℝ) (p : Pair n) (a : Fin m) : ℕ :=
  3 ^ proportionalCount v p.val.1 p.val.2 (threshold v p a)

end
end MinSharing.PairCode


