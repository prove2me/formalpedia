-- Prove2me | Definitions.hex_c9.hex_fd.Def_Prove2MeChaudharyKhmiriMazhouda
-- name    : Prove2MeChaudharyKhmiriMazhouda
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:09:16.380457+00:00
-- url     : https://prove2.me/theorems/c9fd806b-ecd0-5c5b-875e-31b939c20ad0
-- title:
--   A unitary twist refutes monotonicity of the real parts of automorphic Li coefficients — definitions
-- statement:
--   The character vanishes on zero and is 1 and −1 on the other two residues. Its continued Dirichlet L-function is multiplied by the completed gamma and conductor factors and shifted by 8i. Each zero within the critical strip and the symmetric cutoff contributes with its analytic multiplicity to the Li sum.
-- source:
--   Chaudhary, Khmiri and Mazhouda, A note on the behavior of the Li coefficients for automorphic L-functions, p. 116, https://files.ele-math.com/articles/jca-28-07.pdf#page=10

import Mathlib

namespace Prove2MeChaudharyKhmiriMazhouda

def character (a : ZMod 3) : ℂ := if a=0 then 0 else if a=1 then 1 else -1

noncomputable def completed (s : ℂ) : ℂ :=
  let w := s+8*Complex.I
  (3/(Real.pi : ℂ))^((w+1)/2) *
  Complex.Gamma ((w+1)/2) * ZMod.LFunction character w

noncomputable def logDerivative (s : ℂ) : ℂ := deriv completed s/completed s

noncomputable def liCutoff (n : ℕ) (T : ℝ) : ℂ := by
  classical
  exact ∑' ρ : ℂ, if completed ρ=0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T then
    (analyticOrderNatAt completed ρ : ℂ)*(1-(1-1/ρ)^n) else 0

end Prove2MeChaudharyKhmiriMazhouda


