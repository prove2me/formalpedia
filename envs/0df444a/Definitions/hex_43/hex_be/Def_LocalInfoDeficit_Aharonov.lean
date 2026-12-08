-- Prove2me | Definitions.hex_43.hex_be.Def_LocalInfoDeficit_Aharonov
-- name    : LocalInfoDeficit_Aharonov
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:07:37.858787+00:00
-- url     : https://prove2.me/theorems/43bee3c0-572b-5e09-9cdd-05f7fa06649b
-- title:
--   The Aharonov state $\psi^N_A$
-- statement:
--   For $N$ parties, each holding one subsystem of dimension $N$, the **Aharonov state** is the antisymmetrization
--
--   $$
--   |\psi^N_A\rangle=\frac1{\sqrt{N!}}\sum_{\pi\in S_N}\operatorname{sgn}(\pi)\,|\pi(0)\,\pi(1)\cdots\pi(N-1)\rangle
--   $$
--
--   (eq. (59)), where party $j$ holds the $j$-th digit. Eq. (58) is the case $N=3$, unnormalized.
-- source:
--   M. Horodecki, P. Horodecki, R. Horodecki, J. Oppenheim, A. Sen(De), U. Sen, B. Synak, Local versus non-local information in quantum information theory: formalism and phenomena, arXiv:quant-ph/0410090v1, Section VIII C, eqs. (58)-(59), p. 20

import Mathlib
import Definitions.hex_1c.hex_bd.Def_LocalInfoDeficit_Config

open Matrix

namespace LocalInfoDeficit

/-!
# The Aharonov state

arXiv:quant-ph/0410090v1, Section VIII C, eqs. (58)-(59), p. 20.

`N` parties, each holding one subsystem of dimension `N` (subsystems `Fin N`, party `j` holds
subsystem `j`, `aharonovDim N j = N`). The Aharonov state is the antisymmetrization
`|ψ_N⟩ = (1/√N!) Σ_{π ∈ S_N} sgn(π) |π(0) π(1) … π(N−1)⟩` (eq. (59); (58) is `N = 3`,
unnormalized): `aharonovVec N x = sgn(π)/√N!` if the basis string `x` is the permutation `π`, and
`0` otherwise.
-/

/-- Dimensions: each of the `N` subsystems has dimension `N`. -/
def aharonovDim (N : ℕ) : Fin N → ℕ := fun _ => N

/-- The Aharonov vector `ψ_N` (eq. (59)). -/
noncomputable def aharonovVec (N : ℕ) (x : Sp (aharonovDim N)) : ℂ :=
  ∑ π : Equiv.Perm (Fin N),
    if ∀ j : Fin N, ((x j : ℕ) = (π j : ℕ)) then
      ((Equiv.Perm.sign π : ℤ) : ℂ) / ((Real.sqrt (Nat.factorial N) : ℝ) : ℂ) else 0

/-- The Aharonov state `|ψ_N⟩⟨ψ_N|`. -/
noncomputable def aharonovState (N : ℕ) : Matrix (Sp (aharonovDim N)) (Sp (aharonovDim N)) ℂ :=
  pureDens (aharonovVec N)

end LocalInfoDeficit


