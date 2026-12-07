-- Prove2me | Definitions.hex_aa.hex_4b.Def_WernerTwoCopy_Phi
-- name    : WernerTwoCopy_Phi
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:19:34.353506+00:00
-- url     : https://prove2.me/theorems/aa4be526-bcd3-516f-b50c-bd0c2a3bacb2
-- title:
--   The paired partial-trace map $\Phi(C)=(\mathrm{tr}_1C,\mathrm{tr}_2C)$ and its inner product
-- statement:
--   The paired map $\Phi:M_{d_1d_2}(\mathbb C)\to M_{d_2}(\mathbb C)\oplus M_{d_1}(\mathbb C)$, $\Phi(C)=(\mathrm{tr}_1C,\mathrm{tr}_2C)$, carries the inner product
--
--   $$
--   \langle\Phi(A),\Phi(B)\rangle=\langle\mathrm{tr}_1A,\mathrm{tr}_1B\rangle_F+\langle\mathrm{tr}_2A,\mathrm{tr}_2B\rangle_F ,
--   $$
--
--   so that $\|\Phi(C)\|^2=\|\mathrm{tr}_1C\|_F^2+\|\mathrm{tr}_2C\|_F^2$ (27). The left side of the mission's main inequality is $\|\Phi(C)\|^2$.
--
--   **Formalization Note** Only the pairing $\langle\Phi(A),\Phi(B)\rangle$ is defined; the squared norm (27) is written out as $\|\mathrm{tr}_1C\|_F^2+\|\mathrm{tr}_2C\|_F^2$ in the statements.
-- source:
--   Fraser, Huber, Pozsgay, Vona, On the two-copy distillability of Werner states and a new partial trace inequality, arXiv:2607.24309v1, Eqs. (24)–(27), p. 6

import Mathlib
import Definitions.hex_6f.hex_41.Def_WernerTwoCopy_PartialTrace
import Definitions.hex_d3.hex_40.Def_WernerTwoCopy_Inner

open Matrix
open scoped ComplexOrder

namespace WernerTwoCopy

/-!
# The pairing of the paired partial-trace map `Φ`

arXiv:2607.24309v1, Eqs. (24)–(27), p. 6. `Φ(C) = (tr₁ C, tr₂ C) ∈ M_{d2}(ℂ) ⊕ M_{d1}(ℂ)` with
`⟨(R₁, R₂), (S₁, S₂)⟩ = ⟨R₁, S₁⟩_F + ⟨R₂, S₂⟩_F`, so `‖Φ(C)‖² = ‖tr₁ C‖_F² + ‖tr₂ C‖_F²` (27).
-/

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The pairing `⟨Φ(A), Φ(B)⟩ = ⟨tr₁ A, tr₁ B⟩_F + ⟨tr₂ A, tr₂ B⟩_F` of the paired partial-trace
map `Φ(C) = (tr₁ C, tr₂ C)` (Eqs. (25)–(26)). -/
def phiInner (A B : Matrix (m × n) (m × n) ℂ) : ℂ :=
  frobInner (tr1 A) (tr1 B) + frobInner (tr2 A) (tr2 B)

end WernerTwoCopy


