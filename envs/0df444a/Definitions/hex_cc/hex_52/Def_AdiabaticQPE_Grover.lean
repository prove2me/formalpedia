-- Prove2me | Definitions.hex_cc.hex_52.Def_AdiabaticQPE_Grover
-- name    : AdiabaticQPE_Grover
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:40:40.417171+00:00
-- url     : https://prove2.me/theorems/cc525864-08d9-59b1-9951-25caef5f5507
-- title:
--   Local adiabatic Grover search: $H_G(s)$, gap $g_a$, coordinate $\Theta_a$ and DC-clocked schedule (Eqs. (75)–(81))
-- statement:
--   Let $S\subseteq\{0,\dots,N-1\}$ be a set of $M$ marked items and $a=M/N$. With the uniform state $|u\rangle=N^{-1/2}\sum_i|i\rangle$ and the marked projector $\Pi_M$, the **local adiabatic search Hamiltonian** is
--   $$
--   H_G(s)=(1-s)(I-|u\rangle\langle u|)+s(I-\Pi_M)\qquad\text{(75)}.
--   $$
--   Its gap in the invariant plane is $g_a(s)=\sqrt{a+4(1-a)(s-\tfrac12)^2}$ (78); the Roland–Cerf coordinate is $\Theta_a(s)=\int_0^s du/g_a(u)^2$ (79); for a clock $F$ and $A>0$ the **DC-clocked schedule** is defined by
--   $$
--   \Theta_a(s(t))=\Theta_a(1)\,F(t/T),\qquad T=A\,\Theta_a(1)\qquad\text{(81)}.
--   $$
--   The probability of measuring an unmarked item in a state $v$ is $\sum_{i\notin S}|v_i|^2=\|(I-\Pi_M)v\|^2$.
-- source:
--   Schmidhuber and Lloyd, Adiabatic Quantum Phase Estimation, arXiv:2605.22770v1, Appendix A.7, Eqs. (75), (78), (79), (81), pp. 16–17

import Mathlib
import Definitions.hex_3a.hex_14.Def_AdiabaticQPE_Basic

open Matrix

namespace AdiabaticQPE

/-!
# Local adiabatic Grover search with a Denjoy–Carleman clock

Schmidhuber and Lloyd, arXiv:2605.22770v1, Appendix A.7, Eqs. (75), (78), (79), (81),
pp. 16–17. The search space is `ℂ^N` with basis `Fin N`; `S ⊆ Fin N` is the set of `M` marked
items and `a = M / N`.
-/

/-- The uniform state `|u⟩ = N^{−1/2} ∑ᵢ |i⟩`. -/
noncomputable def uniformVec (N : ℕ) : Fin N → ℂ :=
  fun _ => (((Real.sqrt N)⁻¹ : ℝ) : ℂ)

/-- The projector `Π_M` onto the span of the marked items. -/
def markedProj {N : ℕ} (S : Finset (Fin N)) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun i => if i ∈ S then 1 else 0

/-- **Local adiabatic search Hamiltonian** (Eq. (75)):
`H_G(s) = (1 − s)(I − |u⟩⟨u|) + s (I − Π_M)`. -/
noncomputable def groverHam {N : ℕ} (S : Finset (Fin N)) (s : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  ((1 - s : ℝ) : ℂ) • (1 - Matrix.vecMulVec (uniformVec N) (star (uniformVec N))) +
    ((s : ℝ) : ℂ) • (1 - markedProj S)

/-- The gap `g_a(s) = √(a + 4(1 − a)(s − 1/2)²)` (Eq. (78)). -/
noncomputable def groverGap (a s : ℝ) : ℝ :=
  Real.sqrt (a + 4 * (1 - a) * (s - 1 / 2) ^ 2)

/-- The Roland–Cerf coordinate `Θ_a(s) = ∫₀^s du / g_a(u)²` (Eq. (79)). -/
noncomputable def groverAction (a s : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..s, 1 / groverGap a u ^ 2

/-- **DC-clocked local schedule** (Eq. (81)): `s(t)` with `Θ_a(s(t)) = Θ_a(1) F(t/T)`,
`T = A Θ_a(1)`. -/
noncomputable def groverSchedule (a : ℝ) (F : ℝ → ℝ) (A t : ℝ) : ℝ :=
  invOnUnit (groverAction a) (groverAction a 1 * F (t / (A * groverAction a 1)))

/-- The probability of measuring an unmarked item in the state `v`:
`∑_{i ∉ S} |vᵢ|² = ‖(I − Π_M) v‖²`. -/
noncomputable def unmarkedProb {N : ℕ} (S : Finset (Fin N)) (v : Fin N → ℂ) : ℝ :=
  ∑ i ∈ Sᶜ, Complex.normSq (v i)

end AdiabaticQPE


