-- Prove2me | Definitions.hex_71.hex_bd.Def_XiaoAffineDiag_IsLocalInstance
-- name    : XiaoAffineDiag_IsLocalInstance
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:39:42.431766+00:00
-- url     : https://prove2.me/theorems/71bddb20-a231-508f-9e5f-787dd60f4e35
-- title:
--   Cost-model assumptions of Section S4.3 (gates per layer, gate support, check count, light cones)
-- statement:
--   For a constant $c$, a circuit with $T$ layers on $n$ qubits and checks $M_1,\dots,M_m$ satisfy the assumptions of Section S4.3 when:
--   - every layer has at most $cn$ gate locations, and every gate acts on at most $c$ qubits;
--   - there are $m\le cnT$ measured outcomes;
--   - **local backward light cones**: check $i$ comes with an interval $[t_0(i),t_1(i))$ of at most $c$ consecutive fault positions. Every single-qubit Pauli fault $X_q$ or $Z_q$ at a position outside the interval, propagated to the input as $E=U_{1,j}^\dagger PU_{1,j}$, has trivial group commutator with the propagated check: $[E^\dagger,M_i^{\rm ini}]=I$.
--
--   Faults at a position are products of single-qubit faults, so all their commutators with $M_i^{\rm ini}$ are then trivial. The intervals belong to the instance, because the detector structure ("consecutive measurements of the same conserved check") is part of the circuit's design. The bounds of Eqs. (S43) and (S50) are written $\big(m+(n+1)(T+1)\big)(n+1)^2(T+1)+m(n+1)^3$ and $(n+1)^3(T+1)$: the same order as the paper's $(m+nT)n^2T+mn^3$ and $n^3T$ for $n,T\ge1$, and positive at the boundary.
-- source:
--   Xiao, Hangleiter, Bonilla Ataides, Mehta, Menon, Lukin, Gullans, Efficient fidelity simulation of high-rate magic distillation circuits, arXiv:2610.03605v1, Section S4.3, Eqs. (S40)-(S43), SM pp. 9-10 (PDF pp. 16-17)

import Mathlib
import Definitions.hex_e2.hex_ea.Def_XiaoAffineDiag_PauliString
import Definitions.hex_a9.hex_64.Def_XiaoAffineDiag_adGroup
import Definitions.hex_7e.hex_91.Def_XiaoAffineDiag_noisyMat

/-!
# The cost-model assumptions of Section S4.3

arXiv:2610.03605v1, Section S4.3, SM pp. 9–10 (PDF pp. 16–17), Eqs. (S40)–(S43).

For a constant `c`, a circuit `C` on `n` qubits with `T` layers and checks `M_1, …, M_m`:

* every layer has at most `c·n` gate locations; every gate acts on at most `c` qubits;
* `m ≤ c·n·T` measured outcomes;
* local backward light cones: check `i` comes with an interval `[t₀(i), t₁(i))` of at most `c`
  consecutive fault positions such that every single-qubit Pauli fault `X_q`, `Z_q` at a position
  `j` outside the interval, propagated to the input (`E = U_{1,j}† P U_{1,j}`), has trivial group
  commutator with the propagated check: `[E†, M_i^ini] = I`. (Faults at a position are products of
  such single-qubit faults, so all their commutators with `M_i^ini` are then trivial.)

The intervals are part of the instance, as the detector structure ("consecutive measurements of
the same conserved check") is part of the circuit's design.
-/

open Matrix

namespace XiaoAffineDiag

/-- The Section S4.3 assumptions with constant `c` and light-cone intervals `[t₀ i, t₁ i)`. -/
def IsLocalInstance {n m : ℕ} (c : ℕ) (C : Circuit n) (M : Fin m → PauliString n)
    (t₀ t₁ : Fin m → ℕ) : Prop :=
  (∀ L ∈ C, L.length ≤ c * n) ∧
  (∀ L ∈ C, ∀ g ∈ L, g.support.card ≤ c) ∧
  m ≤ c * n * C.length ∧
  ∀ i : Fin m, t₀ i ≤ t₁ i ∧ t₁ i ≤ t₀ i + c ∧
    ∀ j : Fin (C.length + 1), ((j : ℕ) < t₀ i ∨ t₁ i ≤ (j : ℕ)) →
      ∀ q : Fin n, ∀ P ∈ ({xGate q, zMat (unitBits q)} : Set (Op n)),
        (backprop C j P)ᴴ * mIni C (pauliMat (M i)) * backprop C j P *
          (mIni C (pauliMat (M i)))ᴴ = 1

/-- The preprocessing bound `(m + nT) n² T + m n³` of Eq. (S43), with `n + 1`, `T + 1` in place of
`n`, `T` (the same order for `n, T ≥ 1`, and positive at the boundary). -/
def preBound (n m T : ℕ) : ℕ := (m + (n + 1) * (T + 1)) * (n + 1) ^ 2 * (T + 1) + m * (n + 1) ^ 3

/-- The per-sample bound `n³ T` of Eq. (S50), with `n + 1`, `T + 1` in place of `n`, `T`. -/
def sampleBound (n T : ℕ) : ℕ := (n + 1) ^ 3 * (T + 1)

end XiaoAffineDiag


