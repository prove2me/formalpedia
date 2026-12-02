-- Prove2me | Definitions.hex_54.hex_11.Def_ProgCorrMFG_Approx_FrozenFlow
-- name    : ProgCorrMFG_Approx_FrozenFlow
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-01T07:00:53.056522+00:00
-- url     : https://prove2.me/theorems/5411f692-8266-51ff-b713-c2c662eefeee
-- title:
--   Frozen-flow coupling of the $N$-player game (canonical space, processes, one-player law)
-- statement:
--   Objects for a coupling proof of (6.2)–(6.3) in the proof of Theorem 6.2 (Campi–Cannerozzi–Fischer, *Correlated equilibria for mean field games with progressive strategies*, §6, pp. 15–24): the paper compares the $N$-player game with the mean field game through the auxiliary processes (6.16)–(6.17); here the comparison is made directly on one canonical probability space.
--
--   1. **Recursion.** For a step map $\mathrm{step}_t(\theta, p)$ that only reads the path $p$ up to time $t$, $\mathrm{gen}(x_0, \mathrm{step})(\theta)$ is the unique path $p$ with $p_0 = x_0(\theta)$ and $p_{t+1} = \mathrm{step}_t(\theta, p)$ for $t = 0, \dots, T-1$.
--
--   2. **Canonical space.** $\Theta = [0,1]^{T\times N} \times \mathcal X^N \times [0,1]^T \times S^N$, carrying the noises $\xi^j_{t+1}$, the initial states $X^j_0$, the randomization coins $\vartheta_t$ and the seeds $s_j$, with the product law
--   $$P_\Theta = \nu^{\otimes TN} \otimes \mathfrak m_0^{\otimes N} \otimes \nu^{\otimes T} \otimes \lambda^{\otimes N},$$
--   where $\nu$ is the uniform law on $[0,1]$. Player $j$'s suggestion is $A(s_j) \in \mathcal R$ for a map $A : S \to \mathcal R$, and player $0$ may deviate through $g_t(\vartheta_t, s_0) \in \hat{\mathcal E}_{t,N}$.
--
--   3. **Three state processes** driven by the same noises, for a fixed flow $m = (m_t)_{t=0}^T$:
--      - $\bar X$: every player follows its suggestion, $\bar X^j_{t+1} = \Psi(t, \bar X^j_t, m_t, A(s_j)(t, \bar X^j_t), \xi^j_{t+1})$;
--      - $X$ (`xact`): the $N$-player dynamics (3.2), every player $j \neq 0$ follows its suggestion and is driven by the empirical measure $\mu^{j,N}_t$ of the others, while player $0$ plays $g_t(\vartheta_t, s_0)(X^0, \mu^{0,N})$;
--      - $\hat X$ (`xhat`): as $X$, except that player $0$'s state is driven by $m_t$ instead of $\mu^{0,N}_t$.
--
--   4. **Costs.** `costAct` is player $0$'s cost $\sum_{t<T} f(t, X^0_t, \mu^{0,N}_t, \gamma_t) + F(X^0_T, \mu^{0,N}_T)$ along $X$, and `costHat` is $\sum_{t<T} f(t, \hat X^0_t, m_t, \hat\gamma_t) + F(\hat X^0_T, m_T)$ along $\hat X$.
--
--   5. **One-player law.** $\mathrm{trans}(t, x, x') = \nu\{z : \Psi(t, x, m_t, \varphi(t,x), z) = x'\}$ and $\pi^\varphi_k(x)$, the law of the state at time $k$ of a single player using $\varphi \in \mathcal R$ against the flow $m$, defined recursively from $\pi^\varphi_0 = \mathfrak m_0$. The flow $m$ is **consistent** if for every $t$ and $y$
--   $$\sum_{\varphi \in \mathcal R} \lambda(A^{-1}\{\varphi\})\, \pi^\varphi_t(y) = m_t(y),$$
--   the frozen-flow version of the consistency condition (Con) of Definition 4.3.
--
--   These objects let one state the two halves of the proof of (6.2)–(6.3): the deviating player's cost in the $N$-player game is close to its cost against the frozen flow, and the latter is the cost of a mean field game strategy modification.
-- source:
--   Campi, Cannerozzi, Fischer (2022), Correlated equilibria for mean field games with progressive strategies, arXiv:2212.01656v1, §6, proof of Theorem 6.2, pp. 15–24, processes (6.16)–(6.17) and consistency (Con) of Definition 4.3, p. 7

import Mathlib
import Definitions.hex_76.hex_19.Def_ProgCorrMFG_Approx_Model
import Definitions.hex_5a.hex_7d.Def_ProgCorrMFG_Approx_NPlayer

/-! Frozen-flow coupling objects for the proof of (6.2)–(6.3) (Theorem 6.2): a generic
finite-horizon recursion, the canonical sample space of the `N`-player game, and three state
processes driven by the same noises: `xbar` (everybody follows its suggestion and is driven by a
fixed flow `m`), `xact` (the actual `N`-player dynamics (3.2), player `0` deviating) and `xhat`
(as `xact`, but player `0` is driven by `m` instead of the empirical measure). -/

namespace ProgCorrMFG.Approx.Cpl

open MeasureTheory ProbabilityTheory unitInterval

section Gen

variable {T : ℕ} {Θ Y : Type}

/-- After `k` steps, coordinates `0, …, k` hold the solution, the others still hold `x₀ θ`. -/
noncomputable def genPath (x₀ : Θ → Y) (step : Fin T → Θ → (Fin (T + 1) → Y) → Y) (θ : Θ) :
    ℕ → Fin (T + 1) → Y
  | 0 => fun _ => x₀ θ
  | k + 1 =>
    if h : k < T then
      Function.update (genPath x₀ step θ k) ⟨k + 1, by omega⟩ (step ⟨k, h⟩ θ (genPath x₀ step θ k))
    else genPath x₀ step θ k

/-- The solution of the recursion. -/
noncomputable def gen (x₀ : Θ → Y) (step : Fin T → Θ → (Fin (T + 1) → Y) → Y) (θ : Θ) :
    Fin (T + 1) → Y := genPath x₀ step θ T

/-- `step t` only looks at the path up to time `t`. -/
def NonAntStep (step : Fin T → Θ → (Fin (T + 1) → Y) → Y) : Prop :=
  ∀ t θ p p', (∀ s : Fin (T + 1), s ≤ t.castSucc → p s = p' s) → step t θ p = step t θ p'

end Gen

/-- Canonical sample space: noises `ξ t j`, initial states, coins, seeds. -/
abbrev Th (T : ℕ) (X S : Type) (N : ℕ) : Type :=
  (Fin T → Fin N → I) × ((Fin N → X) × ((Fin T → I) × (Fin N → S)))

/-- The product law of the primitive variables. -/
noncomputable def PTh {T : ℕ} {X S : Type} [MeasurableSpace X] [MeasurableSpace S]
    (m₀ : Measure X) (lam : Measure S) (N : ℕ) : Measure (Th T X S N) :=
  (Measure.pi fun _ : Fin T => Measure.pi fun _ : Fin N => (volume : Measure I)).prod
    ((Measure.pi fun _ : Fin N => m₀).prod
      ((Measure.pi fun _ : Fin T => (volume : Measure I)).prod (Measure.pi fun _ : Fin N => lam)))

instance {T : ℕ} {X S : Type} [MeasurableSpace X] [MeasurableSpace S]
    (m₀ : Measure X) [IsProbabilityMeasure m₀] (lam : Measure S) [IsProbabilityMeasure lam]
    (N : ℕ) : IsProbabilityMeasure (PTh (T := T) m₀ lam N) := by
  unfold PTh; infer_instance

/-- The deviation of player `0`: its time-`t` component as a function of the coin and the seed. -/
abbrev Dev (T : ℕ) (X G S : Type) [Fintype X] (N : ℕ) : Type :=
  (t : Fin T) → I → S → CompN T X G (N - 1) t

section Defs

variable {T : ℕ} {X G S : Type} [Fintype X] [DecidableEq X] {N : ℕ} [NeZero N]

/-- The control of player `j` at time `t` along the path `p` (player `0` deviates by `g`). -/
noncomputable def ctrl (A : S → Strat T X G) (g : Dev T X G S N) (t : Fin T) (θ : Th T X S N)
    (p : Fin (T + 1) → Fin N → X) (j : Fin N) : G :=
  if j = 0 then (g t (θ.2.2.1 t) (θ.2.2.2 0)).1 (fun s => p s 0) (fun s => empOthers (p s) 0)
  else A (θ.2.2.2 j) t (p t.castSucc j)

variable (M : Model T X G)

/-- (6.16) with the frozen flow: every player follows its suggestion and is driven by `m`. -/
noncomputable def stepBar (m : Flow T X) (A : S → Strat T X G) :
    Fin T → Th T X S N → (Fin (T + 1) → Fin N → X) → (Fin N → X) :=
  fun t θ p j => M.Ψ t (p t.castSucc j) (m t.castSucc) (A (θ.2.2.2 j) t (p t.castSucc j)) (θ.1 t j)

/-- (6.17): player `0` deviates, everybody is driven by the empirical measures. -/
noncomputable def stepAct (A : S → Strat T X G) (g : Dev T X G S N) :
    Fin T → Th T X S N → (Fin (T + 1) → Fin N → X) → (Fin N → X) :=
  fun t θ p j => M.Ψ t (p t.castSucc j) (empOthers (p t.castSucc) j).1 (ctrl A g t θ p j) (θ.1 t j)

/-- As `stepAct`, but player `0` is driven by the frozen flow `m`. -/
noncomputable def stepHat (m : Flow T X) (A : S → Strat T X G) (g : Dev T X G S N) :
    Fin T → Th T X S N → (Fin (T + 1) → Fin N → X) → (Fin N → X) :=
  fun t θ p j => M.Ψ t (p t.castSucc j)
    (if j = 0 then m t.castSucc else (empOthers (p t.castSucc) j).1) (ctrl A g t θ p j) (θ.1 t j)

noncomputable def xbar (m : Flow T X) (A : S → Strat T X G) : Th T X S N → Fin (T + 1) → Fin N → X :=
  gen (fun θ => θ.2.1) (stepBar M m A)

noncomputable def xact (A : S → Strat T X G) (g : Dev T X G S N) :
    Th T X S N → Fin (T + 1) → Fin N → X :=
  gen (fun θ => θ.2.1) (stepAct M A g)

noncomputable def xhat (m : Flow T X) (A : S → Strat T X G) (g : Dev T X G S N) :
    Th T X S N → Fin (T + 1) → Fin N → X :=
  gen (fun θ => θ.2.1) (stepHat M m A g)

/-- Player `0`'s cost along the actual process. -/
noncomputable def costAct (A : S → Strat T X G) (g : Dev T X G S N) (θ : Th T X S N) : ℝ :=
  (∑ t : Fin T, M.f t (xact M A g θ t.castSucc 0) (empOthers (xact M A g θ t.castSucc) 0).1
      (ctrl A g t θ (xact M A g θ) 0)) +
    M.F (xact M A g θ (Fin.last T) 0) (empOthers (xact M A g θ (Fin.last T)) 0).1

/-- Player `0`'s cost along the hatted process, measured against the frozen flow `m`. -/
noncomputable def costHat (m : Flow T X) (A : S → Strat T X G) (g : Dev T X G S N)
    (θ : Th T X S N) : ℝ :=
  (∑ t : Fin T, M.f t (xhat M m A g θ t.castSucc 0) (m t.castSucc)
      (ctrl A g t θ (xhat M m A g θ) 0)) +
    M.F (xhat M m A g θ (Fin.last T) 0) (m (Fin.last T))

end Defs

section Law

variable {T : ℕ} {X G S : Type} [Fintype X] [DecidableEq X] [MeasurableSpace X]
  [DiscreteMeasurableSpace X] [Fintype G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
  [MeasurableSpace S]

/-- The one-step transition probability of a player with strategy `φ` facing the flow `m`. -/
noncomputable def trans (M : Model T X G) (m : Flow T X) (φ : Strat T X G) (t : Fin T) (x x' : X) :
    ENNReal :=
  (volume : Measure I) {z | M.Ψ t x (m t.castSucc) (φ t x) z = x'}

/-- The law of the state at time `k` of a player with strategy `φ` facing the flow `m`. -/
noncomputable def piRec (M : Model T X G) (m₀ : Measure X) (m : Flow T X) (φ : Strat T X G) :
    ℕ → X → ENNReal
  | 0 => fun x => m₀ {x}
  | k + 1 => fun x' => if h : k < T then
      ∑ x, piRec M m₀ m φ k x * trans M m φ ⟨k, h⟩ x x' else piRec M m₀ m φ k x'

/-- The consistency of the frozen flow: the one-player law at time `t` is `m_t`. -/
def Consistent (M : Model T X G) (m₀ : Measure X) (lam : Measure S) (m : Flow T X)
    (A : S → Strat T X G) : Prop :=
  ∀ (t : Fin (T + 1)) (y : X),
    ∑ φ : Strat T X G, (lam (A ⁻¹' {φ}) * piRec M m₀ m φ t.1 y).toReal = ((m t : Meas X) : X → ℝ) y

end Law

end ProgCorrMFG.Approx.Cpl


