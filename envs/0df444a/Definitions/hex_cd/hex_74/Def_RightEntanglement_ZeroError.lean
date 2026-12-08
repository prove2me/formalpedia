-- Prove2me | Definitions.hex_cd.hex_74.Def_RightEntanglement_ZeroError
-- name    : RightEntanglement_ZeroError
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:34:08.237348+00:00
-- url     : https://prove2.me/theorems/cd746a1a-f7fe-5566-82d4-5d35d3e8968b
-- title:
--   Classical channels, confusability graphs, zero-error codes (8), $\alpha^*$, $\alpha^*_{\mathrm{ME}}$ and the game graph $\Gamma_G$
-- statement:
--   A **finite classical channel** $N$ is given by $N(o\mid v)\ge0$ with $\sum_oN(o\mid v)=1$. Its **confusability graph** has the inputs as vertices; distinct $v,w$ are adjacent iff $N(o|v)N(o|w)>0$ for some output $o$. Write $v\simeq w$ if $v=w$ or $vw\in E(H)$.
--
--   An **$M$-message code** on a graph $H$ (Eq. (8)) is a positive definite density matrix $\rho$ and positive semidefinite $\beta^i_v$ ($1\le i\le M$, $v\in V(H)$) on a common $\mathbb C^n$ with
--   $$\sum_v\beta^i_v=\rho\ (\text{all } i),\qquad \operatorname{Tr}(\beta^i_v\beta^j_w)=0\ (i\ne j,\ v\simeq w).$$
--   $\alpha^*(H)$ is the largest $M$ for which a code exists; $\alpha^*_{\mathrm{ME}}(H)$ the largest with $\rho=I_n/n$ (Eq. (9)). A code **uses** a bipartite pure state $\chi$ if $\rho$ is Bob's reduced state of $\chi$.
--
--   The **game graph** $\Gamma_G$ has vertices $(X\times A)\sqcup(Y\times B)$; each answer block $\{x\}\times A$, $\{y\}\times B$ is a clique, $(x,a)\sim(y,b)$ iff $V(a,b|x,y)=0$, and there are no other edges.
--
--   For $\lambda_1,\dots,\lambda_d$: $|\psi_D\rangle=\sum_r\lambda_r|r,r\rangle$ and $|\chi_D\rangle=(\sum_r\lambda_r)^{-1/2}\sum_r\sqrt{\lambda_r}|r,r\rangle$ (Eq. (29)).
--
--   **Formalization Note** $\alpha^*$ is defined through the operator characterization (8), as the paper does ("the largest feasible $M$"). The feasible sets are nonempty ($M=0$) and bounded by the number of vertices (Lemma 5), so the suprema in $\mathbb N$ are maxima. The channel $N_G$ is specified through its confusability graph, so codes for $N_G$ are codes on $\Gamma_G$.
-- source:
--   L. Mančinska, The right entanglement for perfect nonlocality and zero-error communication, arXiv:2610.06512v1, Section 2.3, p. 8, Eqs. (8)-(9); Section 4.1, pp. 13-14; Theorem 6, Eq. (29), p. 14

import Definitions.hex_b3.hex_c2.Def_RightEntanglement_Games

open scoped ComplexOrder Matrix

namespace RightEntanglement

/-!
# Classical channels, confusability graphs and entanglement-assisted zero-error codes

L. Mančinska, arXiv:2610.06512v1, Section 2.3 (p. 8, Eqs. (8)-(9)), Section 4.1 (pp. 13-14),
Theorem 6 (p. 14, Eq. (29)).

* `Channel V O`: a finite classical channel, `N(o | v) ≥ 0`, `∑_o N(o | v) = 1`.
* `confusabilityGraph N`: distinct inputs `v, w` are adjacent iff `N(o|v) N(o|w) > 0` for some `o`.
* `Simeq H v w`: `v = w` or `vw ∈ E(H)` (`v ≃ w`).
* `IsCode H ρ β` (Eq. (8)): `ρ` a positive definite density matrix, `β i v ⪰ 0`,
  `∑_v β^i_v = ρ` for every message `i`, and `Tr(β^i_v β^j_w) = 0` for `i ≠ j`, `v ≃ w`.
* `alphaStar H = α*(H)`: the largest `M` for which an `M`-message code (8) exists, on some `ℂ^n`.
  `alphaStarME H = α*_ME(H)`: the same with `ρ = I_n / n` (Eq. (9)).
* `CodeUsing H M χ`: an `M`-message code (8) whose `ρ` is Bob's reduced state of the bipartite
  pure state `χ` (the code uses the shared state `χ`, Section 2.3).
* `gameGraph G = Γ_G` on `(X × A) ⊔ (Y × B)`: each answer block `{x} × A`, `{y} × B` is a clique,
  `(x, a) ~ (y, b)` iff `V(a, b | x, y) = 0`, no other edges (Section 4.1).
* `psiD lam = ∑_r λ_r |r, r⟩` and `chiD lam = (Tr D)^{-1/2} ∑_r √λ_r |r, r⟩` (Eq. (29)).

**Formalization Note.** `α*` is defined through the operator characterization (8), which is how the
paper defines it ("the largest feasible M", p. 8). The feasible set is nonempty (`M = 0`) and
bounded (by the number of vertices, Lemma 5), so `sSup` in `ℕ` is its maximum. The channel `N_G` of
Section 4.1 is specified only through its confusability graph, so codes for `N_G` are codes (8) on
`gameGraph G`.
-/

/-- A finite classical channel `N(o | v)`. -/
structure Channel (V O : Type) [Fintype O] where
  N : V → O → ℝ
  nonneg : ∀ v o, 0 ≤ N v o
  sum_one : ∀ v, ∑ o, N v o = 1

variable {V : Type}

/-- The confusability graph: `v ≠ w` adjacent iff `N(o|v) N(o|w) > 0` for some output `o`. -/
def confusabilityGraph {O : Type} [Fintype O] (N : Channel V O) : SimpleGraph V :=
  SimpleGraph.fromRel fun v w => ∃ o, 0 < N.N v o * N.N w o

/-- `v ≃ w`: `v = w` or `v` and `w` are adjacent. -/
def Simeq (H : SimpleGraph V) (v w : V) : Prop :=
  v = w ∨ H.Adj v w

/-- The operator conditions (8) of an `M`-message entanglement-assisted zero-error code on `H`. -/
def IsCode [Fintype V] (H : SimpleGraph V) {M : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix ι ι ℂ) (β : Fin M → V → Matrix ι ι ℂ) : Prop :=
  ρ.PosDef ∧ ρ.trace = 1 ∧ (∀ i v, (β i v).PosSemidef) ∧ (∀ i, ∑ v, β i v = ρ) ∧
    ∀ i j v w, i ≠ j → Simeq H v w → (β i v * β j w).trace = 0

/-- `α*(H)`: the largest number of messages of a code (8). -/
noncomputable def alphaStar [Fintype V] (H : SimpleGraph V) : ℕ :=
  sSup {M : ℕ | ∃ (n : ℕ) (ρ : Matrix (Fin n) (Fin n) ℂ) (β : Fin M → V → Matrix (Fin n) (Fin n) ℂ),
    IsCode H ρ β}

/-- `α*_ME(H)`: the largest number of messages of a code (8) with `ρ = I_n / n`. -/
noncomputable def alphaStarME [Fintype V] (H : SimpleGraph V) : ℕ :=
  sSup {M : ℕ | ∃ (n : ℕ) (β : Fin M → V → Matrix (Fin n) (Fin n) ℂ),
    IsCode H ((n : ℂ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ)) β}

/-- An `M`-message code (8) on `H` using the shared pure state `χ`: `ρ` is Bob's reduced state. -/
def CodeUsing [Fintype V] (H : SimpleGraph V) (M : ℕ) {κ : Type} [Fintype κ] [DecidableEq κ]
    (χ : κ × κ → ℂ) : Prop :=
  ∃ β : Fin M → V → Matrix κ κ ℂ, IsCode H (reducedB χ) β

variable {X Y A B : Type}

/-- The edge relation of `Γ_G` before symmetrization. -/
def gameRel (G : Game X Y A B) : (X × A ⊕ Y × B) → (X × A ⊕ Y × B) → Prop
  | .inl (x, a), .inl (x', a') => x = x' ∧ a ≠ a'
  | .inr (y, b), .inr (y', b') => y = y' ∧ b ≠ b'
  | .inl (x, a), .inr (y, b) => G.V x y a b = false
  | .inr _, .inl _ => False

/-- The game graph `Γ_G` on `(X × A) ⊔ (Y × B)` (Section 4.1). -/
def gameGraph (G : Game X Y A B) : SimpleGraph (X × A ⊕ Y × B) :=
  SimpleGraph.fromRel (gameRel G)

/-- `|ψ_D⟩ = ∑_r λ_r |r, r⟩` (Eq. (29)). -/
def psiD {d : ℕ} (lam : Fin d → ℝ) : Fin d × Fin d → ℂ :=
  fun p => if p.1 = p.2 then (lam p.1 : ℂ) else 0

/-- `|χ_D⟩ = (Tr D)^{-1/2} ∑_r √λ_r |r, r⟩` (Eq. (29)). -/
noncomputable def chiD {d : ℕ} (lam : Fin d → ℝ) : Fin d × Fin d → ℂ :=
  fun p => if p.1 = p.2 then ((Real.sqrt (lam p.1) / Real.sqrt (∑ r, lam r) : ℝ) : ℂ) else 0

end RightEntanglement


