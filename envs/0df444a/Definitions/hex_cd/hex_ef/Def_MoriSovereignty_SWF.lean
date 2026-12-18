-- Prove2me | Definitions.hex_cd.hex_ef.Def_MoriSovereignty_SWF
-- name    : MoriSovereignty_SWF
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:56:43.705555+00:00
-- url     : https://prove2.me/theorems/cdefe74a-ae5f-5a2b-ba64-576f0911ae6d
-- title:
--   Self-regarding utilitarian profiles $D$, IOC, unanimity, anonymity, geometric SRU, rates of substitution (Definitions 3–5)
-- statement:
--   A profile $\succsim_I$ is **self-regarding utilitarian** ($\succsim_I \in D$) if there are $u_{j,j} : X_j \to \mathbb R$ and $\alpha_{i,j} > 0$ such that each $\succsim_i \in \mathcal R$ is represented by $u_i(x) = \sum_j \alpha_{i,j} u_{j,j}(x_j)$. A social welfare function is $\Phi : D \to \mathcal R$.
--
--   For nonempty $J \subseteq I$, $S_J = \{(P, Q) : P_{-J} = Q_{-J}\}$; $\succsim, \succsim'$ **agree on $S_J$** if $P \succsim Q \iff P \succsim' Q$ on $S_J$.
--
--   **Definition 3 (IOC).** For $\succsim_I, \succsim'_I \in D$ and nonempty $J$ with $\succsim_i, \succsim'_i$ agreeing on $S_J$ for all $i$, $\Phi(\succsim_I)$ and $\Phi(\succsim'_I)$ agree on $S_J$.
--   **Definition 4 (unanimity).** $(\succsim, \dots, \succsim) \in D \Rightarrow \Phi(\succsim, \dots, \succsim) = \succsim$.
--   **Definition 5 (anonymity).** $\Phi(\succsim^\sigma_I) = \Phi(\succsim_I)$ for every permutation $\sigma$, where $\succsim^\sigma_{\sigma(i)} = \succsim_i$.
--   **Geometric SRU.** For every $\succsim_I \in D$ and every representation $u_i = \sum_j \alpha_{i,j} u_{j,j}$ ($\alpha_{i,j} > 0$) of the profile, $\Phi(\succsim_I)$ is represented by $u_0(x) = \sum_j \big(\prod_i \alpha_{i,j}\big)^{1/n} u_{j,j}(x_j)$.
--   **Rate of interpersonal substitution** (Appendix A.2). For $x_j \succ_{j,j} y_j$, $x_k \succ_{k,k} y_k$ and $x_{-jk}$: $\alpha, \beta \in (0,1)$ with $\alpha(x_j,x_k,x_{-jk}) + (1-\alpha)(y_j,y_k,x_{-jk}) \sim (x_j,y_k,x_{-jk})$ and $\beta(x_j,x_k,x_{-jk}) + (1-\beta)(y_j,y_k,x_{-jk}) \sim (y_j,x_k,x_{-jk})$; $\mu^{\succsim}_{j,k} = \alpha/\beta$.
--
--   **Formalization Note** $\Phi$ is a total map on profiles; every axiom quantifies over profiles in $D$. The exponent $1/n$ is `Real.rpow` with $n = |I|$.
-- source:
--   Mori, Individual Sovereignty and Other-Regarding Preferences, arXiv:2606.25904v2, §3, pp. 8–11; Appendix A.2, pp. 24–25

import Mathlib
import Definitions.hex_d9.hex_29.Def_MoriSovereignty_Outcomes
import Definitions.hex_b8.hex_62.Def_MoriSovereignty_Lottery

namespace MoriSovereignty

variable {ι : Type*} [Fintype ι] {X : ι → Type*}

/-- **Self-regarding utilitarian profiles** `D` (arXiv:2606.25904v2, §3, pp. 8–9): a profile
`≿_I` is self-regarding utilitarian if there are subutility indices `{u_{j,j}}_{j ∈ I}` and weights
`α_{i,j} > 0` such that each `≿_i` is (vNM-rational and) represented by
`u_i(x) = Σ_j α_{i,j} u_{j,j}(x_j)`.

**Formalization Note** A profile is a function `ι → Pref X`; "represented by a positive linear
combination of `{u_{j,j}}`" is `IsVNMIndex` of `x ↦ Σ_j α i j * v j (x j)` (each `≿_i ∈ R`). -/
def IsSRUProfile (p : ι → Pref (∀ j, X j)) : Prop :=
  ∃ (v : ∀ j, X j → ℝ) (α : ι → ι → ℝ), (∀ i j, 0 < α i j) ∧
    ∀ i, IsVNMIndex (p i) (fun x => ∑ j, α i j * v j (x j))

/-- `≿` and `≿'` **agree on `S_J`** (arXiv:2606.25904v2, §3, p. 10):
`S_J = {(P, Q) : P_{-J} = Q_{-J}}` and `P ≿ Q ⟺ P ≿' Q` for every `(P, Q) ∈ S_J`. -/
def AgreeOn (J : Set ι) (r r' : Pref (∀ j, X j)) : Prop :=
  ∀ P Q : Lottery (∀ j, X j), P.map (projOutside J) = Q.map (projOutside J) → (r P Q ↔ r' P Q)

/-- **Definition 3 (independence of outside concerns)** (arXiv:2606.25904v2, Definition 3, p. 10):
for any `≿_I, ≿'_I ∈ D` and nonempty `J ⊆ I` such that `≿_i` and `≿'_i` agree on `S_J` for all `i`,
`Φ(≿_I)` and `Φ(≿'_I)` agree on `S_J`.

**Formalization Note** `Φ : D → R` is encoded as a total map on profiles; every axiom and every
conclusion quantifies only over profiles in `D`, so its values outside `D` are irrelevant. -/
def IndepOutsideConcerns (Φ : (ι → Pref (∀ j, X j)) → Pref (∀ j, X j)) : Prop :=
  ∀ p p' : ι → Pref (∀ j, X j), IsSRUProfile p → IsSRUProfile p' →
    ∀ J : Set ι, J.Nonempty → (∀ i, AgreeOn J (p i) (p' i)) → AgreeOn J (Φ p) (Φ p')

/-- **Definition 4 (unanimity)** (arXiv:2606.25904v2, Definition 4, p. 11): for any `≿` with
`(≿, …, ≿) ∈ D`, `Φ(≿, …, ≿) = ≿`. -/
def Unanimous (Φ : (ι → Pref (∀ j, X j)) → Pref (∀ j, X j)) : Prop :=
  ∀ r : Pref (∀ j, X j), IsSRUProfile (fun _ : ι => r) → Φ (fun _ => r) = r

/-- **Definition 5 (anonymity)** (arXiv:2606.25904v2, Definition 5, p. 11): for any `≿_I ∈ D` and
permutation `σ`, `Φ(≿^σ_I) = Φ(≿_I)`, where `≿^σ_{σ(i)} = ≿_i`, i.e. `≿^σ_k = ≿_{σ⁻¹(k)}`. -/
def Anonymous (Φ : (ι → Pref (∀ j, X j)) → Pref (∀ j, X j)) : Prop :=
  ∀ p : ι → Pref (∀ j, X j), IsSRUProfile p → ∀ σ : Equiv.Perm ι, Φ (fun k => p (σ.symm k)) = Φ p

/-- **Geometric self-regarding utilitarianism** (arXiv:2606.25904v2, §3, p. 9): for every
`≿_I ∈ D`, every choice of self-regarding utilities `{u_{j,j}}` and weights `α_{i,j} > 0` with
`u_i(x) = Σ_j α_{i,j} u_{j,j}(x_j)` representing `≿_i`, the social preference `Φ(≿_I)` is
represented by `u_0(x) = Σ_j (Π_i α_{i,j})^{1/n} u_{j,j}(x_j)`, `n = |I|`.

**Formalization Note** The exponent `1/n` is the real power `Real.rpow` with `n = Fintype.card ι`;
the base `Π_i α_{i,j}` is positive. Quantifying over every representation is the paper's "Fix any
self-regarding utilities … and express each `u_i` as …"; footnote 11 shows the definition does not
depend on the choice. -/
def GeometricSRU (Φ : (ι → Pref (∀ j, X j)) → Pref (∀ j, X j)) : Prop :=
  ∀ (p : ι → Pref (∀ j, X j)) (v : ∀ j, X j → ℝ) (α : ι → ι → ℝ), (∀ i j, 0 < α i j) →
    (∀ i, IsVNMIndex (p i) (fun x => ∑ j, α i j * v j (x j))) →
    Represents (Φ p)
      (fun x => ∑ j, (∏ i, α i j) ^ ((1 : ℝ) / (Fintype.card ι : ℝ)) * v j (x j))

/-- **The lotteries defining the rate of interpersonal substitution** (arXiv:2606.25904v2,
Appendix A.2, pp. 24–25): `α, β ∈ (0, 1)` with
`α (x_j, x_k, x_{-jk}) + (1 − α) (y_j, y_k, x_{-jk}) ∼ (x_j, y_k, x_{-jk})` and
`β (x_j, x_k, x_{-jk}) + (1 − β) (y_j, y_k, x_{-jk}) ∼ (y_j, x_k, x_{-jk})`; the rate is
`μ^≿_{j,k}((x_j, y_j), (x_k, y_k)) = α / β`.

**Formalization Note** Outcomes are degenerate lotteries; `x_{-jk}` is carried by `z` (see
`update2`). -/
def IsRateWeights [DecidableEq ι] (r : Pref (∀ j, X j)) (j k : ι) (xj yj : X j) (xk yk : X k)
    (z : ∀ i, X i) (α β : unitInterval) : Prop :=
  0 < (α : ℝ) ∧ (α : ℝ) < 1 ∧ 0 < (β : ℝ) ∧ (β : ℝ) < 1 ∧
    Indiff r (Lottery.mix α (Lottery.pure (update2 z j xj k xk)) (Lottery.pure (update2 z j yj k yk)))
      (Lottery.pure (update2 z j xj k yk)) ∧
    Indiff r (Lottery.mix β (Lottery.pure (update2 z j xj k xk)) (Lottery.pure (update2 z j yj k yk)))
      (Lottery.pure (update2 z j yj k xk))

end MoriSovereignty


