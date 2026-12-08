-- Prove2me | Definitions.hex_12.hex_9e.Def_QuditUnruh_Regions
-- name    : QuditUnruh_Regions
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:09:15.142458+00:00
-- url     : https://prove2.me/theorems/129e8254-cdce-50fa-8e9e-56837ff95bb6
-- title:
--   The capacity regions $\mathcal C_{CQ},\mathcal C_{CE},\mathcal C_{CQE}$ (10)-(18), $\mathcal C_{RPS}$ (19)-(24) and the dynamic capacity objectives
-- statement:
--   For a channel $\mathcal N$ (isometric extension $V$):
--
--   1. A state (11) is an ensemble $\{p_X(x),\varphi_x^{AA'}\}$: finite alphabet, distribution $p_X$, pure $\varphi_x$ with a reference $A$ of any finite dimension. Its entropic quantities are $I(X;B)=H(B)-H(B|X)$, $I(A\rangle BX)=H(B|X)-H(AB|X)$, $I(AX;B)=H(A|X)+H(B)-H(AB|X)$, with $H(B|X)=\sum_xp_X(x)H(\mathcal N(\varphi_x^{A'}))$, etc.
--   2. One-shot, one-state regions: $\mathcal C^{(1)}_{CQ,\rho}$: $C,Q\ge0$, $C\le I(X;B)$, $Q\le I(A\rangle BX)$; $\mathcal C^{(1)}_{CE,\rho}$: $C\le I(AX;B)$ (13), $E\ge H(A|X)$ (14); $\mathcal C^{(1)}_{CQE,\rho}$: (16)-(18). One-shot regions are their unions over the states (11).
--   3. $\mathcal C_{CQ}(\mathcal N)=\overline{\bigcup_{k\ge1}\frac1k\mathcal C^{(1)}_{CQ}(\mathcal N^{\otimes k})}$ (10), and likewise (12), (15).
--   4. A state (24) is $\{p_{X,Y}(x,y),\rho_{x,y}^{A'}\}$; $I(YX;B)=H(B)-H(B|XY)$, $I(Y;B|X)=H(B|X)-H(B|XY)$, $I(Y;E|X)=H(E|X)-H(E|XY)$. $\mathcal C^{(1)}_{RPS,\rho}$ is given by (21)-(23), and $\mathcal C_{RPS}$ is the closure of the regularized union (19).
--   5. The objective of $D_{\lambda,\mu}$ (43): $I(AX;B)+\lambda I(A\rangle BX)+\mu(I(X;B)+I(A\rangle BX))$; the objective of $P_{\lambda,\mu}$ (p. 17): $I(YX;B)+\lambda[H(B|X)-H(E|X)]+\mu[H(B)-H(E|X)]$, over two-label ensembles with pure $\psi_{x,y}$.
--
--   **Formalization Note.** Entropies are in $[0,\infty]$ (natural logarithm); a state enters a region only if the entropies it uses are finite. This excludes no state of the channels of this paper. CQ rates are nonnegative; CE, CQE and RPS rates are as in the printed inequalities ($E$ in CE is consumption, $E$ in CQE and $S$ in RPS are signed generation rates). The overline in (10), (12), (15), (19) is a closure.
-- source:
--   Jochym-O'Connor, Brádler, Wilde, Trade-off coding for universal qudit cloners motivated by the Unruh effect, arXiv:1103.0286v2, Sections 2.3-2.4, Eqs. (10)-(24) (pp. 4-6), Definition 11 (p. 10), p. 17

import Mathlib
import Definitions.hex_44.hex_01.Def_QuditUnruh_Entropy
import Definitions.hex_e0.hex_00.Def_QuditUnruh_Channel

/-!
# Capacity regions: CQ, CE, CQE (Eqs. (10)-(18)) and private dynamic RPS (Eqs. (19)-(24)),
# and the dynamic capacity formulas (Definition 11, p. 17)

Jochym-O'Connor, Brádler, Wilde, arXiv:1103.0286v2, Section 2.3-2.4 (pp. 4-6), Definition 11
(p. 10) and the private dynamic capacity formula (p. 17).

* (10) `C_CQ(N) ≡ closure(⋃_{k≥1} (1/k) C^(1)_CQ(N^{⊗k}))`, `C^(1)_CQ(N) ≡ ⋃_ρ C^(1)_{CQ,ρ}(N)`;
  "the one-shot, one-state region `C^(1)_{CQ,ρ}(N)` is the set of all `C, Q ≥ 0` that satisfy
  `C ≤ I(X;B)_ρ`, `Q ≤ I(A⟩BX)_ρ`, where the state `ρ` has the form
  `ρ^{XABE} ≡ ∑_x p_X(x)|x⟩⟨x|^X ⊗ U_N^{A'→BE}(φ_x^{AA'})` (11) and the states `φ_x^{AA'}` are
  pure."
* (12)-(14) `C_CE`: `C ≤ I(AX;B)_ρ` (13), `E ≥ H(A|X)_ρ` (14).
* (15)-(18) `C_CQE`: `C + 2Q ≤ I(AX;B)_ρ` (16), `Q + E ≤ I(A⟩BX)_ρ` (17),
  `C + Q + E ≤ I(X;B)_ρ + I(A⟩BX)_ρ` (18).
* (19)-(24) `C_RPS`: `R + P ≤ I(YX;B)_ρ` (21), `P + S ≤ I(Y;B|X)_ρ − I(Y;E|X)_ρ` (22),
  `R + P + S ≤ I(YX;B)_ρ − I(Y;E|X)_ρ` (23), for
  `ρ^{XYBE} = ∑_{x,y} p_{X,Y}(x,y)|x⟩⟨x|^X ⊗ |y⟩⟨y|^Y ⊗ U_N^{A'→BE}(ρ_{x,y}^{A'})` (24).

Entropic quantities of a classical-quantum state with classical `X` (and `Y`) are expanded in
conditional entropies, `H(B|X) = ∑_x p_X(x) H(B)_{ρ_x}`:
`I(X;B) = H(B) − H(B|X)`, `I(A⟩BX) = H(B|X) − H(AB|X)`, `I(AX;B) = H(A|X) + H(B) − H(AB|X)`,
`I(YX;B) = H(B) − H(B|XY)`, `I(Y;B|X) = H(B|X) − H(B|XY)`, `I(Y;E|X) = H(E|X) − H(E|XY)`.
Entropies are computed in `[0, ∞]` and a state enters a region only when the entropies it uses
are finite (`FiniteEntropies`); for the channels of this paper every input gives finite
entropies, so the clause excludes no state.
-/

open scoped ENNReal

namespace QuditUnruh

/-! ## Pure-state ensembles (11) -/

/-- An ensemble `{p_X(x), φ_x^{AA'}}` of (11): a finite alphabet `X = Fin m`, a distribution
`p : Fin m → ℝ`, and for each `x` a pure state `|φ_x⟩ ∈ ℂ^r ⊗ ℂ^{A'}` with a reference system
`A = ℂ^r` of any finite dimension (amplitudes `φ x (i, a) = ⟨i, a|φ_x⟩`). Validity is
`PureEnsemble.IsValid`. -/
structure PureEnsemble (A : Type) where
  /-- Alphabet size `|X|`. -/
  m : ℕ
  /-- Reference dimension `|A|`. -/
  r : ℕ
  /-- The distribution `p_X`. -/
  p : Fin m → ℝ
  /-- The amplitudes of `|φ_x⟩^{AA'}`. -/
  φ : Fin m → Fin r × A → ℂ

namespace PureEnsemble

variable {A : Type} [Fintype A]

/-- `p_X` is a probability distribution and every `|φ_x⟩` is a unit vector. -/
def IsValid (S : PureEnsemble A) : Prop :=
  (∀ x, 0 ≤ S.p x) ∧ ∑ x, S.p x = 1 ∧ ∀ x, ∑ i, ‖S.φ x i‖ ^ 2 = 1

/-- `φ_x^{AA'} = |φ_x⟩⟨φ_x|` on `ℂ^r ⊗ A'`. -/
def pureState (S : PureEnsemble A) (x : Fin S.m) : Matrix (Fin S.r × A) (Fin S.r × A) ℂ :=
  fun i j => S.φ x i * star (S.φ x j)

/-- The channel input `ρ_x^{A'} = Tr_A φ_x^{AA'}`. -/
def inputState (S : PureEnsemble A) (x : Fin S.m) : Matrix A A ℂ :=
  fun a a' => ∑ i, S.φ x (i, a) * star (S.φ x (i, a'))

/-- The reference marginal `φ_x^A = Tr_{A'} φ_x^{AA'}`. -/
def refState (S : PureEnsemble A) (x : Fin S.m) : Matrix (Fin S.r) (Fin S.r) ℂ :=
  fun i i' => ∑ a, S.φ x (i, a) * star (S.φ x (i', a))

/-- The average input `ρ^{A'} = ∑_x p_X(x) ρ_x^{A'}`. -/
def avgInput (S : PureEnsemble A) : Matrix A A ℂ :=
  ∑ x, (S.p x : ℂ) • S.inputState x

variable {B E : Type}

/-- `H(B)_ρ` for the state (11) of the channel with isometric extension `V`. -/
noncomputable def entB (V : B × E → A → ℂ) (S : PureEnsemble A) : ℝ≥0∞ :=
  vnEntropy (chanB V S.avgInput)

/-- `H(B|X)_ρ = ∑_x p_X(x) H(N(ρ_x^{A'}))`. -/
noncomputable def entBgX (V : B × E → A → ℂ) (S : PureEnsemble A) : ℝ≥0∞ :=
  ∑ x, ENNReal.ofReal (S.p x) * vnEntropy (chanB V (S.inputState x))

/-- `H(E|X)_ρ = ∑_x p_X(x) H(N^C(ρ_x^{A'}))`. -/
noncomputable def entEgX (V : B × E → A → ℂ) (S : PureEnsemble A) : ℝ≥0∞ :=
  ∑ x, ENNReal.ofReal (S.p x) * vnEntropy (chanE V (S.inputState x))

/-- `H(AB|X)_ρ = ∑_x p_X(x) H((id_A ⊗ N)(φ_x^{AA'}))`. -/
noncomputable def entABgX (V : B × E → A → ℂ) (S : PureEnsemble A) : ℝ≥0∞ :=
  ∑ x, ENNReal.ofReal (S.p x) * vnEntropy (chanBRef V (S.pureState x))

/-- `H(A|X)_ρ = ∑_x p_X(x) H(φ_x^A)`. -/
noncomputable def entAgX (S : PureEnsemble A) : ℝ≥0∞ :=
  ∑ x, ENNReal.ofReal (S.p x) * vnEntropy (S.refState x)

/-- The entropies entering (11)-(18) are finite. -/
def FiniteEntropies (V : B × E → A → ℂ) (S : PureEnsemble A) : Prop :=
  entB V S ≠ ⊤ ∧ entBgX V S ≠ ⊤ ∧ entABgX V S ≠ ⊤ ∧ entAgX S ≠ ⊤

/-- Holevo information `I(X;B)_ρ = H(B) − H(B|X)`. -/
noncomputable def holevo (V : B × E → A → ℂ) (S : PureEnsemble A) : ℝ :=
  (entB V S).toReal - (entBgX V S).toReal

/-- Coherent information `I(A⟩BX)_ρ = H(B|X) − H(AB|X)`. -/
noncomputable def cohInfo (V : B × E → A → ℂ) (S : PureEnsemble A) : ℝ :=
  (entBgX V S).toReal - (entABgX V S).toReal

/-- Mutual information `I(AX;B)_ρ = H(AX) + H(B) − H(AXB) = H(A|X) + H(B) − H(AB|X)`. -/
noncomputable def mutInfo (V : B × E → A → ℂ) (S : PureEnsemble A) : ℝ :=
  (entAgX S).toReal + (entB V S).toReal - (entABgX V S).toReal

end PureEnsemble

open PureEnsemble

variable {A B E : Type} [Fintype A]

/-! ## One-shot, one-state regions -/

/-- `C^(1)_{CQ,ρ}(N)`: all `(C, Q)` with `C, Q ≥ 0`, `C ≤ I(X;B)_ρ`, `Q ≤ I(A⟩BX)_ρ`. -/
noncomputable def stateRegionCQ (V : B × E → A → ℂ) (S : PureEnsemble A) : Set (ℝ × ℝ) :=
  {x | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 ≤ holevo V S ∧ x.2 ≤ cohInfo V S}

/-- `C^(1)_{CE,ρ}(N)`: all `(C, E)` with `C ≤ I(AX;B)_ρ` (13), `E ≥ H(A|X)_ρ` (14); `E` is the
entanglement consumption rate. -/
noncomputable def stateRegionCE (V : B × E → A → ℂ) (S : PureEnsemble A) : Set (ℝ × ℝ) :=
  {x | x.1 ≤ mutInfo V S ∧ (entAgX S).toReal ≤ x.2}

/-- `C^(1)_{CQE,ρ}(N)`: all `(C, Q, E)` with (16)-(18); `E` is the (signed) entanglement
generation rate. -/
noncomputable def stateRegionCQE (V : B × E → A → ℂ) (S : PureEnsemble A) :
    Set (ℝ × ℝ × ℝ) :=
  {x | x.1 + 2 * x.2.1 ≤ mutInfo V S ∧ x.2.1 + x.2.2 ≤ cohInfo V S ∧
    x.1 + x.2.1 + x.2.2 ≤ holevo V S + cohInfo V S}

/-! ## One-shot regions (unions over the states (11)) -/

/-- `C^(1)_CQ(N) = ⋃_ρ C^(1)_{CQ,ρ}(N)`. -/
noncomputable def oneShotCQ (V : B × E → A → ℂ) : Set (ℝ × ℝ) :=
  {x | ∃ S : PureEnsemble A, S.IsValid ∧ FiniteEntropies V S ∧ x ∈ stateRegionCQ V S}

/-- `C^(1)_CE(N) = ⋃_ρ C^(1)_{CE,ρ}(N)`. -/
noncomputable def oneShotCE (V : B × E → A → ℂ) : Set (ℝ × ℝ) :=
  {x | ∃ S : PureEnsemble A, S.IsValid ∧ FiniteEntropies V S ∧ x ∈ stateRegionCE V S}

/-- `C^(1)_CQE(N) = ⋃_ρ C^(1)_{CQE,ρ}(N)`. -/
noncomputable def oneShotCQE (V : B × E → A → ℂ) : Set (ℝ × ℝ × ℝ) :=
  {x | ∃ S : PureEnsemble A, S.IsValid ∧ FiniteEntropies V S ∧ x ∈ stateRegionCQE V S}

/-! ## Regularized capacity regions (10), (12), (15) -/

/-- `C_CQ(N) = closure(⋃_{k≥1} (1/k) C^(1)_CQ(N^{⊗k}))` (10). -/
noncomputable def capCQ (V : B × E → A → ℂ) : Set (ℝ × ℝ) :=
  closure {x | ∃ n : ℕ, 1 ≤ n ∧ ∃ y ∈ oneShotCQ (tensorPow V n), x = (1 / (n : ℝ)) • y}

/-- `C_CE(N) = closure(⋃_{k≥1} (1/k) C^(1)_CE(N^{⊗k}))` (12). -/
noncomputable def capCE (V : B × E → A → ℂ) : Set (ℝ × ℝ) :=
  closure {x | ∃ n : ℕ, 1 ≤ n ∧ ∃ y ∈ oneShotCE (tensorPow V n), x = (1 / (n : ℝ)) • y}

/-- `C_CQE(N) = closure(⋃_{k≥1} (1/k) C^(1)_CQE(N^{⊗k}))` (15). -/
noncomputable def capCQE (V : B × E → A → ℂ) : Set (ℝ × ℝ × ℝ) :=
  closure {x | ∃ n : ℕ, 1 ≤ n ∧ ∃ y ∈ oneShotCQE (tensorPow V n), x = (1 / (n : ℝ)) • y}

/-! ## The quantum dynamic capacity formula (Definition 11) -/

/-- The objective of the quantum dynamic capacity formula (43),
`I(AX;B)_σ + λ I(A⟩BX)_σ + μ (I(X;B)_σ + I(A⟩BX)_σ)`, for the state (44) of the ensemble `S`
(`D_{λ,μ}(N)` is its maximum over the states (44)). -/
noncomputable def dynObj (V : B × E → A → ℂ) (lam mu : ℝ) (S : PureEnsemble A) : ℝ :=
  mutInfo V S + lam * cohInfo V S + mu * (holevo V S + cohInfo V S)

/-! ## Two-label ensembles (24) and the private dynamic region (19)-(23) -/

/-- An ensemble `{p_{X,Y}(x,y), ρ_{x,y}^{A'}}` of (24): finite alphabets `X = Fin m`,
`Y = Fin l`, a joint distribution and input states `ρ_{x,y}` on `A'`. Validity is
`PrivEnsemble.IsValid`. -/
structure PrivEnsemble (A : Type) where
  /-- `|X|`. -/
  m : ℕ
  /-- `|Y|`. -/
  l : ℕ
  /-- The joint distribution `p_{X,Y}`. -/
  p : Fin m → Fin l → ℝ
  /-- The input states `ρ_{x,y}^{A'}`. -/
  ρ : Fin m → Fin l → Matrix A A ℂ

namespace PrivEnsemble

/-- `p_{X,Y}` is a probability distribution and every `ρ_{x,y}` is a density matrix. -/
def IsValid (S : PrivEnsemble A) : Prop :=
  (∀ x y, 0 ≤ S.p x y) ∧ ∑ x, ∑ y, S.p x y = 1 ∧ ∀ x y, IsDensityMatrix (S.ρ x y)

/-- The ensemble is a two-label pure-state ensemble (the states `ψ_{x,y}` of the private
dynamic capacity formula, p. 17): every `ρ_{x,y}` is a rank-one projector `|v⟩⟨v|`. -/
def IsPure (S : PrivEnsemble A) : Prop :=
  ∀ x y, ∃ v : A → ℂ, S.ρ x y = Matrix.vecMulVec v (star v)

/-- The marginal `p_X(x) = ∑_y p_{X,Y}(x,y)`. -/
def pX (S : PrivEnsemble A) (x : Fin S.m) : ℝ := ∑ y, S.p x y

/-- The conditional input `ρ_x = ∑_y p_{Y|X}(y|x) ρ_{x,y}` (the zero matrix when
`p_X(x) = 0`, where it only enters with weight `0`). -/
noncomputable def condInput (S : PrivEnsemble A) (x : Fin S.m) : Matrix A A ℂ :=
  ((S.pX x)⁻¹ : ℂ) • ∑ y, (S.p x y : ℂ) • S.ρ x y

/-- The average input `∑_{x,y} p_{X,Y}(x,y) ρ_{x,y}`. -/
def avgInput (S : PrivEnsemble A) : Matrix A A ℂ :=
  ∑ x, ∑ y, (S.p x y : ℂ) • S.ρ x y

/-- `H(B)_ρ`. -/
noncomputable def entB (V : B × E → A → ℂ) (S : PrivEnsemble A) : ℝ≥0∞ :=
  vnEntropy (chanB V S.avgInput)

/-- `H(B|X)_ρ = ∑_x p_X(x) H(N(ρ_x))`. -/
noncomputable def entBgX (V : B × E → A → ℂ) (S : PrivEnsemble A) : ℝ≥0∞ :=
  ∑ x, ENNReal.ofReal (S.pX x) * vnEntropy (chanB V (S.condInput x))

/-- `H(E|X)_ρ = ∑_x p_X(x) H(N^C(ρ_x))`. -/
noncomputable def entEgX (V : B × E → A → ℂ) (S : PrivEnsemble A) : ℝ≥0∞ :=
  ∑ x, ENNReal.ofReal (S.pX x) * vnEntropy (chanE V (S.condInput x))

/-- `H(B|XY)_ρ = ∑_{x,y} p_{X,Y}(x,y) H(N(ρ_{x,y}))`. -/
noncomputable def entBgXY (V : B × E → A → ℂ) (S : PrivEnsemble A) : ℝ≥0∞ :=
  ∑ x, ∑ y, ENNReal.ofReal (S.p x y) * vnEntropy (chanB V (S.ρ x y))

/-- `H(E|XY)_ρ = ∑_{x,y} p_{X,Y}(x,y) H(N^C(ρ_{x,y}))`. -/
noncomputable def entEgXY (V : B × E → A → ℂ) (S : PrivEnsemble A) : ℝ≥0∞ :=
  ∑ x, ∑ y, ENNReal.ofReal (S.p x y) * vnEntropy (chanE V (S.ρ x y))

/-- The entropies entering (21)-(23) are finite. -/
def FiniteEntropies (V : B × E → A → ℂ) (S : PrivEnsemble A) : Prop :=
  entB V S ≠ ⊤ ∧ entBgX V S ≠ ⊤ ∧ entEgX V S ≠ ⊤ ∧ entBgXY V S ≠ ⊤ ∧ entEgXY V S ≠ ⊤

/-- `I(YX;B)_ρ = H(B) − H(B|XY)`. -/
noncomputable def infoYXB (V : B × E → A → ℂ) (S : PrivEnsemble A) : ℝ :=
  (entB V S).toReal - (entBgXY V S).toReal

/-- `I(Y;B|X)_ρ = H(B|X) − H(B|XY)`. -/
noncomputable def infoYBgX (V : B × E → A → ℂ) (S : PrivEnsemble A) : ℝ :=
  (entBgX V S).toReal - (entBgXY V S).toReal

/-- `I(Y;E|X)_ρ = H(E|X) − H(E|XY)`. -/
noncomputable def infoYEgX (V : B × E → A → ℂ) (S : PrivEnsemble A) : ℝ :=
  (entEgX V S).toReal - (entEgXY V S).toReal

end PrivEnsemble

open PrivEnsemble

/-- `C^(1)_{RPS,ρ}(N)`: all `(R, P, S)` with (21)-(23). -/
noncomputable def stateRegionRPS (V : B × E → A → ℂ) (S : PrivEnsemble A) :
    Set (ℝ × ℝ × ℝ) :=
  {x | x.1 + x.2.1 ≤ infoYXB V S ∧ x.2.1 + x.2.2 ≤ infoYBgX V S - infoYEgX V S ∧
    x.1 + x.2.1 + x.2.2 ≤ infoYXB V S - infoYEgX V S}

/-- `C^(1)_RPS(N) = ⋃_ρ C^(1)_{RPS,ρ}(N)` (20). -/
noncomputable def oneShotRPS (V : B × E → A → ℂ) : Set (ℝ × ℝ × ℝ) :=
  {x | ∃ S : PrivEnsemble A, S.IsValid ∧ PrivEnsemble.FiniteEntropies V S ∧
    x ∈ stateRegionRPS V S}

/-- `C_RPS(N) = closure(⋃_{k≥1} (1/k) C^(1)_RPS(N^{⊗k}))` (19). -/
noncomputable def capRPS (V : B × E → A → ℂ) : Set (ℝ × ℝ × ℝ) :=
  closure {x | ∃ n : ℕ, 1 ≤ n ∧ ∃ y ∈ oneShotRPS (tensorPow V n), x = (1 / (n : ℝ)) • y}

/-- The objective of the private dynamic capacity formula (p. 17),
`I(YX;B)_ω + λ [H(B|X)_ω − H(E|X)_ω] + μ [H(B)_ω − H(E|X)_ω]` (`P_{λ,μ}(N)` is its maximum
over the two-label pure-state ensembles `ω`). -/
noncomputable def privObj (V : B × E → A → ℂ) (lam mu : ℝ) (S : PrivEnsemble A) : ℝ :=
  infoYXB V S + lam * ((entBgX V S).toReal - (entEgX V S).toReal) +
    mu * ((entB V S).toReal - (entEgX V S).toReal)

end QuditUnruh


