-- Prove2me | Definitions.hex_25.hex_c8.Def_XiaoAffineDiag_cliffordLevel
-- name    : XiaoAffineDiag_cliffordLevel
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:31.64456+00:00
-- url     : https://prove2.me/theorems/25c803e7-0cff-5843-acf7-707b7db977e9
-- title:
--   Clifford hierarchy $\mathcal C^{(\ell)}_n$, diagonal groups $\mathcal D^{(\ell)}_n$, $\mathcal{XD}^{(\ell)}_n$ and generators $U_{q,a}$
-- statement:
--   The **Clifford hierarchy** (Eq. (S2)): $\mathcal C^{(1)}_n=\{e^{i\phi}\}\cdot\mathcal P_n$ (Pauli operators with an arbitrary global phase) and, for $\ell\ge2$, $\mathcal C^{(\ell)}_n=\{U\text{ unitary}:UeU^\dagger\in\mathcal C^{(\ell-1)}_n\ \forall e\in\mathcal P_n\}$. $\mathcal D^{(\ell)}_n$ is the set of elements of $\mathcal C^{(\ell)}_n$ that are diagonal in the computational basis (Section S1.3), and
--   $$\mathcal{XD}^{(\ell)}_n=\{D\,X(a):D\in\mathcal D^{(\ell)}_n,\ a\in\mathbb Z_2^n\},$$
--   the paper's $\mathcal D^{(\ell)}_n\rtimes\langle X\rangle_n$ (Lemma 1, Eq. (S17)). The finite-precision generating gates are $U_{q,a}=\sum_x\exp\big(2\pi i\prod_{j\in a}x_j/2^q\big)|x\rangle\langle x|$ (Eq. (S5)), of hierarchy level $(q-1)+|a|$ (Eq. (S6)).
--
--   **Level 0.** The paper's hierarchy starts at $\ell=1$. Section S1.3 sets $\mathcal D^{(0)}_n=\{I_n\}$, while Proposition 5 sets $\mathcal D^{(0)}_n=\{e^{i\phi}I_n\}$, the group of global phases. Here level $0$ is the set of global phases, so $\mathcal D^{(0)}_n$ is Proposition 5's group. This is the convention the commutator statements need: $[Z,X]=ZXZ^{-1}X^{-1}=-I$ is a commutator of two elements of $\mathcal{XD}^{(1)}_1$, and it is not $I$.
--
--   **Formalization Note** All sets are subsets of the unitary group on `Fin n → ZMod 2`, and $U^{-1}$ there is $U^\dagger$. That $\mathcal D^{(\ell)}_n$ is an abelian group is quoted by the paper from [4, 7]. It is not built into the definition. Proposition 4 states it as a clause to be proved.
-- source:
--   Xiao, Hangleiter, Bonilla Ataides, Mehta, Menon, Lukin, Gullans, Efficient fidelity simulation of high-rate magic distillation circuits, arXiv:2610.03605v1, Sections S1.2-S1.3, Eqs. (S2)-(S7), SM pp. 2-3 (PDF pp. 9-10); Lemma 1, p. 2; Proposition 5, SM p. 5 (PDF p. 12)

import Mathlib
import Definitions.hex_e2.hex_ea.Def_XiaoAffineDiag_PauliString

/-!
# The Clifford hierarchy `C(ℓ)_n`, the diagonal groups `D(ℓ)_n` and `XD(ℓ)_n`

arXiv:2610.03605v1, Sections S1.2–S1.3, Eqs. (S2)–(S7), SM pp. 2–3 (PDF pp. 9–10); Lemma 1, p. 2;
Proposition 5, SM p. 5 (PDF p. 12).

* `C(1)_n = {e^{iϕ}}·P_n` (all global phases) and `C(ℓ)_n = {U : U e U† ∈ C(ℓ−1)_n ∀ e ∈ P_n}` for
  `ℓ ≥ 2` (Eq. (S2)). The paper defines no level `0`; `cliffordLevel n 0` is set to the global
  phases, so that `D(0)_n = C(0)_n ∩ diagonal` is Proposition 5's `D(0)_n = {e^{iϕ} I_n}`.
* `D(ℓ)_n`: the elements of `C(ℓ)_n` diagonal in the computational basis.
* `XD(ℓ)_n = {D X(a) : D ∈ D(ℓ)_n, a ∈ ℤ₂ⁿ}` (the paper's `D(ℓ)_n ⋊ ⟨X⟩_n`).
* The finite-precision generators `U_{q,a} = Σ_x exp(2πi ∏_{j∈a} x_j / 2^q) |x⟩⟨x|` (Eq. (S5)),
  of hierarchy level `(q − 1) + |a|` (Eq. (S6)).
-/

open Matrix

namespace XiaoAffineDiag

/-- The Clifford hierarchy (Eq. (S2)): level `1` is `{e^{iϕ}}·P_n`, level `ℓ + 1` (`ℓ ≥ 1`) is the
set of unitaries conjugating every Pauli into level `ℓ`. Level `0` is the set of global phases
(a convention; the paper's hierarchy starts at `1`). -/
def cliffordLevel (n : ℕ) : ℕ → Set (UG n)
  | 0 => globalPhases n
  | 1 => phasePauli n
  | ℓ + 2 => {U | ∀ e ∈ pauliGroup n, U * e * U⁻¹ ∈ cliffordLevel n (ℓ + 1)}

/-- `U` is diagonal in the computational basis. -/
def IsDiagU {n : ℕ} (U : UG n) : Prop :=
  ∀ u v : Bits n, u ≠ v → (U : Op n) u v = 0

/-- `D(ℓ)_n`: diagonal elements of the `ℓ`-th level. `D(0)_n` is the group of global phases. -/
def diagLevel (n ℓ : ℕ) : Set (UG n) :=
  {U | U ∈ cliffordLevel n ℓ ∧ IsDiagU U}

/-- `XD(ℓ)_n = {D X(a) : D ∈ D(ℓ)_n, a ∈ ℤ₂ⁿ}`. -/
def xdLevel (n ℓ : ℕ) : Set (UG n) :=
  {U | ∃ D ∈ diagLevel n ℓ, ∃ a : Bits n, (U : Op n) = (D : Op n) * xMat a}

/-- The generating diagonal gate `U_{q,a} = Σ_x exp(2πi ∏_{j∈a} x_j / 2^q)|x⟩⟨x|` (Eq. (S5)). -/
noncomputable def diagGenMat {n : ℕ} (q : ℕ) (a : Finset (Fin n)) : Op n :=
  Matrix.diagonal fun x =>
    Complex.exp (2 * Real.pi * Complex.I * (∏ j ∈ a, ((x j).val : ℂ)) / (2 : ℂ) ^ q)

/-- The hierarchy level `(q − 1) + wt(a)` of `U_{q,a}` (Eq. (S6)), for `q ≥ 1`. -/
def diagGenLevel {n : ℕ} (q : ℕ) (a : Finset (Fin n)) : ℕ := (q - 1) + a.card

end XiaoAffineDiag


