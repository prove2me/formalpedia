-- Prove2me | Definitions.hex_0e.hex_75.Def_LocalInfoDeficit_PseudoClassical
-- name    : LocalInfoDeficit_PseudoClassical
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:08:22.278485+00:00
-- url     : https://prove2.me/theorems/0e7512b5-5d63-5f3e-a6e2-8258457df53f
-- title:
--   Classically correlated, one-way classically correlated and pseudo-classically correlated (PC) states
-- statement:
--   A state $\sigma$ is **classically correlated** with respect to an allocation if it is diagonal in a product basis $\bigotimes_X\{\text{basis of }\mathcal H_X\}$, i.e. $\sigma=\sum_{i,j,\dots}p_{ij\dots}|i\rangle\langle i|\otimes|j\rangle\langle j|\otimes\cdots$ (eq. (18)).
--
--   A state $\sigma$ is **pseudo-classically correlated** (PC) if some CLOCC protocol $\Lambda$ transforms it reversibly ($S(\Lambda\sigma)=S(\sigma)$, no entropy produced) into a state that is classically correlated with respect to the final allocation of $\Lambda$ (p. 12). Section VI E uses the same definition for any number of parties.
--
--   A state $\sigma$ is **one-way classically correlated** from party $X$ if $\sigma=\sum_ip_i|i\rangle\langle i|_X\otimes\sigma_i$ for an orthonormal basis $\{|i\rangle\}$ of $X$'s space (eq. (19)), i.e. $\sigma$ is unchanged by the full dephasing of $X$'s space in that basis.
--
--   **Formalization Note** "Diagonal in a product basis" is $\sigma=U\,\mathrm{diag}(p)\,U^\dagger$ with $U=\bigotimes_XW_X$ for unitaries $W_X$ on the parties' spaces (their columns are the local bases) and real weights $p$.
-- source:
--   M. Horodecki, P. Horodecki, R. Horodecki, J. Oppenheim, A. Sen(De), U. Sen, B. Synak, Local versus non-local information in quantum information theory: formalism and phenomena, arXiv:quant-ph/0410090v1, Section V A, eq. (18), p. 12; Section VI E, p. 17

import Mathlib
import Definitions.hex_35.hex_76.Def_LocalInfoDeficit_CLOCC

open Matrix

namespace LocalInfoDeficit

/-!
# Classically and pseudo-classically correlated states

arXiv:quant-ph/0410090v1, Section V A, eq. (18) and the definition of PC (p. 12); Section VI E
(p. 17) for any number of parties.

* `IsClassCorr own σ` — `σ` is **(properly) classically correlated** with respect to the
  allocation `own`: it is diagonal in a product basis `⊗_X (basis of party X's space)`, i.e.
  `σ = U diag(p) U†` with `U = ⊗_X W_X` for unitaries `W_X` on the parties' spaces (whose columns
  are the local bases) and real weights `p` (eq. (18): `σ = Σ_{ij} p_ij |i⟩⟨i| ⊗ |j⟩⟨j|`).
* `IsPC own σ` — `σ` is **pseudo-classically correlated**: some valid CLOCC protocol transforms
  it reversibly (no entropy is produced, `S(Λσ) = S(σ)`) into a state that is classically
  correlated with respect to the protocol's final allocation.
* `IsOneWayClassCorr own X σ` — `σ` is **one-way classically correlated** from party `X` (eq. (19),
  p. 12): `σ = Σ_i p_i |i⟩⟨i|_X ⊗ σ_i` for an orthonormal basis `(|i⟩)` of `X`'s whole space, i.e.
  `σ` is unchanged by the full dephasing of `X`'s subsystems in that basis (the columns of a
  unitary `W`).
-/

variable {J : Type} [Fintype J] [DecidableEq J] {P : Type} [Fintype P] [DecidableEq P]

/-- `σ` is classically correlated w.r.t. the allocation `own` (eq. (18)). -/
def IsClassCorr {d : J → ℕ} (own : J → P) (σ : Matrix (Sp d) (Sp d) ℂ) : Prop :=
  ∃ W : (X : P) → Matrix (Loc d own X) (Loc d own X) ℂ,
    (∀ X, W X ∈ Matrix.unitaryGroup (Loc d own X) ℂ) ∧
    ∃ p : Sp d → ℝ,
      σ = tensorLocal own W * Matrix.diagonal (fun x => (p x : ℂ)) * (tensorLocal own W)ᴴ

/-- `σ` is pseudo-classically correlated (PC) w.r.t. the allocation `own` (p. 12): a valid CLOCC
protocol maps it, without entropy production, to a classically correlated state (w.r.t. the final
allocation). -/
def IsPC {d : J → ℕ} (own : J → P) (σ : Matrix (Sp d) (Sp d) ℂ) : Prop :=
  ∃ l : Protocol P d, l.Valid own ∧
    QAlgorithms.vnEntropy (l.run σ) = QAlgorithms.vnEntropy σ ∧
    IsClassCorr (l.finalOwn own) (l.run σ)

/-- `σ` is one-way classically correlated from party `X` w.r.t. the allocation `own` (eq. (19),
p. 12): `σ = Σ_i p_i |i⟩⟨i| ⊗ σ_i` with `(|i⟩)` an orthonormal basis of `X`'s space (the columns
of the unitary `W`), equivalently `σ` is invariant under dephasing `X`'s space in that basis. -/
def IsOneWayClassCorr {d : J → ℕ} (own : J → P) (X : P) (σ : Matrix (Sp d) (Sp d) ℂ) : Prop :=
  ∃ W ∈ Matrix.unitaryGroup (Loc d own X) ℂ, dephaseIn (owned own X) W σ = σ

end LocalInfoDeficit


