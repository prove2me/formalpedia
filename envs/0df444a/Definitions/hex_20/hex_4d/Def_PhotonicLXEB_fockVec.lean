-- Prove2me | Definitions.hex_20.hex_4d.Def_PhotonicLXEB_fockVec
-- name    : PhotonicLXEB_fockVec
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:10:11.6933+00:00
-- url     : https://prove2.me/theorems/204d02b8-56c1-5239-8951-e1a5e36afa97
-- title:
--   First-quantized bosons: $(\mathbb C^m)^{\otimes t}$, permutations of factors, $P_{\mathrm{sym}}$, $\mathcal S_{m,n}$, Fock states and $D(\mathrm{Sym}^n(\mathbb C^m))$
-- statement:
--   Vectors of $(\mathbb C^m)^{\otimes t}$ are functions of the mode tuple $i=(i_1,\dots,i_t)$ (`Tup m t = Fin t → Fin m`); operators are matrices indexed by mode tuples (`Op m t`). Modes and factors are 0-based.
--
--   - $U_\pi(v_1\otimes\cdots\otimes v_t)=v_{\pi^{-1}(1)}\otimes\cdots\otimes v_{\pi^{-1}(t)}$ (p. 5, (A7)): $(U_\pi)_{j,i}=1$ iff $i=j\circ\pi$.
--   - $P_{\mathrm{sym}}=\frac1{t!}\sum_{\pi\in S_t}U_\pi$, the orthogonal projector onto $\mathrm{Sym}^t(\mathbb C^m)=\{\psi:U_\pi\psi=\psi\ \forall\pi\}$ (Eq. (1)).
--   - $\mathcal S_{m,n}=\{\mathbf n\in\mathbb N_0^m:|\mathbf n|=n\}$ (Eq. (7)).
--   - The Fock state $|\mathbf n\rangle=\binom{n}{\mathbf n}^{1/2}P_{\mathrm{sym}}(|1\rangle^{\otimes n_1}\otimes\cdots\otimes|m\rangle^{\otimes n_m})$ (Eq. (2)), in coordinates $\langle j|\mathbf n\rangle=(\prod_i n_i!/n!)^{1/2}$ if the tuple $j$ has occupation $\mathbf n$ and $0$ otherwise; `fockProj` is $|\mathbf n\rangle\langle\mathbf n|$.
--   - $\rho\in D(\mathrm{Sym}^n(\mathbb C^m))$ (`IsSymState`): $\rho$ is a density operator on $(\mathbb C^m)^{\otimes n}$ (published `WildeQIT.IsDensityOperator`) with $P_{\mathrm{sym}}\rho=\rho$.
--
--   **Formalization Note** States on $\mathrm{Sym}^n(\mathbb C^m)$ are written as operators on $(\mathbb C^m)^{\otimes n}$ supported on the symmetric subspace; traces over the big space equal traces over the subspace.
-- source:
--   arXiv:2604.15258v2, Sec. II, Eqs. (1), (2), (7), p. 5; Eq. (A7), p. 26

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator

namespace PhotonicLXEB

/-!
# First-quantized bosons: `(ℂ^m)^{⊗t}`, permutation of factors, `Sym^n(ℂ^m)` and Fock states

Kolarovszki, Kaposi, Zimborás, Oszmaniec, *General framework for anticoncentration and linear
cross-entropy benchmarking in photonic quantum advantage experiments*, arXiv:2604.15258v2,
Sec. II, Eqs. (1)–(2) and (7), p. 5; Appendix A, Eq. (A7), p. 26.

* `(ℂ^m)^{⊗t}` is written in coordinates: its computational basis `|i_1⟩ ⊗ ⋯ ⊗ |i_t⟩` is indexed
  by the mode tuple `i : Fin t → Fin m` (`Tup m t`), so a vector is a function `Tup m t → ℂ` and an
  operator is a matrix `Op m t` indexed by tuples. Modes are `0, …, m − 1` (the paper's `1, …, m`)
  and tensor factors are `0, …, t − 1`.
* `permOp π` is the permutation of tensor factors `U_π (v_1 ⊗ ⋯ ⊗ v_t) = v_{π⁻¹(1)} ⊗ ⋯ ⊗ v_{π⁻¹(t)}`
  (p. 5; (A7)). On basis vectors it maps `e_i ↦ e_{i ∘ π⁻¹}`, so its `(j, i)` entry is `1` iff
  `i = j ∘ π`; `permOp (π * σ) = permOp π * permOp σ`.
* `symProj t = (1/t!) Σ_π U_π` is the orthogonal projector `P_sym` onto
  `Sym^t(ℂ^m) = {ψ : U_π ψ = ψ ∀ π}` (Eq. (1)).
* `occ j` is the occupation tuple of the mode tuple `j` (`(occ j)_i = #{a : j_a = i}`).
* `occPatterns m n` is `S_{m,n} = {n ∈ ℕ₀^m : |n| = n}` (Eq. (7)).
* `fockVec v` is the Fock state `|n⟩ = (n!/∏ n_i!)^{1/2} P_sym(|1⟩^{⊗n_1} ⊗ ⋯ ⊗ |m⟩^{⊗n_m})` of
  Eq. (2), written in coordinates: `P_sym e_w` has the entry `∏ n_i!/n!` at every tuple `j` with
  `occ j = occ w = n` (the stabilizer of `w` has `∏ n_i!` elements) and `0` elsewhere, so
  `⟨j|n⟩ = (∏ n_i!/n!)^{1/2}` if `occ j = n` and `0` otherwise.
* `fockProj v = |n⟩⟨n|`.
* `IsSymState ρ` says `ρ ∈ D(Sym^n(ℂ^m))`: a density operator on `(ℂ^m)^{⊗n}` (the published
  `WildeQIT.IsDensityOperator`: positive semidefinite, trace one) supported on `Sym^n(ℂ^m)`
  (`P_sym ρ = ρ`; with `ρ = ρ†` and `P_sym = P_sym†` this also gives `ρ P_sym = ρ`).
-/

open Matrix
open scoped ComplexOrder

/-- Mode tuples `i : Fin t → Fin m`, the computational basis of `(ℂ^m)^{⊗t}`. -/
abbrev Tup (m t : ℕ) := Fin t → Fin m

/-- Operators on `(ℂ^m)^{⊗t}`, as matrices indexed by mode tuples. -/
abbrev Op (m t : ℕ) := Matrix (Tup m t) (Tup m t) ℂ

/-- The permutation of tensor factors `U_π`, `U_π (v_1 ⊗ ⋯ ⊗ v_t) = v_{π⁻¹(1)} ⊗ ⋯ ⊗ v_{π⁻¹(t)}`
(p. 5, (A7)); entry `(j, i)` is `1` iff `i = j ∘ π`. -/
def permOp {m t : ℕ} (π : Equiv.Perm (Fin t)) : Op m t :=
  Matrix.of fun j i => if i = j ∘ π then 1 else 0

/-- The orthogonal projector `P_sym = (1/t!) Σ_{π ∈ S_t} U_π` onto `Sym^t(ℂ^m)` (p. 5). -/
noncomputable def symProj (m t : ℕ) : Op m t :=
  ((Nat.factorial t : ℂ))⁻¹ • ∑ π : Equiv.Perm (Fin t), permOp π

/-- The occupation tuple of a mode tuple: `(occ j)_i = #{a : j_a = i}`. -/
def occ {m t : ℕ} (j : Tup m t) : Fin m → ℕ :=
  fun i => (Finset.univ.filter fun a => j a = i).card

/-- `S_{m,n} = {n ∈ ℕ₀^m : |n| = n}` (Eq. (7)). -/
def occPatterns (m n : ℕ) : Finset (Fin m → ℕ) :=
  Finset.Nat.antidiagonalTuple m n

/-- The Fock state `|n⟩ ∈ Sym^n(ℂ^m)` of Eq. (2), in coordinates:
`⟨j|n⟩ = (∏ n_i! / n!)^{1/2}` if the tuple `j` has occupation `n`, else `0`. -/
noncomputable def fockVec {m n : ℕ} (v : Fin m → ℕ) : Tup m n → ℂ :=
  fun j => if occ j = v then
    ((Real.sqrt ((∏ i, (Nat.factorial (v i) : ℝ)) / (Nat.factorial n : ℝ)) : ℝ) : ℂ) else 0

/-- The projector `|n⟩⟨n|` onto a Fock state. -/
noncomputable def fockProj {m n : ℕ} (v : Fin m → ℕ) : Op m n :=
  Matrix.vecMulVec (fockVec v) (star (fockVec (n := n) v))

/-- `ρ ∈ D(Sym^n(ℂ^m))`: a density operator on `(ℂ^m)^{⊗n}` supported on the symmetric subspace. -/
def IsSymState {m n : ℕ} (ρ : Op m n) : Prop :=
  WildeQIT.IsDensityOperator ρ ∧ symProj m n * ρ = ρ

end PhotonicLXEB


