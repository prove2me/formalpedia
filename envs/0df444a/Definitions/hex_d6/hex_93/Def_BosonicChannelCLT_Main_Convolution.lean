-- Prove2me | Definitions.hex_d6.hex_93.Def_BosonicChannelCLT_Main_Convolution
-- name    : BosonicChannelCLT_Main_Convolution
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:36:14.467593+00:00
-- url     : https://prove2.me/theorems/d69321ad-4790-57ac-94d4-56dd5fee12f2
-- title:
--   The $n$-beam splitter and the symmetric convolutions $\mathcal N^{\boxplus n}$ and $\rho^{\boxplus n}$
-- statement:
--   Let $V_n$ be the $n\times n$ discrete Fourier matrix, $(V_n)_{jk}=e^{2\pi i jk/n}/\sqrt n$ for $j,k\in\{0,\dots,n-1\}$; the paper indexes from $1$ and writes $(j-1)(k-1)$.
--
--   1. An **$n$-beam splitter unitary** is a unitary $U_n$ on $n$ modes with
--   $$U_n(D_{z_1}\otimes\cdots\otimes D_{z_n})U_n^\dagger=D_{V_n\vec z}\qquad\text{for all }\vec z\in\mathbb C^n\quad(\text{Eq. (6)}).$$
--   2. The **$n$-fold symmetric convolution** of a single-mode channel $\mathcal N$ is
--   $$\mathcal N^{\boxplus n}(T)=\operatorname{Tr}_{\neg1}\Big[U_n\,\mathcal N^{\otimes n}\big(U_n^\dagger(T\otimes|0\rangle\langle0|^{\otimes(n-1)})U_n\big)\,U_n^\dagger\Big]\qquad(\text{Eq. (7)}),$$
--   where $\operatorname{Tr}_{\neg1}$ traces out every mode except the first.
--   3. For an operator $\rho$, $\rho^{\boxplus n}=\operatorname{Tr}_{\neg1}[U_n\rho^{\otimes n}U_n^\dagger]$.
--
--   Also provided: the embedding $T\otimes\tau$ of an operator on the first mode next to an operator on the remaining modes, and the partial trace $\operatorname{Tr}_{\neg1}$.
--
--   **Formalization Note** Eq. (6) determines $U_n$ up to a global phase, and the phase cancels in both convolutions. Lean therefore uses a chosen unitary satisfying (6) together with a chosen tensor power $\mathcal N^{\otimes n}$; both exist, and the result on trace-class inputs does not depend on the choice. The definition is $0$ for $n=0$, where the construction is meaningless. The convolution is defined by (7) itself, not by its characteristic-function formula, so Eqs. (9), (26)–(27) and footnote [14] remain genuine statements.
-- source:
--   H. Mehrabi, L. Lami, M. M. Wilde, Central Limit Theorem for Bosonic Quantum Channels, arXiv:2605.16782v1, Channel symmetric convolution, p. 3, Eqs. (6)–(7); p. 1 (ρ^{⊞n})

import Mathlib
import Definitions.hex_6c.hex_3e.Def_BosonicChannelCLT_Main_Operators
import Definitions.hex_49.hex_fc.Def_BosonicChannelCLT_Main_Fock

/-!
# The n-beam splitter and the symmetric convolution of channels and states

Mehrabi, Lami, Wilde, *Central Limit Theorem for Bosonic Quantum Channels*, arXiv:2605.16782v1,
Channel symmetric convolution, p. 3, Eqs. (6)–(7); p. 1 (`ρ^{⊞n}`).

Operators on `n` modes are matrices indexed by occupation vectors `m : Fin n → ℕ`.

* `Vn n` is the `n × n` discrete Fourier matrix `(V_n)_{jk} = e^{2πi(j−1)(k−1)/n}/√n`
  (indices `j, k` start at `0` here).
* `IsBeamSplitter n U`: `U` is unitary on `ℓ²(Fin n → ℕ)` and
  `U (D_{z₁} ⊗ ⋯ ⊗ D_{zₙ}) U† = D_{V_n z⃗}` for all `z⃗ ∈ ℂⁿ` (Eq. (6)).
  This determines `U` up to a global phase, which cancels below.
* `embed i₀ T τ = T ⊗ τ` with `T` on mode `i₀` and `τ` on the other modes; `ptraceKeep i₀ S`
  is the partial trace over all modes except `i₀` (`Tr_{¬1}` for `i₀ = 0`).
* `symConv N n = N^{⊞n}`:
  `N^{⊞n}(T) = Tr_{¬1}[U_n N^{⊗n}(U_n† (T ⊗ |0⟩⟨0|^{⊗(n−1)}) U_n) U_n†]` (Eq. (7)), for `n ≥ 1`.
* `stateConv ρ n = ρ^{⊞n} = Tr_{¬1}[U_n ρ^{⊗n} U_n†]`.
-/

noncomputable section

open scoped ENNReal ComplexConjugate

namespace BosonicChannelCLT.Main

attribute [local instance] Classical.propDecidable

/-- The matrix `V_n` of Eq. (6): `(V_n)_{jk} = e^{2πi jk/n}/√n` for `j, k ∈ {0, …, n−1}`. -/
def Vn (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := fun j k =>
  Complex.exp (2 * Real.pi * Complex.I * ((j : ℕ) * (k : ℕ) : ℂ) / (n : ℂ)) / (Real.sqrt n : ℂ)

/-- The identity operator on `ℓ²(ι)`. -/
def idOp {ι : Type*} : Matrix ι ι ℂ := fun i j => if i = j then 1 else 0

/-- `U` is an **`n`-beam splitter unitary** (Eq. (6)): `U U† = U† U = 1` and
`U (D_{z₁} ⊗ ⋯ ⊗ D_{zₙ}) U† = D_{V_n z⃗}` for every `z⃗ ∈ ℂⁿ`. -/
def IsBeamSplitter (n : ℕ) (U : Matrix (Fin n → ℕ) (Fin n → ℕ) ℂ) : Prop :=
  mmul U U.conjTranspose = idOp ∧ mmul U.conjTranspose U = idOp ∧
    ∀ z : Fin n → ℂ, mmul (mmul U (dispN z)) U.conjTranspose = dispN ((Vn n).mulVec z)

/-- Occupation numbers of the modes other than `i₀`. -/
def restIdx {n : ℕ} (i₀ : Fin n) (m : Fin n → ℕ) : {j : Fin n // j ≠ i₀} → ℕ := fun j => m j

/-- The occupation vector with `k` photons in mode `i₀` and `r` in the other modes. -/
def joinIdx {n : ℕ} (i₀ : Fin n) (k : ℕ) (r : {j : Fin n // j ≠ i₀} → ℕ) : Fin n → ℕ :=
  fun j => if h : j = i₀ then k else r ⟨j, h⟩

/-- `T ⊗ τ`: the operator `T` on mode `i₀` tensored with the operator `τ` on the remaining modes. -/
def embed {n : ℕ} (i₀ : Fin n) (T : Matrix ℕ ℕ ℂ)
    (τ : Matrix ({j : Fin n // j ≠ i₀} → ℕ) ({j : Fin n // j ≠ i₀} → ℕ) ℂ) :
    Matrix (Fin n → ℕ) (Fin n → ℕ) ℂ :=
  fun m m' => T (m i₀) (m' i₀) * τ (restIdx i₀ m) (restIdx i₀ m')

/-- The vacuum `|0⟩⟨0|^{⊗(n−1)}` on the modes other than `i₀`. -/
def vacRest {n : ℕ} (i₀ : Fin n) :
    Matrix ({j : Fin n // j ≠ i₀} → ℕ) ({j : Fin n // j ≠ i₀} → ℕ) ℂ :=
  fun r r' => if r = 0 ∧ r' = 0 then 1 else 0

/-- Partial trace over all modes except `i₀`: `⟨k|Tr_{¬i₀} S|l⟩ = ∑_r ⟨k, r|S|l, r⟩`. -/
def ptraceKeep {n : ℕ} (i₀ : Fin n) (S : Matrix (Fin n → ℕ) (Fin n → ℕ) ℂ) : Matrix ℕ ℕ ℂ :=
  fun k l => ∑' r : {j : Fin n // j ≠ i₀} → ℕ, S (joinIdx i₀ k r) (joinIdx i₀ l r)

/-- The **`n`-fold symmetric convolution** of a single-mode channel `N` (Eq. (7)):
`N^{⊞n}(T) = Tr_{¬1}[U_n N^{⊗n}(U_n† (T ⊗ |0⟩⟨0|^{⊗(n−1)}) U_n) U_n†]`, with a choice of beam
splitter `U_n` and of the tensor power `N^{⊗n}` (both exist; the result does not depend on the
choice on trace-class inputs). Defined as `0` for `n = 0` or if no such pair exists. -/
def symConv (N : Matrix ℕ ℕ ℂ → Matrix ℕ ℕ ℂ) (n : ℕ) : Matrix ℕ ℕ ℂ → Matrix ℕ ℕ ℂ :=
  if hn : 0 < n then
    if h : ∃ UP : Matrix (Fin n → ℕ) (Fin n → ℕ) ℂ ×
        (Matrix (Fin n → ℕ) (Fin n → ℕ) ℂ → Matrix (Fin n → ℕ) (Fin n → ℕ) ℂ),
        IsBeamSplitter n UP.1 ∧ IsTensorPower N n UP.2 then
      fun T =>
        let U := (Classical.choose h).1
        let P := (Classical.choose h).2
        ptraceKeep ⟨0, hn⟩ (mmul (mmul U (P (mmul (mmul U.conjTranspose (embed ⟨0, hn⟩ T (vacRest ⟨0, hn⟩))) U))) U.conjTranspose)
    else fun _ => 0
  else fun _ => 0

/-- The **`n`-fold symmetric convolution of a state** (or any operator) `ρ`:
`ρ^{⊞n} = Tr_{¬1}[U_n ρ^{⊗n} U_n†]`, with a choice of beam splitter `U_n` (the result does not
depend on the choice). Defined as `0` for `n = 0` or if no beam splitter exists. -/
def stateConv (ρ : Matrix ℕ ℕ ℂ) (n : ℕ) : Matrix ℕ ℕ ℂ :=
  if hn : 0 < n then
    if h : ∃ U, IsBeamSplitter n U then
      ptraceKeep ⟨0, hn⟩
        (mmul (mmul (Classical.choose h) (tensorProd (fun _ => ρ))) (Classical.choose h).conjTranspose)
    else 0
  else 0

end BosonicChannelCLT.Main


