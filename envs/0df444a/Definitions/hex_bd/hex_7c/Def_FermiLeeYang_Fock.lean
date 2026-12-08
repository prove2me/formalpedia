-- Prove2me | Definitions.hex_bd.hex_7c.Def_FermiLeeYang_Fock
-- name    : FermiLeeYang_Fock
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:27:34.156509+00:00
-- url     : https://prove2.me/theorems/bd7c8d59-ce7f-5b64-8c82-137223b8f44c
-- title:
--   Fock space of N fermion modes: $a_i$, $a_i^\dagger$, $n_i$, $\sum_i n_i$, mode operators $a^\dagger(v)$, $a(v)$, $n(v)$
-- statement:
--   The Fock space of $N$ ordered fermion modes has the occupation basis $\{|s\rangle: s\in\{0,1\}^N\}$ ($s_i=1$: mode $i$ occupied); operators are complex $2^N\times2^N$ matrices. The annihilation operator $a_i$ is the published Jordan–Wigner operator `GaussTesting.annihilator` ($a_i=Z^{\otimes i}\otimes|0\rangle\langle1|\otimes I$), $a_i^\dagger=(a_i)^\dagger$, $n_i=a_i^\dagger a_i$ (the published `FermiHubbardMix.numOp`) and $\hat N=\sum_i n_i$. For $v\in\mathbb C^N$: $a^\dagger(v)=\sum_i v_i a_i^\dagger$, $a(v)=a^\dagger(v)^\dagger=\sum_i\bar v_i a_i$, $n(v)=a^\dagger(v)a(v)$; $e_i$ is the standard basis vector. Modes labelled by a finite type $\iota$ (sites and spins) are placed in the Jordan–Wigner order by an equivalence $e:\iota\simeq\mathrm{Fin}\,N$, and `IsUnitaryOp` is membership in the unitary group.
--
--   **Formalization Note** The paper (p. 2) fixes no Jordan–Wigner order; every statement of the mission quantifies over all orderings $e$.
-- source:
--   Rayudu, Misawa, Zhao, Takahashi, Lee-Yang theorem for fermions, arXiv:2609.23942v2, Section 1.1 (fermion modes, a†(v), n(v)), p. 2

import Mathlib
import Definitions.hex_38.hex_9c.Def_FermiCap_Gaussian_Majorana
import Definitions.hex_99.hex_10.Def_GaussTesting_annihilator
import Definitions.hex_71.hex_fd.Def_FermiHubbardMix_parityOp

set_option autoImplicit false

noncomputable section

open Matrix

namespace FermiLeeYang

/-- Operators on the Fock space of `N` ordered fermion modes: complex `2^N × 2^N` matrices indexed
by occupation strings `Fin N → Fin 2` (`1` = occupied); the published `FermiCap.Gaussian.Op N`.
Rayudu, Misawa, Zhao, Takahashi, *Lee-Yang theorem for fermions*, arXiv:2609.23942v2, Section 1.1,
p. 2. -/
abbrev Op (N : ℕ) := FermiCap.Gaussian.Op N

/-- The annihilation operator `a_i` of mode `i`: the published Jordan–Wigner operator
`GaussTesting.annihilator N i = Z ⊗ ⋯ ⊗ Z ⊗ |0⟩⟨1| ⊗ I ⊗ ⋯ ⊗ I` (arXiv:2609.23942v2, Section 1.1,
p. 2). -/
abbrev ann (N : ℕ) (i : Fin N) : Op N := GaussTesting.annihilator N i

/-- The creation operator `a_i† = (a_i)†`. -/
abbrev cre (N : ℕ) (i : Fin N) : Op N := (ann N i)ᴴ

/-- The occupation-number operator `n_i = a_i† a_i` (arXiv:2609.23942v2, Eq. (5), p. 3): the published
`FermiHubbardMix.numOp N i = c_i† c_i` with `c_i = GaussTesting.annihilator N i`. -/
abbrev num (N : ℕ) (i : Fin N) : Op N := FermiHubbardMix.numOp N i

/-- The total number operator `Σ_i n_i` (the uniform field of Eq. (5)). -/
def totalNum (N : ℕ) : Op N := ∑ i, num N i

/-- The creation operator of the mode `v ∈ ℂ^N`: `a†(v) = Σ_i v_i a_i†`
(arXiv:2609.23942v2, Section 1.1, p. 2). -/
def creV {N : ℕ} (v : Fin N → ℂ) : Op N := ∑ i, v i • cre N i

/-- The annihilation operator of the mode `v`: `a(v) = a†(v)† = Σ_i conj(v_i) a_i`. -/
def annV {N : ℕ} (v : Fin N → ℂ) : Op N := (creV v)ᴴ

/-- The number operator of the mode `v`: `n(v) = a†(v) a(v)` (arXiv:2609.23942v2, p. 2). -/
def numV {N : ℕ} (v : Fin N → ℂ) : Op N := creV v * annV v

/-- The standard basis vector `e_i ∈ ℂ^N` (the mode `i` itself); `numV (basisVec i) = num N i`. -/
def basisVec {N : ℕ} (i : Fin N) : Fin N → ℂ := Pi.single i 1

/-- An operator `X` on the Fock space is *unitary*: `X† X = X X† = 1`. -/
def IsUnitaryOp {N : ℕ} (X : Op N) : Prop := X ∈ unitary (Op N)

/-- Modes labelled by a finite type `ι` through a Jordan–Wigner ordering `e : ι ≃ Fin N`:
the annihilation operator of the mode labelled `x` is `a_{e x}`. -/
def annAt {ι : Type*} {N : ℕ} (e : ι ≃ Fin N) (x : ι) : Op N := ann N (e x)

/-- The creation operator of the mode labelled `x`. -/
def creAt {ι : Type*} {N : ℕ} (e : ι ≃ Fin N) (x : ι) : Op N := cre N (e x)

/-- The number operator of the mode labelled `x`. -/
def numAt {ι : Type*} {N : ℕ} (e : ι ≃ Fin N) (x : ι) : Op N := num N (e x)

end FermiLeeYang


