-- Prove2me | Definitions.hex_84.hex_96.Def_FermionicQC_Tilde
-- name    : FermionicQC_Tilde
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:55:11.522206+00:00
-- url     : https://prove2.me/theorems/84962656-3805-5436-b624-11c26a106e04
-- title:
--   The parity extension X̃ = V⁻¹(I⊗X)V, H̃, Λ(σ̃ˣ), W, G and the gate sets (9), (13)-(15)
-- statement:
--   - `frontId M` $=I_B\otimes M$ (a new leftmost qubit).
--   - `vOp k` $=V:|n_0,\dots,n_k\rangle\mapsto|n_0+\dots+n_k,n_1,\dots,n_k\rangle$ and `tildeOp X` $=\tilde X=V^{-1}(I_B\otimes X)V$ (Eq. (10)).
--   - `hadamard` $=H$; `hTilde` $=\tilde H:|a,b\rangle\mapsto2^{-1/2}\sum_c(-1)^{bc}|a+b+c,c\rangle$ (Eq. (9)); `ctrlSigmaXTilde` $=\Lambda(\tilde\sigma^x)$; `wOp k` $=W=\Lambda(\tilde\sigma^x)[m-1,0,m]\cdots\Lambda(\tilde\sigma^x)[1,0,m]$ (Eq. (11), $m=k+1$).
--   - `gMat` $=G=2^{-1/2}\begin{pmatrix}1&i\\i&1\end{pmatrix}$ and `gTilde` $=\tilde G$ (p. 8).
--   - `fswap` $=(\Leftrightarrow)=I-a_0^\dagger a_0-a_1^\dagger a_1+a_1^\dagger a_0+a_0^\dagger a_1$ (Eq. (5)).
--   - `basisA` $=\{\Lambda(e^{i\pi/4}),\Lambda(\sigma^z),H\}$ ([8], p. 7); `gates9` $=\{\Lambda(e^{i\pi/4}),\Lambda(\sigma^z),\tilde H\}$ (9); `gates13_14` $=\{\exp(\tfrac{i\pi}4a_0^\dagger a_0),\exp(i\pi a_0^\dagger a_0a_1^\dagger a_1),\exp(-\tfrac{i\pi}4(a_0-a_0^\dagger)(a_1+a_1^\dagger))\}$ ((13)-(14)); `gates15`, the four gates of (15).
--
--   **Formalization Note** $G$ is printed as $\begin{pmatrix}1&i\\i&1\end{pmatrix}$; the factor $2^{-1/2}$ is restored (it makes $G$ unitary and Eqs. (13)-(14) true; see the item `eq_13_14`).
-- source:
--   arXiv:quant-ph/0003137v2, Sec. 3 (pp. 5-6), Sec. 4, Eqs. (9)-(15) (pp. 6-8)

import Mathlib
import Definitions.hex_38.hex_9c.Def_FermiCap_Gaussian_Majorana
import Definitions.hex_6e.hex_7c.Def_FermionicQC_Fock
import Definitions.hex_42.hex_bf.Def_FermionicQC_Gates

/-!
# The parity extension `X̃` and the gates of Sec. 4

Bravyi, Kitaev, *Fermionic quantum computation*, arXiv:quant-ph/0003137v2, Sec. 4 (pp. 6-8).

* `vOp k = V : |n_0, n_1, …, n_k⟩ ↦ |n_0 + ⋯ + n_k, n_1, …, n_k⟩` on `k + 1` qubits (Eq. (10)).
* `tildeOp X = X̃ = V⁻¹ (I_B ⊗ X) V` for `X` on `k` qubits (Eq. (10)).
* `hTilde = H̃ : |a, b⟩ ↦ 2^{-1/2} ∑_c (-1)^{bc} |a + b + c, c⟩` (Eq. (9)), `hadamard = H`.
* `ctrlSigmaXTilde = Λ(σ̃^x)` (p. 7), `wOp k = W = Λ(σ̃^x)[m-1, 0, m] ⋯ Λ(σ̃^x)[1, 0, m]` (Eq. (11), `m = k + 1`).
* `gMat = G = 2^{-1/2} (1 i; i 1)` (p. 8; the printed matrix lacks the factor `2^{-1/2}`).
-/

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

namespace FermionicQC

open FermiCap.Gaussian

attribute [local instance] Classical.propDecidable

/-- `I_B ⊗ M`: the identity on a new leftmost qubit tensored with `M` (rows and columns get one more qubit in
front). -/
def frontId {a b : ℕ} (M : Matrix (Qubits a) (Qubits b) ℂ) : Matrix (Qubits (a + 1)) (Qubits (b + 1)) ℂ :=
  fun x y => if x 0 = y 0 then M (Fin.tail x) (Fin.tail y) else 0

/-- The basis map of `V` (Eq. (10)): `(n_0, n_1, …, n_k) ↦ (n_0 + ⋯ + n_k mod 2, n_1, …, n_k)`. -/
def vMap {k : ℕ} (x : Qubits (k + 1)) : Qubits (k + 1) :=
  Fin.cons (∑ i, x i) (Fin.tail x)

/-- The unitary `V` of Eq. (10) on `k + 1` qubits: `V |n⟩ = |vMap n⟩`. -/
def vOp (k : ℕ) : Op (k + 1) := fun x y => if x = vMap y then 1 else 0

/-- The parity extension `X̃ = V⁻¹ (I_B ⊗ X) V` (Eq. (10)) of an operator `X` on `k` qubits. -/
def tildeOp {k : ℕ} (X : Op k) : Op (k + 1) :=
  (vOp k)⁻¹ * frontId X * vOp k

/-- The Hadamard gate `H = 2^{-1/2} (1 1; 1 -1)` (p. 7). -/
def hadamard : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / Real.sqrt 2 : ℂ) • !![1, 1; 1, -1]

/-- The gate `H̃ : |a, b⟩ ↦ 2^{-1/2} ∑_c (-1)^{bc} |a + b + c, c⟩` of Eq. (9). Matrix entry `(x, y)`, `y = (a, b)`:
`(-1)^{b x_1} / √2` if `x_0 = a + b + x_1`, else `0`. -/
def hTilde : Op 2 := fun x y =>
  if x 0 = y 0 + y 1 + x 1 then (-1 : ℂ) ^ ((y 1).val * (x 1).val) / (Real.sqrt 2 : ℂ) else 0

/-- `Λ(σ̃^x)` on three qubits (control, parity qubit, target), p. 7: the controlled parity extension of `σ^x`. -/
def ctrlSigmaXTilde : Op 3 := ctrl (tildeOp (op1 pauliX))

/-- `W = Λ(σ̃^x)[m-1, 0, m] ⋯ Λ(σ̃^x)[1, 0, m]` of Eq. (11) on `m + 1 = k + 2` qubits `0, …, m` (`m = k + 1`),
the factor with control `m - 1` leftmost. -/
def wOp (k : ℕ) : Op (k + 2) :=
  ((List.finRange k).reverse.map
    (fun i : Fin k => qubitApply ctrlSigmaXTilde ![i.succ.castSucc, 0, Fin.last (k + 1)])).prod

/-- The matrix `G = 2^{-1/2} (1 i; i 1)` of p. 8 (printed without the factor `2^{-1/2}`; see the repair). -/
def gMat : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / Real.sqrt 2 : ℂ) • !![1, Complex.I; Complex.I, 1]

/-- `G̃ = V⁻¹ (I_B ⊗ G) V` on two qubits. -/
def gTilde : Op 2 := tildeOp (op1 gMat)

/-- The fermionic swap `(⇔) = I - a_0†a_0 - a_1†a_1 + a_1†a_0 + a_0†a_1` of Eq. (5) on two LFMs. -/
def fswap : Op 2 :=
  1 - create 2 0 * annihilate 2 0 - create 2 1 * annihilate 2 1 + create 2 1 * annihilate 2 0 +
    create 2 0 * annihilate 2 1

/-- The universal qubit basis `A = {Λ(e^{iπ/4}), Λ(σ^z), H}` of [8] (p. 7). -/
def basisA : Set Gate :=
  {⟨1, phaseCtrl (Complex.exp (Complex.I * (Real.pi / 4 : ℝ)))⟩, ⟨2, cz⟩, ⟨1, op1 hadamard⟩}

/-- The parity-preserving gate set (9): `Λ(e^{iπ/4})`, `Λ(σ^z)`, `H̃`. -/
def gates9 : Set Gate :=
  {⟨1, phaseCtrl (Complex.exp (Complex.I * (Real.pi / 4 : ℝ)))⟩, ⟨2, cz⟩, ⟨2, hTilde⟩}

/-- The fermionic gates (13) together with `G̃` of Eq. (14): `exp(iπ/4 a_0†a_0)` (one LFM),
`exp(iπ a_0†a_0 a_1†a_1)` and `G̃ = exp(-iπ/4 (a_0 - a_0†)(a_1 + a_1†))` (two LFMs). -/
def gates13_14 : Set Gate :=
  {⟨1, NormedSpace.exp ((Complex.I * (Real.pi / 4 : ℝ)) • (create 1 0 * annihilate 1 0))⟩,
   ⟨2, NormedSpace.exp ((Complex.I * (Real.pi : ℝ)) •
      (create 2 0 * annihilate 2 0 * create 2 1 * annihilate 2 1))⟩,
   ⟨2, NormedSpace.exp ((-(Complex.I * (Real.pi / 4 : ℝ))) •
      ((annihilate 2 0 - create 2 0) * (annihilate 2 1 + create 2 1)))⟩}

/-- The gate set (15): `exp(iπ/4 a_0†a_0)`, `exp(iπ/4 (a_0†a_1 + a_1†a_0))`, `exp(iπ/4 (a_1a_0 + a_0†a_1†))`,
`exp(iπ a_0†a_0a_1†a_1)`. -/
def gates15 : Set Gate :=
  {⟨1, NormedSpace.exp ((Complex.I * (Real.pi / 4 : ℝ)) • (create 1 0 * annihilate 1 0))⟩,
   ⟨2, NormedSpace.exp ((Complex.I * (Real.pi / 4 : ℝ)) •
      (create 2 0 * annihilate 2 1 + create 2 1 * annihilate 2 0))⟩,
   ⟨2, NormedSpace.exp ((Complex.I * (Real.pi / 4 : ℝ)) •
      (annihilate 2 1 * annihilate 2 0 + create 2 0 * create 2 1))⟩,
   ⟨2, NormedSpace.exp ((Complex.I * (Real.pi : ℝ)) •
      (create 2 0 * annihilate 2 0 * create 2 1 * annihilate 2 1))⟩}

end FermionicQC


