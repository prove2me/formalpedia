-- Prove2me | Definitions.hex_05.hex_1f.Def_RobustLindbladLearn_Basic
-- name    : RobustLindbladLearn_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:19:02.260827+00:00
-- url     : https://prove2.me/theorems/051f7628-0067-5eb3-9cd6-accad7b6c241
-- title:
--   Pauli strings, supports, superoperators, norms ‖·‖_{2→2}, ‖·‖_{∞→∞}, PTM (7) and χ-coefficients (8), product Pauli eigenstates
-- statement:
--   Basic layer. n-qubit operators M_{2^n} on the published basis Qubits n = Fin n → Bool; Pauli strings are the published labels Pauli n = Fin n → Fin 4 (0 = I, 1 = X, 2 = Y, 3 = Z) with the published matrices, support and weight; P_R (strings supported in R), P°_R, the tensor product P_S ⊗ A_{S̄} (addP), Z_S, single-site strings. Superoperators are the published Super matrices acting by applySuper (P • Q = leftRight P Q), with the Hilbert–Schmidt adjoint (conjugate transpose), the induced norms ‖·‖_{2→2} (published hsNorm) and ‖·‖_{∞→∞} (operator norm), −i[H,·], the dissipator basis P·Q − ½{QP,·}, the Heisenberg semigroup, the PTM L_{P,Q} = 2^{−n}Tr(P L(Q)) (7), the χ-coefficients (8) as coordinates along the orthonormal basis P•Q of the normalized Frobenius inner product, support of operators and superoperators, and product Pauli eigenstates/projectors.
--
--   **Formalization Note** Traces are unnormalized; the diamond norm, complete positivity and e^{tL} are the published ones (LindbladTolerant.Testing).
-- source:
--   Möbus, Bergamaschi, Stilck França, Rouzé, Robust Structure Learning of k-local Lindbladians, arXiv:2606.23652v2, Section 2, eq. (4), p. 9; eqs. (7)–(8), p. 11; eq. (1), p. 3

import Mathlib
import Definitions.hex_1e.hex_69.Def_LindbladTolerant_Testing_lindblad_model

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder

/-!
# Pauli strings, superoperators, PTM and χ-coefficients

Möbus, Bergamaschi, Stilck França, Rouzé, *Robust Structure Learning of k-local Lindbladians*,
arXiv:2606.23652v2, Section 2 (eq. (4), the notation of p. 9, eqs. (7)–(9), p. 11) and the
induced norms of pp. 3, 9, 27.

The `n`-qubit computational basis is the published `LindbladTolerant.Testing.Qubits n =
Fin n → Bool`; Pauli strings are the published labels `Pauli n = Fin n → Fin 4` (letters
`0 = I, 1 = X, 2 = Y, 3 = Z`, so the label `0` is the identity string) with the published
matrices `pauliMatrix`, `support` and `weight` (`wt`). Superoperators on `M_{2^n}` are the
published matrices `Super (Qubits n) (Qubits n)` acting by `applySuper`, with the published
`diamond` norm, `IsCP` and semigroup `evolution L t = exp(tL)`. Traces are unnormalized.
-/

noncomputable section

namespace RobustLindbladLearn

open LindbladTolerant.Testing

/-- Operators on `n` qubits (`M_{2^n}`). -/
abbrev MOp (n : ℕ) : Type := Op (Qubits n)

/-- Linear maps (superoperators) on `M_{2^n}`. -/
abbrev SOp (n : ℕ) : Type := Super (Qubits n) (Qubits n)

/-- χ-coefficient arrays indexed by pairs of Pauli strings. -/
abbrev Arr (n : ℕ) : Type := Pauli n → Pauli n → ℂ

variable {n : ℕ}

/-- The matrix of the Pauli string `P = ⊗_j P_j`, eq. (4). -/
abbrev pm (P : Pauli n) : MOp n := pauliMatrix P

/-- `supp(P) ∪ supp(Q)`, the support `S_v` of a χ-index `v = (P, Q)` (p. 11). -/
def suppPair (P Q : Pauli n) : Finset (Fin n) := support P ∪ support Q

/-- `P_R`: the Pauli strings supported in the region `R` (including the identity), written as
`n`-qubit strings `P_R ⊗ I_{R̄}` (p. 9). -/
def paulisOn (R : Finset (Fin n)) : Finset (Pauli n) :=
  Finset.univ.filter (fun P => support P ⊆ R)

/-- `P°_R = {P ≠ I : supp P ⊆ R}` (p. 9). -/
def paulisOnNI (R : Finset (Fin n)) : Finset (Pauli n) :=
  (paulisOn R).filter (fun P => P ≠ 0)

/-- The tensor product `P_S ⊗ A_{S̄}` of a string `P` with a string `A` acting outside the
support of `P` (`A` overrides `P` on `supp A`; used only for disjoint supports). -/
def addP (P A : Pauli n) : Pauli n := fun j => if A j = 0 then P j else A j

/-- The Pauli string `Z_S = ⊗_{j ∈ S} Z_j`. -/
def zString (S : Finset (Fin n)) : Pauli n := fun j => if j ∈ S then 3 else 0

/-- The single-site Pauli string `σ_j` with letter `a` on site `j`. -/
def single (j : Fin n) (a : Fin 4) : Pauli n := fun i => if i = j then a else 0

/-! ## Superoperators -/

/-- The superoperator `P • Q : X ↦ P X Q` of matrices `A, B` (p. 9). -/
abbrev lr (A B : MOp n) : SOp n := leftRight A B

/-- Application of a superoperator. -/
abbrev app (L : SOp n) (X : MOp n) : MOp n := applySuper L X

/-- The Hilbert–Schmidt adjoint `L†` (`Tr[Y† L(X)] = Tr[(L†Y)† X]`); in the matrix
representation it is the conjugate transpose. -/
def adjHS (L : SOp n) : SOp n := Lᴴ

/-- The operator norm `‖X‖_∞` (largest singular value). -/
def opNorm {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) : ℝ :=
  @Norm.norm _ (Matrix.instL2OpNormedAddCommGroup (m := ι) (n := ι) (𝕜 := ℂ)).toNorm X

/-- The induced Hilbert–Schmidt norm `‖K‖_{2→2} = sup_{X ≠ 0} ‖K(X)‖₂/‖X‖₂` (eq. (1), p. 3),
with the published unnormalized Hilbert–Schmidt norm `hsNorm`. The set is nonempty and bounded
(finite dimension). -/
def norm22 (L : SOp n) : ℝ :=
  sSup {r : ℝ | ∃ X : MOp n, X ≠ 0 ∧ r = hsNorm (app L X) / hsNorm X}

/-- The induced operator norm `‖K‖_{∞→∞} = sup_{A ≠ 0} ‖K(A)‖_∞/‖A‖_∞` (p. 9). -/
def normInf (L : SOp n) : ℝ :=
  sSup {r : ℝ | ∃ X : MOp n, X ≠ 0 ∧ r = opNorm (app L X) / opNorm X}

/-- The Hamiltonian superoperator `−i[H, ·]`. -/
def hamSuper (H : MOp n) : SOp n := (-Complex.I) • (lr H 1 - lr 1 H)

/-- The dissipator basis map `ρ ↦ P ρ Q − ½{Q P, ρ}` of eq. (6). -/
def dissBasis (P Q : Pauli n) : SOp n :=
  lr (pm P) (pm Q) - (1 / 2 : ℂ) • (lr (pm Q * pm P) 1 + lr 1 (pm Q * pm P))

/-- The Heisenberg-picture semigroup `e^{tL†} = (e^{tL})†`. -/
def heis (L : SOp n) (t : ℝ) : SOp n := adjHS (evolution L t)

/-- Trace preservation. -/
def IsTP (Φ : SOp n) : Prop := ∀ X : MOp n, (app Φ X).trace = X.trace

/-! ## PTM and χ-coefficients -/

/-- The Pauli transfer matrix `L_{P,Q} = 2^{−n} Tr(P L(Q))`, eq. (7). -/
def ptm (L : SOp n) (P Q : Pauli n) : ℂ := (pm P * app L (pm Q)).trace / (2 ^ n : ℂ)

/-- The χ-coefficient `χ_{P,Q}` of the unique expansion `L = Σ_{P,Q} χ_{P,Q} P • Q`, eq. (8): the
coordinate of `L` along the orthonormal basis element `P • Q` for the normalized Frobenius inner
product (`⟨P•Q, P'•Q'⟩ = δ_{PP'} δ_{QQ'}`). -/
def chi (L : SOp n) (P Q : Pauli n) : ℂ := frobeniusInner (lr (pm P) (pm Q)) L

/-- `X` is supported on the region `A`: its Pauli expansion only contains strings with support
inside `A` (`X = X_A ⊗ I_{Ā}`). -/
def SuppOn (A : Finset (Fin n)) (X : MOp n) : Prop :=
  ∀ P : Pauli n, pauliCoefficient X P ≠ 0 → support P ⊆ A

/-- The superoperator `K` is supported on the region `e` (acts as the identity map's zero outside
`e`): all its χ-coefficients with `supp P ∪ supp Q ⊄ e` vanish. -/
def SupOpOn (e : Finset (Fin n)) (K : SOp n) : Prop :=
  ∀ P Q : Pauli n, chi K P Q ≠ 0 → suppPair P Q ⊆ e

/-- A single-qubit Pauli eigenstate `(I + (−1)^s σ_b)/2`, `b ∈ {X, Y, Z}` (`b = 0, 1, 2`). -/
def eig1 (b : Fin 3) (s : Bool) : Op Bool :=
  (1 / 2 : ℂ) • (1 + (if s then (-1 : ℂ) else 1) • onePauli ⟨b.val + 1, by omega⟩)

/-- The tensor product `⊗_j ρ_j` of single-qubit operators. -/
def tensorQ (ρ : Fin n → Op Bool) : MOp n := fun x y => ∏ j, ρ j (x j) (y j)

/-- The product Pauli eigenstate (or, for outcome strings, the product Pauli projector)
`⊗_j (I + (−1)^{s_j} σ_{b_j})/2`. -/
def prodEig (b : Fin n → Fin 3) (s : Fin n → Bool) : MOp n := tensorQ (fun j => eig1 (b j) (s j))

end RobustLindbladLearn


