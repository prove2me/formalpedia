-- Prove2me | Definitions.hex_c0.hex_27.Def_ChoiAlmostIID_QECC
-- name    : ChoiAlmostIID_QECC
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:26:52.256049+00:00
-- url     : https://prove2.me/theorems/c0270383-8cbb-5709-b8ae-92b30b6f17bb
-- title:
--   Weight, $t$-qubit errors $\mathcal E^{(N)}_t$, QECC and code distance (Definitions 7-9)
-- statement:
--   For qubits labelled by a finite type $\iota$ (the paper's $[N]$ is $\iota=\mathrm{Fin}\,N$):
--   * $\mathrm{wt}(E)$: the least $|S|$ with $E=E_S\otimes1_{S^c}$ (Definition 7); $\mathcal E^{(N)}_t=\operatorname{span}\{E:\mathrm{wt}(E)\le t\}$ (C2).
--   * Definition 8: $(U,\mathcal E)$ is a QECC if there is a recovery channel $\mathcal R$ with $\mathcal R(EU|\psi\rangle\langle\psi|U^\dagger E^\dagger)=c_E|\psi\rangle\langle\psi|$ for every $E\in\mathcal E$ (one constant $c_E$ per error) and every state $|\psi\rangle$.
--   * Definition 9: $d(\mathcal C)=\min\{\mathrm{wt}(F):P_{\mathcal C}FP_{\mathcal C}\notin\mathbb CP_{\mathcal C}\}$, $P_{\mathcal C}=UU^\dagger$, valued in $\mathbb N\cup\{\infty\}$.
--   * The operator $1_M\otimes|\xi\rangle_S$.
--
--   **Formalization Note** The distance is the infimum in `ℕ∞`, so a code with no qualifying $F$ (e.g. $K=1$) has distance $\infty$ rather than a junk value. The weight is an `sInf` over a set containing $|\iota|$.
-- source:
--   arXiv:2610.00442v1, Appendix C, Definitions 7-9, pp. 36-37

import Mathlib
import Definitions.hex_03.hex_72.Def_ChoiAlmostIID_Systems

open Matrix
open scoped ComplexOrder

namespace ChoiAlmostIID

/-!
# Quantum error correction: weight, `t`-qubit errors, QECC, distance

Ye, Bergh, Datta, arXiv:2610.00442v1, Appendix C, Definitions 7-9 (pp. 36-37).

A register of qubits labelled by a finite type `ι` is `(ℂ²)^{⊗ι} = ℂ^(ι → Fin 2)`; the paper's
`N`-qubit space `ℋ_N` is the case `ι = Fin N`. Weight depends only on which qubits an operator
touches, so relabelling the qubits by a bijection changes nothing.
-/

variable {ι M : Type} [Fintype ι] [DecidableEq ι] [Fintype M] [DecidableEq M]

/-- `E = E_S ⊗ 1_{S^c}` for some `E_S ∈ ℒ((ℂ²)^{⊗S})`: `E` acts on the qubits of `S` only. -/
def SupportedOn (S : Finset ι) (E : Matrix (ι → Fin 2) (ι → Fin 2) ℂ) : Prop :=
  ∃ ES : Matrix (S → Fin 2) (S → Fin 2) ℂ, ∀ x y : ι → Fin 2,
    E x y = ES (fun i => x i) (fun i => y i) * (if ∀ i ∉ S, x i = y i then 1 else 0)

/-- Definition 7, p. 36: the **weight** `wt(E)`, the minimum cardinality of a set `S` of qubits
with `E = E_S ⊗ 1_{S^c}` (the set of such cardinalities contains `|ι|`, `S = univ`). -/
noncomputable def weight (E : Matrix (ι → Fin 2) (ι → Fin 2) ℂ) : ℕ :=
  sInf {k | ∃ S : Finset ι, S.card = k ∧ SupportedOn S E}

/-- Definition 7, Eq. (C2), p. 37: the space of `t`-qubit errors
`ℰ^{(N)}_t = span{E : wt(E) ≤ t}` (coherent superpositions of errors on different supports
included). -/
noncomputable def errSpace (ι : Type) [Fintype ι] [DecidableEq ι] (t : ℕ) :
    Submodule ℂ (Matrix (ι → Fin 2) (ι → Fin 2) ℂ) :=
  Submodule.span ℂ {E | weight E ≤ t}

/-- Definition 8, Eq. (C3), p. 37: `ℛ` is a **recovery map** for `(U, ℰ)`: for every `E ∈ ℰ` there
is a constant `c_E` such that `ℛ(E U|ψ⟩⟨ψ|U† E†) = c_E |ψ⟩⟨ψ|` for every state `|ψ⟩ ∈ ℋ_M`. -/
def IsRecovery (R : SupOp (ι → Fin 2) M) (U : Matrix (ι → Fin 2) M ℂ)
    (errs : Set (Matrix (ι → Fin 2) (ι → Fin 2) ℂ)) : Prop :=
  ∀ E ∈ errs, ∃ cE : ℂ, ∀ ψ : M → ℂ, IsUnitVec ψ →
    R (E * U * ketBra ψ ψ * Uᴴ * Eᴴ) = cE • ketBra ψ ψ

/-- Definition 8, p. 37: `(U, ℰ)` is a **quantum error-correcting code** (`U` an encoding isometry):
there is a recovery channel `ℛ ∈ CPTP(ℋ_N, ℋ_M)` satisfying (C3). -/
def IsQECC (U : Matrix (ι → Fin 2) M ℂ) (errs : Set (Matrix (ι → Fin 2) (ι → Fin 2) ℂ)) : Prop :=
  ∃ R : SupOp (ι → Fin 2) M, IsCPTP R ∧ IsRecovery R U errs

/-- Definition 9, Eq. (C5), p. 37: the **distance** of the code space `𝒞 = Image(U)`,
`d(𝒞) = min{wt(F) : P_𝒞 F P_𝒞 ∉ ℂ P_𝒞}` with `P_𝒞 = U U†`, valued in `ℕ∞` (`⊤` when no `F`
qualifies, e.g. `dim 𝒞 = 1`). An `((N, K, d))` QECC has `dim 𝒞 = K` and `d(𝒞) = d`. -/
noncomputable def codeDistance (U : Matrix (ι → Fin 2) M ℂ) : ℕ∞ :=
  ⨅ (F : Matrix (ι → Fin 2) (ι → Fin 2) ℂ) (_ : ∀ c : ℂ, U * Uᴴ * F * (U * Uᴴ) ≠ c • (U * Uᴴ)),
    (weight F : ℕ∞)

/-- The operator `1_M ⊗ |ξ⟩_S ∈ ℒ(ℋ_M, ℋ_M ⊗ ℋ_S)`. -/
def idTensorKet {S : Type} (ξ : S → ℂ) : Matrix (M × S) M ℂ :=
  Matrix.of fun p j => if p.1 = j then ξ p.2 else 0

end ChoiAlmostIID


