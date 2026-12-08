-- Prove2me | Definitions.hex_32.hex_4a.Def_FermionicQC_MajoranaCode
-- name    : FermionicQC_MajoranaCode
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:55:27.803672+00:00
-- url     : https://prove2.me/theorems/324a6a64-c778-5eec-aff8-59ca22873687
-- title:
--   Majorana codes (41)-(42), the family (43), Pauli words and code distance
-- statement:
--   - `bCode m τ k` $=b_k=\tfrac12(c_{\tau(2k)}+ic_{\tau(2k+1)})$ (Eq. (41)); `stabX m τ k` $=X_k=-ic_{\tau(2k)}c_{\tau(2k+1)}$ (Eq. (42)); `majCodeSpace m τ` $=L_\tau$, the joint $+1$ eigenspace of $X_1,\dots,X_{m-1}$.
--   - `shorZ l k` $=Z_k=-ic_{2kl+1}c_{2(k+2)l-2}$, `shorY l k j` $=Y_{k,j}=-ic_{2kl+2j+3}c_{2kl+2j}$ on $m=l^2$ qubits (Eq. (43)); `shorCodeSpace l`, their joint $+1$ eigenspace.
--   - `pauliOfLabel` ($0=I,1=\sigma^x,2=\sigma^y,3=\sigma^z$), `pauliWord w`, `pauliWeight w` (number of non-identity factors), `cycLabel` ($\sigma^x\mapsto\sigma^y\mapsto\sigma^z\mapsto\sigma^x$).
--   - `IsLogicalPauli L w`: the Pauli word maps $L$ into $L$ and is not a scalar on $L$; `HasCodeDistance L d`: some logical word has weight $d$ and every logical word has weight $\ge d$.
--
--   **Formalization Note** The paper uses the code distance without defining it; this is the standard definition (for Pauli words, preserving a stabilizer code space is equivalent to commuting with every stabilizer).
-- source:
--   arXiv:quant-ph/0003137v2, Sec. 9, Eqs. (41)-(44) (pp. 16-17)

import Mathlib
import Definitions.hex_38.hex_9c.Def_FermiCap_Gaussian_Majorana
import Definitions.hex_6e.hex_7c.Def_FermionicQC_Fock
import Definitions.hex_42.hex_bf.Def_FermionicQC_Gates

/-!
# Quantum codes by Majorana fermions (Sec. 9): the codes (41)-(42), the family (43), code distance

Bravyi, Kitaev, *Fermionic quantum computation*, arXiv:quant-ph/0003137v2, Sec. 9 (pp. 16-17).

Majorana operators are `cAt m i = c_i` of Eq. (24) (0-based, `i < 2m`). Pauli words use the labels
`0 = I, 1 = σ^x, 2 = σ^y, 3 = σ^z`. The code distance (not defined in the paper) is the standard one: the least
weight of a Pauli word that maps the code space into itself without acting on it as a scalar.
-/

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

namespace FermionicQC

open FermiCap.Gaussian

attribute [local instance] Classical.propDecidable

/-- Eq. (41): `b_k = (c_{τ(2k)} + i c_{τ(2k+1)})/2` for a permutation `τ` of `{0, …, 2m-1}`. -/
def bCode (m : ℕ) (τ : Equiv.Perm (Fin (2 * m))) (k : Fin m) : Op m :=
  (1 / 2 : ℂ) • (cAt m (τ ⟨2 * k.val, by omega⟩).val + Complex.I • cAt m (τ ⟨2 * k.val + 1, by omega⟩).val)

/-- Eq. (42): the stabilizer operator `X_k = -i c_{τ(2k)} c_{τ(2k+1)}`. -/
def stabX (m : ℕ) (τ : Equiv.Perm (Fin (2 * m))) (k : Fin m) : Op m :=
  (-Complex.I) • (cAt m (τ ⟨2 * k.val, by omega⟩).val * cAt m (τ ⟨2 * k.val + 1, by omega⟩).val)

/-- The code `L_τ` of Eq. (42): the joint `+1` eigenspace of `X_1, …, X_{m-1}`. -/
def majCodeSpace (m : ℕ) (τ : Equiv.Perm (Fin (2 * m))) : Submodule ℂ (Qubits m → ℂ) :=
  ⨅ (k : Fin m) (_ : 1 ≤ k.val), LinearMap.ker ((stabX m τ k).mulVecLin - LinearMap.id)

/-- Eq. (43), first type, on `m = l²` qubits: `Z_k = -i c_{2kl+1} c_{2(k+2)l-2}` (`k = 0, …, l-2`). -/
def shorZ (l k : ℕ) : Op (l * l) :=
  (-Complex.I) • (cAt (l * l) (2 * k * l + 1) * cAt (l * l) (2 * (k + 2) * l - 2))

/-- Eq. (43), second type: `Y_{k,j} = -i c_{2kl+2j+3} c_{2kl+2j}` (`k = 0, …, l-1`, `j = 0, …, l-2`). -/
def shorY (l k j : ℕ) : Op (l * l) :=
  (-Complex.I) • (cAt (l * l) (2 * k * l + 2 * j + 3) * cAt (l * l) (2 * k * l + 2 * j))

/-- The code space of the family (43): the joint `+1` eigenspace of all `Z_k` (`k ≤ l-2`) and `Y_{k,j}`
(`k ≤ l-1`, `j ≤ l-2`). -/
def shorCodeSpace (l : ℕ) : Submodule ℂ (Qubits (l * l) → ℂ) :=
  (⨅ (k : ℕ) (_ : k + 2 ≤ l), LinearMap.ker ((shorZ l k).mulVecLin - LinearMap.id)) ⊓
    ⨅ (k : ℕ) (_ : k < l) (j : ℕ) (_ : j + 2 ≤ l), LinearMap.ker ((shorY l k j).mulVecLin - LinearMap.id)

/-- One-qubit Pauli matrix with label `0 = I, 1 = σ^x, 2 = σ^y, 3 = σ^z`. -/
def pauliOfLabel : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ := ![1, pauliX, pauliY, pauliZ]

/-- The Pauli word `⊗_s σ^{w_s}` on `n` qubits. -/
def pauliWord {n : ℕ} (w : Fin n → Fin 4) : Op n := pauliString (fun s => pauliOfLabel (w s))

/-- The weight of a Pauli word: the number of qubits on which it is not the identity. -/
def pauliWeight {n : ℕ} (w : Fin n → Fin 4) : ℕ := (Finset.univ.filter (fun s => w s ≠ 0)).card

/-- A logical Pauli word of the code `L`: it maps `L` into `L` and its restriction to `L` is not a scalar. -/
def IsLogicalPauli {n : ℕ} (L : Submodule ℂ (Qubits n → ℂ)) (w : Fin n → Fin 4) : Prop :=
  (∀ ψ ∈ L, pauliWord w *ᵥ ψ ∈ L) ∧ ¬ ∃ c : ℂ, ∀ ψ ∈ L, pauliWord w *ᵥ ψ = c • ψ

/-- `L` has code distance `d`: some logical Pauli word has weight `d` and every logical Pauli word has weight
at least `d`. -/
def HasCodeDistance {n : ℕ} (L : Submodule ℂ (Qubits n → ℂ)) (d : ℕ) : Prop :=
  (∃ w, IsLogicalPauli L w ∧ pauliWeight w = d) ∧ ∀ w, IsLogicalPauli L w → d ≤ pauliWeight w

/-- The cyclic relabelling `σ^x ↦ σ^y ↦ σ^z ↦ σ^x` of Pauli labels (p. 17). -/
def cycLabel : Fin 4 → Fin 4 := ![0, 2, 3, 1]

end FermionicQC


