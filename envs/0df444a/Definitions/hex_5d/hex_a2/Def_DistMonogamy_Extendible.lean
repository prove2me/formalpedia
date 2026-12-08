-- Prove2me | Definitions.hex_5d.hex_a2.Def_DistMonogamy_Extendible
-- name    : DistMonogamy_Extendible
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T04:46:32.003344+00:00
-- url     : https://prove2.me/theorems/5da2345c-1f3c-57a2-bfae-5db1caad7c92
-- title:
--   $(p,q)$-extendibility (Definition 2) and the set $\mathrm{Ext}(p,q)$
-- statement:
--   A state $\rho_{AB}$ is **$(p,q)$-extendible** (with respect to $B$) if there is a state $\sigma_{AB_1B_2\dots B_{p+q}}$, with arbitrary finite-dimensional systems $B_i$, such that for every $q$-subset $S\subseteq[p+q]$ there is a channel $R_S:B_S\to B$ with $(\mathrm{id}_A\otimes R_S)(\sigma_{AB_S})=\rho_{AB}$. $\mathrm{Ext}(p,q)$ is the set of $(p,q)$-extendible states on a fixed system $A\otimes B$.
--
--   **Formalization Note** The definition is stated for all $p,q\in\mathbb N$; Definition 2's domain $p\ge q$ (and $q\ge1$) is put in the theorems that use it. The extension systems are $B_i=\mathbb C^{m_i}$ with arbitrary $m_i$ (every finite-dimensional system is of this form). Extendibility is always with respect to the second subsystem, as the paper assumes "unless explicitly mentioned". Symmetric extendibility is not used by any statement and is not defined. A $(p,q)$-extendible $\rho$ is automatically a state; `Ext` also records `IsState` explicitly.
-- source:
--   Ahmed and Smith, arXiv:2607.08591v2, Definition 2, p. 2; Lemma 8, p. 3 (Ext)

import Mathlib
import Definitions.hex_60.hex_f6.Def_DistMonogamy_Quantum

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap

/-!
(p,q)-extendibility (Ahmed–Smith, arXiv:2607.08591v2, Definition 2, p. 2).

A state `ρ_{AB}` is `(p,q)`-extendible (with respect to `B`) if there is a state
`σ_{A B_1 … B_{p+q}}` such that for every `q`-subset `S ⊆ [p+q]` some channel
`R_S : B_S → B` gives `(id_A ⊗ R_S)(σ_{A B_S}) = ρ_{AB}`. The extension systems `B_i` are
arbitrary finite-dimensional systems, encoded as `ℂ^{m i}` (index type `Fin (m i)`).
-/

namespace DistMonogamy

/-- Definition 2: `ρ_{AB}` is `(p,q)`-extendible with respect to its second subsystem. -/
def PQExtendible (p q : ℕ) {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    (ρ : Matrix (A × B) (A × B) ℂ) : Prop :=
  ∃ (m : Fin (p + q) → ℕ)
    (σ : Matrix (A × ((i : Fin (p + q)) → Fin (m i))) (A × ((i : Fin (p + q)) → Fin (m i))) ℂ),
    IsState σ ∧
      ∀ S : Finset (Fin (p + q)), S.card = q →
        ∃ R : MatrixMap ((i : {i // i ∈ S}) → Fin (m i)) B ℂ,
          IsChannel R ∧ (MatrixMap.id A ℂ ⊗ₖₘ R) (marginal S σ) = ρ

/-- `Ext(p,q)`: the set of `(p,q)`-extendible states on the fixed system `A ⊗ B`. -/
def Ext (p q : ℕ) (A B : Type*) [Fintype A] [DecidableEq A] [Fintype B] :
    Set (Matrix (A × B) (A × B) ℂ) :=
  {ω | IsState ω ∧ PQExtendible p q ω}

end DistMonogamy


