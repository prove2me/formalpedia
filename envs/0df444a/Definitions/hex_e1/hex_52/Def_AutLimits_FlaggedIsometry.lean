-- Prove2me | Definitions.hex_e1.hex_52.Def_AutLimits_FlaggedIsometry
-- name    : AutLimits_FlaggedIsometry
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:15:00.143307+00:00
-- url     : https://prove2.me/theorems/e152b7d2-02c5-5f71-a1e6-564f34cc706b
-- title:
--   $\mathrm{Sp}(k,\mathbb F_2)$, $O(k,\mathbb F_2)$ on $\mathbb F_2^k$ and the flagged isometry groups $F^{\mathrm{Sp}}_m(k,\mathbb F_2)$, $F^O_m(k,\mathbb F_2)$
-- statement:
--   With $E_j=\langle e_1,\dots,e_j\rangle\subseteq\mathbb F_2^k$, $s=k-2m$: $P_m(k,\mathbb F_2)$ stabilizes $E_m\subseteq E_{k-m}$; $F^{\mathrm{Sp}}_m$ (resp. $F^O_m$) are the elements of $P_m$ whose induced action on $Q_m=E_{k-m}/E_m$ preserves the alternating form with Gram matrix $\Omega_{s/2}$ (resp. the form with Gram matrix $I_s$) on the middle coordinates $m,\dots,k-m-1$ (Eqs. (B42)-(B47)), written as preserving the induced degenerate form on $E_{k-m}$. $\mathrm{Sp}(k,\mathbb F_2)$ ($k$ even) and $O(k,\mathbb F_2)=\{M:M^\top M=I\}$ are the cases $m=0$ (Eqs. (B44), (B46), (B48)); zero-dimensional groups are trivial.
-- source:
--   Koh, Majidy, Chakraborty, Gong, Tan, Yao, arXiv:2609.19250v1, Appendices A-E (pp. 21-104)

import Mathlib
import Definitions.hex_56.hex_3f.Def_AutLimits_Symplectic

set_option autoImplicit false

open Matrix Pointwise

/-!
# `Sp(k, F₂)`, `O(k, F₂)` on `F₂^k` and the flagged isometry groups

Koh, Majidy, Chakraborty, Gong, Tan, Yao, arXiv:2609.19250v1, Definition 37 (p. 46), Eqs.
(B42)-(B48). These act on `F₂^k` (`k × k` matrices), unlike the logical `Sp(2k, F₂)`.

The basis `(e₁, …, e_k)` of Definition 37 is the standard basis, `e_{j+1}` the `j`-th coordinate
of `Fin k`; `E_j = ⟨e₁, …, e_j⟩` is the set of vectors vanishing on the coordinates `≥ j`. The
quotient `Q_m = E_{k-m}/E_m` has the basis of coordinates `m, …, k-m-1`; the alternating form
`β_Sp` on it has Gram matrix `Ω_{s/2}` (coordinate `m + i` paired with `m + s/2 + i`) and the
nonalternating form `β_O` has Gram matrix `I_s` (Eqs. (B44), (B46)). Preserving the induced
form on `Q_m` is stated through the degenerate form on `E_{k-m}` with radical `E_m` that it
induces, which is the block condition of Eq. (B47).
-/

namespace AutLimits

/-- `E_j = ⟨e₁, …, e_j⟩ ⊆ F₂^k` (Definition 37). -/
def Eflag (k j : ℕ) : Set (Fin k → ZMod 2) := {v | ∀ i : Fin k, j ≤ (i : ℕ) → v i = 0}

/-- The alternating form with Gram matrix `Ω_{s/2}` on the middle coordinates
`m, …, k-m-1` (`s = k - 2m`), zero on the other coordinates. -/
def midSpForm (m k : ℕ) (v w : Fin k → ZMod 2) : ZMod 2 :=
  ∑ i : Fin k, ∑ j : Fin k,
    if m ≤ (i : ℕ) ∧ (i : ℕ) + m < k ∧ m ≤ (j : ℕ) ∧ (j : ℕ) + m < k ∧
        ((i : ℕ) + (k - 2 * m) / 2 = j ∨ (j : ℕ) + (k - 2 * m) / 2 = i)
    then v i * w j else 0

/-- The dot-product form with Gram matrix `I_s` on the middle coordinates `m, …, k-m-1`, zero on
the other coordinates. -/
def midDotForm (m k : ℕ) (v w : Fin k → ZMod 2) : ZMod 2 :=
  ∑ i : Fin k, if m ≤ (i : ℕ) ∧ (i : ℕ) + m < k then v i * w i else 0

/-- `Sp(k, F₂) = {M ∈ GL(k, F₂) : Mᵀ Ω_{k/2} M = Ω_{k/2}}` for even `k` (Eq. (B44)); `Sp(0, F₂)`
is trivial. Only used for even `k`. -/
def SpGL (k : ℕ) : Subgroup (GLk k) := preservingOn Set.univ (midSpForm 0 k)

/-- `O(k, F₂) = {M ∈ GL(k, F₂) : Mᵀ M = I_k}` (Eq. (B46)), the isometries of the dot product. -/
def OGL (k : ℕ) : Subgroup (GLk k) := preservingOn Set.univ (midDotForm 0 k)

/-- `P_m(k, F₂) = {g ∈ GL(k, F₂) : g(E_m) = E_m, g(E_{k-m}) = E_{k-m}}` (Eq. (B42)). -/
def flagStab (m k : ℕ) : Subgroup (GLk k) :=
  MulAction.stabilizer (GLk k) (Eflag k m) ⊓ MulAction.stabilizer (GLk k) (Eflag k (k - m))

/-- `F^{Sp}_m(k, F₂) = π_m⁻¹(Isom(Q_m, β_Sp))` (Eq. (B43)): elements of `P_m(k, F₂)` whose
induced action on `Q_m = E_{k-m}/E_m` lies in `Sp(s, F₂)`, `s = k - 2m` even. -/
def FSp (m k : ℕ) : Subgroup (GLk k) :=
  MulAction.stabilizer (GLk k) (Eflag k m) ⊓ preservingOn (Eflag k (k - m)) (midSpForm m k)

/-- `F^O_m(k, F₂) = π_m⁻¹(Isom(Q_m, β_O))` (Eq. (B45)): elements of `P_m(k, F₂)` whose induced
action on `Q_m` lies in `O(s, F₂)`. -/
def FO (m k : ℕ) : Subgroup (GLk k) :=
  MulAction.stabilizer (GLk k) (Eflag k m) ⊓ preservingOn (Eflag k (k - m)) (midDotForm m k)

end AutLimits


