-- Prove2me | Definitions.hex_b4.hex_9f.Def_AntisymEnt_RepTheory
-- name    : AntisymEnt_RepTheory
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:03:32.28117+00:00
-- url     : https://prove2.me/theorems/b49fcda7-b517-574d-882f-67547c1679be
-- title:
--   Appendix A: Young symmetrisers and $V_\lambda$, the plethysms of $\wedge^2$, projectors (A2)-(A4), states (A5)-(A7), and $\Psi$, $Q$, $\mathbb P$ of Lemma 17
-- statement:
--   $(\mathbb C^d)^{\otimes k}$ has basis $\mathrm{Fin}\,k\to\mathrm{Fin}\,d$. A permutation $\pi$ of the factors acts by $(\pi v)(x)=v(x\circ\pi)$; the paper's factors $1,2,3,4=A,B,A',B'$ are $0,1,2,3$, so $(12)$ swaps $A,B$, $(13)$ swaps $A,A'$, etc. $U(d)$ acts by $g^{\otimes k}$.
--
--   * **Young symmetriser** (p. 5, p. 19). For a diagram $\lambda$ (row lengths), number its boxes row by row; $R(T)$, $C(T)$ are the row and column groups. $V_\lambda$ is the image of $(\sum_{\pi\in C(T)}\operatorname{sign}\pi\,\pi)(\sum_{\pi\in R(T)}\pi)$ in $(\mathbb C^d)^{\otimes|\lambda|}$.
--   * **Representations.** For a set $G$ of matrices acting through `act`: `IsInvariant` (each $g$ maps $V$ into $V$), `IsIrreducible` (nonzero, invariant, no invariant subspaces other than $0$ and $V$), `RepIso` (a linear isomorphism of the subspaces intertwining the actions).
--   * **Plethysms.** $W=\wedge^2\mathbb C^d$; $W\otimes W$ is the range of $P_\wedge\otimes P_\wedge=\tfrac14(e-(12))(e-(34))$; $\mathrm{Sym}^2(W)$, $\wedge^2(W)$ are the ranges of $(P_\wedge\otimes P_\wedge)\tfrac12(e\pm(13)(24))$.
--   * **(A2)-(A7).** $P_{[1111]}=\tfrac1{24}\sum_\pi\operatorname{sign}(\pi)\pi$, $P_{[22]}=\tfrac1{48}(e-(12))(e-(34))(e+(13))(e+(24))(e-(12))(e-(34))$, $P_{[211]}=\tfrac14(e-(12))(e-(34))-P_{[1111]}-P_{[22]}$; $\rho_{[1111]}=\frac{24}{d(d-1)(d-2)(d-3)}P_{[1111]}$, $\rho_{[22]}=\frac{12}{(d+1)d^2(d-1)}P_{[22]}$, $\rho_{[211]}=\frac{8}{(d+1)d(d-1)(d-2)}P_{[211]}$. The labels are listed as `Diag` in the paper's order $[1111],[22],[211]$.
--   * **Lemma 17.** $\Phi=|\Phi\rangle\langle\Phi|$, $|\Phi\rangle=d^{-1/2}\sum_i|ii\rangle$ on a pair of factors. $\Psi=\frac{2d}{d-1}(P_\wedge\otimes P_\wedge)(\Phi_{AA'}\otimes\Phi_{BB'})(P_\wedge\otimes P_\wedge)$, $Q=\frac{4d}{d-2}(P_\wedge\otimes P_\wedge)((1-\Phi)_{AA'}\otimes\Phi_{BB'})(P_\wedge\otimes P_\wedge)$ (corrected constant, see Lemma 17), $\mathbb P=P_\wedge\otimes P_\wedge-Q-\Psi$, and $|\Psi\rangle=\binom d2^{-1/2}\sum_{i<j}|\psi_{ij}\rangle|\psi_{ij}\rangle$, $|\psi_{ij}\rangle=(|ij\rangle-|ji\rangle)/\sqrt2$.
--   * $\operatorname{Tr}_{BB'}$ leaves an operator on $A\otimes A'$; $\Gamma$ is the partial transpose of the $A'B'$ factors; $SU(d)$ acts on the partially transposed space by $g\otimes g\otimes\bar g\otimes\bar g$. The diagrams $(2,1^{d-2})$ and $(2,2,1^{d-4})$ have $d$ boxes.
--
--   **Formalization Note** Whether permutations act on the left or the right does not change (A2)-(A4): the factors of (A3) are self-inverse and the two halves commute. At $d=3$, $P_{[1111]}=0$ and the normalisation of $\rho_{[1111]}$ is $24/0=0$ in Lean; every statement about $\rho_{[1111]}$ assumes $d\ge4$. The printed constant of $Q$ is $\frac{2d}{d-2}$; that operator is $\tfrac12Q$, not a projection (Lemma 17).
-- source:
--   Christandl, Schuch, Winter, Entanglement of the Antisymmetric State, arXiv:0910.4151v5, Sec. II, pp. 4-5; Appendix A, pp. 17-22

import Mathlib
import Definitions.hex_ab.hex_b7.Def_AntisymEnt_Basic

open Matrix
open scoped ComplexOrder

namespace AntisymEnt

/-!
# Representation theory of Appendix A: Young symmetrisers, plethysms, the projectors
# `P_[1111]`, `P_[22]`, `P_[211]`, the states `ρ_y`, and the projections `Ψ`, `Q`, `ℙ`

Christandl, Schuch, Winter, arXiv:0910.4151v5, Sec. II (pp. 4-5) and Appendix A (pp. 17-22).

**Tensor powers and permutations.** `(ℂ^d)^{⊗k}` has basis `Fin k → Fin d`; vectors are
functions `(Fin k → Fin d) → ℂ` and operators act by `Matrix.mulVec`. A permutation `π` of the
`k` factors acts by `permOp π`, `(permOp π v)(x) = v(x ∘ π)`; a transposition `(ij)` swaps
factors `i` and `j`. The paper's factors `1, 2, 3, 4` = `A, B, A', B'` are `0, 1, 2, 3` here, so
`(12) = tp 0 1`, `(34) = tp 2 3`, `(13) = tp 0 2`, `(24) = tp 1 3`. `U(d)` acts by
`g^{⊗k} = kronPow g k`.

**Young symmetrisers (p. 5).** A Young diagram `λ = (λ₁ ≥ λ₂ ≥ …)` is a list of row lengths;
its `|λ|` boxes are numbered row by row (the row-reading standard tableau). `R(T)` and `C(T)`
are the permutations preserving every row, resp. every column. The Young symmetriser is
`(Σ_{π ∈ C(T)} sign π · π)(Σ_{π ∈ R(T)} π)` (the paper's `Q_T`, p. 19), and
`V_λ := youngSpace λ d` is its image in `(ℂ^d)^{⊗|λ|}`, a `U(d)`-subrepresentation of `g^{⊗|λ|}`
(`0` when `λ` has more than `d` rows). Any standard tableau gives an isomorphic representation.

**Representations.** For a set `G` of matrices acting through `act`, a subspace `V` is invariant
(`IsInvariant`), irreducible (`IsIrreducible`: nonzero, invariant, no invariant subspaces besides
`0` and `V`), and two invariant subspaces are isomorphic representations (`RepIso`: a linear
isomorphism intertwining the actions).

**Plethysms (p. 17-18).** `W = ∧²ℂ^d` sits in `(ℂ^d)^{⊗2}`; `W ⊗ W ⊂ (ℂ^d)^{⊗4}` (factors
`ABA'B'`) is the range of `P_∧ ⊗ P_∧ = ¼(e−(12))(e−(34))` (`projWW`). The swap of the two `W`
factors is `(13)(24)`; `Sym²(W)` and `∧²(W)` are the ranges of `projWW · ½(e ± (13)(24))`.
`U(d)` acts by `g^{⊗4}` (i.e. `∧²g ⊗ ∧²g`).

**The labels.** `Diag` lists the three Young diagrams `[1111] = (1,1,1,1)`, `[22] = (2,2)`,
`[211] = (2,1,1)` in the paper's order. `projY` are the operators (A2)-(A4) and `rhoY` the states
(A5)-(A7): `ρ_[1111] = 24/(d(d−1)(d−2)(d−3)) P_[1111]` (a state for `d ≥ 4`; at `d = 3` the
operator is `0`), `ρ_[22] = 12/((d+1)d²(d−1)) P_[22]`, `ρ_[211] = 8/((d+1)d(d−1)(d−2)) P_[211]`.

**Lemma 17 objects.** `Φ` is the normalised maximally entangled projector `|Φ⟩⟨Φ|`,
`|Φ⟩ = d^{-1/2} Σᵢ |ii⟩`, on a pair of factors; `pairOp X Y` is `X_{AA'} ⊗ Y_{BB'}`. Then
`Ψ = (2d/(d−1)) (P_∧⊗P_∧)(Φ_{AA'}⊗Φ_{BB'})(P_∧⊗P_∧)`,
`Q = (4d/(d−2)) (P_∧⊗P_∧)((1−Φ)_{AA'}⊗Φ_{BB'})(P_∧⊗P_∧)` (**corrected**: the printed constant
`2d/(d−2)` gives one half of the projection, see Lemma 17), `ℙ = P_∧⊗P_∧ − Q − Ψ`.
`psiVec` is `|Ψ⟩ = C(d,2)^{-1/2} Σ_{i<j} |ψ_ij⟩_{AB}|ψ_ij⟩_{A'B'}`, `|ψ_ij⟩ = (|ij⟩−|ji⟩)/√2`.
`ptransposeWW` is the partial transpose `Γ` of the `A'B'` factors (the `AB : A'B'` cut), and
`SU(d)` acts on the partially transposed space by `g ⊗ g ⊗ ḡ ⊗ ḡ` (`mixedAction`).
`traceBBp` is `Tr_{BB'}`, leaving an operator on `A ⊗ A' ≅ ℂ^d ⊗ ℂ^d`.
-/

/-- The action of a permutation `π` of the `k` tensor factors: `(permOp π v)(x) = v(x ∘ π)`. -/
def permOp {k d : ℕ} (π : Equiv.Perm (Fin k)) : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ :=
  fun x y => if y = x ∘ π then 1 else 0

/-- The transposition `(ij)` of tensor factors `i` and `j` (0-indexed). -/
def tp {k d : ℕ} (i j : Fin k) : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ :=
  permOp (Equiv.swap i j)

section Young

/-- The row of box number `k` in the row-reading numbering of the diagram `la`. -/
def rowOf (la : List ℕ) (k : ℕ) : ℕ :=
  ((List.range la.length).find? (fun r => decide (k < (la.take (r + 1)).sum))).getD la.length

/-- The column of box number `k` in the row-reading numbering of the diagram `la`. -/
def colOf (la : List ℕ) (k : ℕ) : ℕ :=
  k - (la.take (rowOf la k)).sum

/-- The row group `R(T)` of the row-reading tableau of shape `la`. -/
def rowGroup (la : List ℕ) : Finset (Equiv.Perm (Fin la.sum)) :=
  Finset.univ.filter (fun π => ∀ i, rowOf la (π i) = rowOf la i)

/-- The column group `C(T)` of the row-reading tableau of shape `la`. -/
def colGroup (la : List ℕ) : Finset (Equiv.Perm (Fin la.sum)) :=
  Finset.univ.filter (fun π => ∀ i, colOf la (π i) = colOf la i)

/-- The Young symmetriser `(Σ_{π ∈ C(T)} sign π · π)(Σ_{π ∈ R(T)} π)` on `(ℂ^d)^{⊗|la|}`. -/
def youngSymm (la : List ℕ) (d : ℕ) : Matrix (Fin la.sum → Fin d) (Fin la.sum → Fin d) ℂ :=
  (∑ π ∈ colGroup la, ((Equiv.Perm.sign π : ℤ) : ℂ) • permOp π) * (∑ π ∈ rowGroup la, permOp π)

/-- `V_λ ⊆ (ℂ^d)^{⊗|λ|}`: the image of the Young symmetriser (p. 5). -/
noncomputable def youngSpace (la : List ℕ) (d : ℕ) : Submodule ℂ ((Fin la.sum → Fin d) → ℂ) :=
  LinearMap.range (Matrix.toLin' (youngSymm la d))

end Young

section Rep

variable {M ι κ : Type*} [Fintype ι] [Fintype κ]

/-- `V` is invariant under `act g` for every `g ∈ G`. -/
def IsInvariant (G : Set M) (act : M → Matrix ι ι ℂ) (V : Submodule ℂ (ι → ℂ)) : Prop :=
  ∀ g ∈ G, ∀ v ∈ V, act g *ᵥ v ∈ V

/-- `V` is an irreducible representation of `G` (acting by `act`): nonzero, invariant, and with no
invariant subspaces other than `0` and `V`. -/
def IsIrreducible (G : Set M) (act : M → Matrix ι ι ℂ) (V : Submodule ℂ (ι → ℂ)) : Prop :=
  V ≠ ⊥ ∧ IsInvariant G act V ∧
    ∀ W : Submodule ℂ (ι → ℂ), W ≤ V → IsInvariant G act W → W = ⊥ ∨ W = V

/-- The invariant subspaces `V` (action `act₁`) and `W` (action `act₂`) are isomorphic
representations of `G`: some linear isomorphism `V ≃ W` intertwines the actions. -/
def RepIso (G : Set M) (act₁ : M → Matrix ι ι ℂ) (V : Submodule ℂ (ι → ℂ))
    (act₂ : M → Matrix κ κ ℂ) (W : Submodule ℂ (κ → ℂ)) : Prop :=
  ∃ e : V ≃ₗ[ℂ] W, ∀ g ∈ G, ∀ (v : V) (h : act₁ g *ᵥ (v : ι → ℂ) ∈ V),
    ((e ⟨act₁ g *ᵥ (v : ι → ℂ), h⟩ : W) : κ → ℂ) = act₂ g *ᵥ ((e v : W) : κ → ℂ)

end Rep

/-- The unitary group `U(d)` as a set of matrices. -/
def UGroup (d : ℕ) : Set (Matrix (Fin d) (Fin d) ℂ) :=
  (unitaryGroup (Fin d) ℂ : Set (Matrix (Fin d) (Fin d) ℂ))

/-- The special unitary group `SU(d)` as a set of matrices. -/
def SUGroup (d : ℕ) : Set (Matrix (Fin d) (Fin d) ℂ) :=
  (specialUnitaryGroup (Fin d) ℂ : Set (Matrix (Fin d) (Fin d) ℂ))

/-- `g ↦ g^{⊗k}` on `(ℂ^d)^{⊗k}`. -/
def tensorAction (k d : ℕ) (g : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ :=
  kronPow g k

/-- `g ↦ g ⊗ g ⊗ ḡ ⊗ ḡ` on `(ℂ^d)^{⊗4}` (factors `A B A' B'`), the action on `∧² ⊗ (∧²)*`. -/
def mixedAction (d : ℕ) (g : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin 4 → Fin d) (Fin 4 → Fin d) ℂ :=
  fun x y => g (x 0) (y 0) * g (x 1) (y 1) * star (g (x 2) (y 2)) * star (g (x 3) (y 3))

/-- The range of an operator, as a subspace. -/
noncomputable def ran {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℂ) :
    Submodule ℂ (ι → ℂ) :=
  LinearMap.range (Matrix.toLin' P)

section Four

variable (d : ℕ)

/-- `P_∧ ⊗ P_∧ = ¼(e − (12))(e − (34))`, the projector onto `W ⊗ W = ∧²ℂ^d ⊗ ∧²ℂ^d`. -/
noncomputable def projWW : Matrix (Fin 4 → Fin d) (Fin 4 → Fin d) ℂ :=
  (1 / 4 : ℂ) • ((1 - tp 0 1) * (1 - tp 2 3))

/-- The swap `(13)(24)` of the two `W` factors. -/
def swapWW : Matrix (Fin 4 → Fin d) (Fin 4 → Fin d) ℂ :=
  tp 0 2 * tp 1 3

/-- The projector `(P_∧ ⊗ P_∧) · ½(e + (13)(24))` onto `Sym²(W)`. -/
noncomputable def projSym2W : Matrix (Fin 4 → Fin d) (Fin 4 → Fin d) ℂ :=
  projWW d * ((1 / 2 : ℂ) • (1 + swapWW d))

/-- The projector `(P_∧ ⊗ P_∧) · ½(e − (13)(24))` onto `∧²(W)`. -/
noncomputable def projAlt2W : Matrix (Fin 4 → Fin d) (Fin 4 → Fin d) ℂ :=
  projWW d * ((1 / 2 : ℂ) • (1 - swapWW d))

/-- The plethysm `Sym²(∧²ℂ^d) ⊂ (ℂ^d)^{⊗4}`. -/
noncomputable def sym2W : Submodule ℂ ((Fin 4 → Fin d) → ℂ) := ran (projSym2W d)

/-- The plethysm `∧²(∧²ℂ^d) ⊂ (ℂ^d)^{⊗4}`. -/
noncomputable def alt2W : Submodule ℂ ((Fin 4 → Fin d) → ℂ) := ran (projAlt2W d)

/-- (A2): `P_[1111] = (1/24) Σ_{π ∈ S₄} sign(π) π`. -/
noncomputable def proj1111 : Matrix (Fin 4 → Fin d) (Fin 4 → Fin d) ℂ :=
  (1 / 24 : ℂ) • ∑ π : Equiv.Perm (Fin 4), ((Equiv.Perm.sign π : ℤ) : ℂ) • permOp π

/-- (A3): `P_[22] = (1/48)(e−(12))(e−(34))(e+(13))(e+(24))(e−(12))(e−(34))`. -/
noncomputable def proj22 : Matrix (Fin 4 → Fin d) (Fin 4 → Fin d) ℂ :=
  (1 / 48 : ℂ) • ((1 - tp 0 1) * (1 - tp 2 3) * (1 + tp 0 2) * (1 + tp 1 3) *
    (1 - tp 0 1) * (1 - tp 2 3))

/-- (A4): `P_[211] = ¼(e−(12))(e−(34)) − P_[1111] − P_[22]`. -/
noncomputable def proj211 : Matrix (Fin 4 → Fin d) (Fin 4 → Fin d) ℂ :=
  projWW d - proj1111 d - proj22 d

end Four

/-- The three Young diagrams with four boxes of Lemma 14, in the paper's order. -/
inductive Diag
  | d1111
  | d22
  | d211
  deriving DecidableEq

instance : Fintype Diag :=
  ⟨{.d1111, .d22, .d211}, by intro x; cases x <;> simp⟩

/-- The row lengths of each diagram. -/
def Diag.shape : Diag → List ℕ
  | .d1111 => [1, 1, 1, 1]
  | .d22 => [2, 2]
  | .d211 => [2, 1, 1]

/-- The projectors (A2)-(A4). -/
noncomputable def projY (d : ℕ) : Diag → Matrix (Fin 4 → Fin d) (Fin 4 → Fin d) ℂ
  | .d1111 => proj1111 d
  | .d22 => proj22 d
  | .d211 => proj211 d

/-- The states (A5)-(A7), `ρ_y = P_y / dim V_y`. -/
noncomputable def rhoY (d : ℕ) : Diag → Matrix (Fin 4 → Fin d) (Fin 4 → Fin d) ℂ
  | .d1111 => ((24 : ℂ) / ((d : ℂ) * ((d : ℂ) - 1) * ((d : ℂ) - 2) * ((d : ℂ) - 3))) • proj1111 d
  | .d22 => ((12 : ℂ) / (((d : ℂ) + 1) * (d : ℂ) ^ 2 * ((d : ℂ) - 1))) • proj22 d
  | .d211 => ((8 : ℂ) / (((d : ℂ) + 1) * (d : ℂ) * ((d : ℂ) - 1) * ((d : ℂ) - 2))) • proj211 d

/-- The partial trace `Tr_{BB'}` of an operator on `A B A' B'`, leaving `A ⊗ A'`. -/
def traceBBp {d : ℕ} (X : Matrix (Fin 4 → Fin d) (Fin 4 → Fin d) ℂ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  fun p q => ∑ b, ∑ b', X ![p.1, b, p.2, b'] ![q.1, b, q.2, b']

/-- The partial transpose `Γ` of the `A'B'` factors (the `AB : A'B'` cut). -/
def ptransposeWW {d : ℕ} (X : Matrix (Fin 4 → Fin d) (Fin 4 → Fin d) ℂ) :
    Matrix (Fin 4 → Fin d) (Fin 4 → Fin d) ℂ :=
  fun x y => X ![x 0, x 1, y 2, y 3] ![y 0, y 1, x 2, x 3]

/-- The normalised maximally entangled projector `Φ = |Φ⟩⟨Φ|`, `|Φ⟩ = d^{-1/2} Σᵢ |ii⟩`. -/
noncomputable def maxEntProj (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  fun p q => if p.1 = p.2 ∧ q.1 = q.2 then (d : ℂ)⁻¹ else 0

/-- `X_{AA'} ⊗ Y_{BB'}` on `A B A' B'`. -/
def pairOp {d : ℕ} (X Y : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    Matrix (Fin 4 → Fin d) (Fin 4 → Fin d) ℂ :=
  fun x y => X (x 0, x 2) (y 0, y 2) * Y (x 1, x 3) (y 1, y 3)

/-- Lemma 17: `Ψ = (2d/(d−1)) (P_∧⊗P_∧)(Φ_{AA'}⊗Φ_{BB'})(P_∧⊗P_∧)`. -/
noncomputable def psiProj (d : ℕ) : Matrix (Fin 4 → Fin d) (Fin 4 → Fin d) ℂ :=
  ((2 * (d : ℂ)) / ((d : ℂ) - 1)) •
    (projWW d * pairOp (maxEntProj d) (maxEntProj d) * projWW d)

/-- Lemma 17, corrected: `Q = (4d/(d−2)) (P_∧⊗P_∧)((1−Φ)_{AA'}⊗Φ_{BB'})(P_∧⊗P_∧)` (printed
constant `2d/(d−2)`, which gives `½ Q`). -/
noncomputable def qProj (d : ℕ) : Matrix (Fin 4 → Fin d) (Fin 4 → Fin d) ℂ :=
  ((4 * (d : ℂ)) / ((d : ℂ) - 2)) •
    (projWW d * pairOp (1 - maxEntProj d) (maxEntProj d) * projWW d)

/-- Lemma 17: `ℙ = P_∧⊗P_∧ − Q − Ψ` (with the corrected `Q`). -/
noncomputable def pProj (d : ℕ) : Matrix (Fin 4 → Fin d) (Fin 4 → Fin d) ℂ :=
  projWW d - qProj d - psiProj d

/-- `|ψ_ij⟩ = (|ij⟩ − |ji⟩)/√2` as a function of the pair `(a, b)`. -/
noncomputable def psiPair {d : ℕ} (i j a b : Fin d) : ℂ :=
  ((if a = i ∧ b = j then 1 else 0) - (if a = j ∧ b = i then 1 else 0)) / (Real.sqrt 2 : ℂ)

/-- `|Ψ⟩ = C(d,2)^{-1/2} Σ_{i<j} |ψ_ij⟩_{AB} |ψ_ij⟩_{A'B'}`. -/
noncomputable def psiVec (d : ℕ) : (Fin 4 → Fin d) → ℂ :=
  fun x => (Real.sqrt (Nat.choose d 2) : ℂ)⁻¹ *
    ∑ i : Fin d, ∑ j : Fin d, if i < j then psiPair i j (x 0) (x 1) * psiPair i j (x 2) (x 3) else 0

/-- The Young diagram `(2, 1^{d−2})` (`d` boxes; the adjoint representation of `SU(d)`). -/
def shapeAdjoint (d : ℕ) : List ℕ := 2 :: List.replicate (d - 2) 1

/-- The Young diagram `(2, 2, 1^{d−4})` (`d` boxes). -/
def shapeTwoTwo (d : ℕ) : List ℕ := 2 :: 2 :: List.replicate (d - 4) 1

end AntisymEnt


