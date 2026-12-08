-- Prove2me | Definitions.hex_f2.hex_71.Def_ChanTomoPT_SchurWeyl
-- name    : ChanTomoPT_SchurWeyl
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:38:49.182294+00:00
-- url     : https://prove2.me/theorems/f271780c-c649-564c-963e-9e597e854fed
-- title:
--   Young diagrams, standard tableaux, Young's orthogonal form and Schur–Weyl bases (Section 2.4, Eq. (8))
-- statement:
--   A Young diagram with $n$ boxes is a partition of $n$; $\mathrm{SYT}(\lambda)$ is the set of standard Young tableaux of shape $\lambda$, indexing Young's orthogonal basis of $P_\lambda$. Young's orthogonal form: the adjacent transposition $s_k$ acts by $s_kv_t=\rho^{-1}v_t+\sqrt{1-\rho^{-2}}\,v_{s_kt}$ with $\rho$ the axial distance. $p(\pi)$ permutes tensor factors (Eq. (7)). A **Schur–Weyl basis** of $(\mathbb C^X)^{\otimes n}$ is a unitary change of basis to $\bigoplus_\lambda P_\lambda\otimes Q_\lambda$ (Eq. (8)) intertwining $p(s_k)$ with Young's orthogonal form on each $P_\lambda$; the basis of each $Q_\lambda$ is arbitrary. `swCoeff2`, `swOp2`, `swBlock` give coordinates of vectors and operators of $(\mathbb C^{X_1})^{\otimes n}\otimes(\mathbb C^{X_2})^{\otimes n}$ in a product of two such bases, and $\operatorname{tr}_{Q_2,\lambda}(\langle\!\langle I_{P_\lambda}|M|I_{P_\lambda}\rangle\!\rangle)$.
-- source:
--   K. Chen, F. Girardi, A. Oufkir, N. Yu, Z. Zhang, Quantum channel tomography: optimal bounds and a Heisenberg-to-classical phase transition, arXiv:2604.17369v2, Section 2.4, Eqs. (7)-(8), p. 18; p. 23

import Mathlib

open Matrix

namespace ChanTomoPT

/-!
# Schur–Weyl duality in Young's orthogonal basis (Section 2.4, Eq. (8))

Chen, Girardi, Oufkir, Yu, Zhang, arXiv:2604.17369v2, §2.4, Eqs. (7)–(8), p. 18, and the Young
orthogonal (Young–Yamanouchi) basis of §3.2, p. 23 ([CSST10]).

`(ℂ^X)^{⊗n}` has basis `x : Fin n → X`. The symmetric group acts by permuting tensor factors,
`p(π)|ψ_1⟩⋯|ψ_n⟩ = |ψ_{π⁻¹(1)}⟩⋯|ψ_{π⁻¹(n)}⟩` (Eq. (7)), and Schur–Weyl duality (Eq. (8)) gives
`(ℂ^X)^{⊗n} ≅ ⊕_{λ ⊢_d n} P_λ ⊗ Q^d_λ`, `d = |X|`, with `P_λ` the irreducible representation of
`S_n` labelled by the Young diagram `λ` and `Q^d_λ` the irreducible representation of `U_d`.

**Encoding.** A Young diagram with `n` boxes is a partition `λ : Nat.Partition n` (its parts are
the row lengths); the box `(i, j)` (row `i`, column `j`, 0-based) lies in `λ` iff
`i < #{parts of λ larger than j}` (the length of column `j`). A standard Young tableau of shape `λ`
is the map `t : Fin n → Fin n × Fin n` sending the entry `k + 1` to its box; Young's orthogonal
basis of `P_λ` is indexed by these tableaux. A Schur–Weyl basis (`SWBasis`) is a unitary change of
basis from `(ℂ^X)^{⊗n}` to `⊕_λ P_λ ⊗ Q_λ`, where `P_λ` carries Young's orthogonal form; the
multiplicity space `Q_λ` (an orthonormal basis of `Q^d_λ`) is the set of indices `q` with label
`λ`. Since the adjacent transpositions generate `S_n`, equivariance for them is equivariance for
all of `S_n`.
-/

/-- The box `c = (row, column)` (0-based) lies in the Young diagram of `λ`: the column
`c.2` of `λ` has more than `c.1` boxes. -/
def InDiagram {n : ℕ} (p : Nat.Partition n) (c : Fin n × Fin n) : Prop :=
  (c.1 : ℕ) < (p.parts.filter fun x => (c.2 : ℕ) < x).card

instance {n : ℕ} (p : Nat.Partition n) : DecidablePred (InDiagram p) := fun c => by
  unfold InDiagram; infer_instance

/-- `t` is a standard Young tableau of shape `λ`: `t k` is the box of the entry `k + 1`; the
boxes are distinct boxes of `λ` (hence, as `λ` has `n` boxes, all of them), and the entries
increase along every row and every column. -/
def IsSYT {n : ℕ} (p : Nat.Partition n) (t : Fin n → Fin n × Fin n) : Prop :=
  Function.Injective t ∧ (∀ k, InDiagram p (t k)) ∧
    (∀ k l, (t k).1 = (t l).1 → (t k).2 < (t l).2 → k < l) ∧
    (∀ k l, (t k).2 = (t l).2 → (t k).1 < (t l).1 → k < l)

instance {n : ℕ} (p : Nat.Partition n) : DecidablePred (IsSYT p) := fun t => by
  unfold IsSYT; infer_instance

/-- The standard Young tableaux of shape `λ`: the index set of Young's orthogonal basis of
`P_λ`, so `dim P_λ = #SYT(λ)`. -/
def SYT {n : ℕ} (p : Nat.Partition n) : Type := {t : Fin n → Fin n × Fin n // IsSYT p t}

instance {n : ℕ} (p : Nat.Partition n) : Fintype (SYT p) := by unfold SYT; infer_instance
instance {n : ℕ} (p : Nat.Partition n) : DecidableEq (SYT p) := by unfold SYT; infer_instance

/-- The content `c(k) = column − row` of the box of entry `k + 1` in the tableau `t`. -/
def content {n : ℕ} (t : Fin n → Fin n × Fin n) (k : Fin n) : ℤ :=
  ((t k).2 : ℤ) - ((t k).1 : ℤ)

/-- **Young's orthogonal form** of the adjacent transposition `s_k = (k+1, k+2)` (1-based entries;
`k` 0-based, `k + 1 < n`) ([CSST10]): with the axial distance `ρ = c(k+1) − c(k)` of the tableau
`t`, `s_k v_t = ρ⁻¹ v_t + √(1 − ρ⁻²) v_{s_k t}`, where `s_k t` exchanges the entries `k+1`, `k+2`.
This is the matrix entry at row `t'`, column `t`; all entries are real. -/
noncomputable def youngGen {n : ℕ} (k : ℕ) (hk : k + 1 < n) (t' t : Fin n → Fin n × Fin n) : ℂ :=
  let ρ : ℝ := (content t ⟨k + 1, hk⟩ - content t ⟨k, by omega⟩ : ℤ)
  if t' = t then ((ρ⁻¹ : ℝ) : ℂ)
  else if t' = t ∘ Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩ then (Real.sqrt (1 - (ρ⁻¹) ^ 2) : ℂ)
  else 0

/-- The permutation action `p(π)` on `(ℂ^X)^{⊗n}` (Eq. (7)): `p(π) e_x = e_{x ∘ π⁻¹}`. -/
def permOp (X : Type) [DecidableEq X] {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Matrix (Fin n → X) (Fin n → X) ℂ :=
  Matrix.of fun y x => if y = x ∘ π.symm then 1 else 0

/-- A **Schur–Weyl basis** of `(ℂ^X)^{⊗n}` in Young's orthogonal basis (Eq. (8), p. 18; p. 23):
an orthonormal basis `{W e_{(q, t)}}` indexed by a multiplicity index `q ∈ Q` with label
`lab q ⊢ n` and a standard Young tableau `t` of shape `lab q`, such that `S_n` acts on the span of
`{W e_{(q, t)}}_t` by Young's orthogonal form of `lab q` (and trivially on `q`).

So `(ℂ^X)^{⊗n} = ⊕_λ P_λ ⊗ Q_λ` with `P_λ = span{e_t : t ∈ SYT(λ)}` and
`Q_λ = span{e_q : lab q = λ}`; by Schur–Weyl duality `Q_λ` carries the irreducible representation
`Q^d_λ` of `U_d` and is nonzero exactly when `λ` has at most `d = |X|` rows.

**Formalization Note.** `W` is unitary (`W†W = I`, `WW† = I`). Equivariance is imposed for the
adjacent transpositions, which generate `S_n`. The basis of each `Q_λ` is arbitrary (any
orthonormal basis), so every statement quantified over `SWBasis` holds for every choice. -/
structure SWBasis (X : Type) [Fintype X] [DecidableEq X] (n : ℕ) where
  /-- the multiplicity index set (a basis of `⊕_λ Q_λ`) -/
  Q : Type
  [instFintypeQ : Fintype Q]
  [instDecEqQ : DecidableEq Q]
  /-- the Young diagram labelling the isotypic component of `q` -/
  lab : Q → Nat.Partition n
  /-- the change of basis: column `(q, t)` is the basis vector `|t⟩ ⊗ |q⟩ ∈ P_{lab q} ⊗ Q_{lab q}` -/
  W : Matrix (Fin n → X) ((q : Q) × SYT (lab q)) ℂ
  isometry : Wᴴ * W = 1
  complete : W * Wᴴ = 1
  equivariant : ∀ (k : ℕ) (hk : k + 1 < n),
    permOp X (Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩) * W =
      W * Matrix.of fun c' c => if c'.1 = c.1 then youngGen k hk c'.2.1 c.2.1 else 0

attribute [instance] SWBasis.instFintypeQ SWBasis.instDecEqQ

/-- The coefficients `⟨(c₁, c₂)| (W₁ ⊗ W₂)† |v⟩` of a vector `v` on `(ℂ^{X₁})^{⊗n} ⊗ (ℂ^{X₂})^{⊗n}`
in the product of two Schur–Weyl bases. -/
def swCoeff2 {X₁ X₂ : Type} [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂] {n : ℕ}
    (S₁ : SWBasis X₁ n) (S₂ : SWBasis X₂ n) (v : (Fin n → X₁) × (Fin n → X₂) → ℂ)
    (c₁ : (q : S₁.Q) × SYT (S₁.lab q)) (c₂ : (q : S₂.Q) × SYT (S₂.lab q)) : ℂ :=
  ∑ x₁, ∑ x₂, star (S₁.W x₁ c₁) * star (S₂.W x₂ c₂) * v (x₁, x₂)

/-- The operator `(W₁ ⊗ W₂)† M (W₁ ⊗ W₂)`: an operator `M` on
`(ℂ^{X₁})^{⊗n} ⊗ (ℂ^{X₂})^{⊗n}` written in the product of two Schur–Weyl bases. -/
def swOp2 {X₁ X₂ : Type} [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂] {n : ℕ}
    (S₁ : SWBasis X₁ n) (S₂ : SWBasis X₂ n)
    (M : Matrix ((Fin n → X₁) × (Fin n → X₂)) ((Fin n → X₁) × (Fin n → X₂)) ℂ) :
    Matrix (((q : S₁.Q) × SYT (S₁.lab q)) × ((q : S₂.Q) × SYT (S₂.lab q)))
      (((q : S₁.Q) × SYT (S₁.lab q)) × ((q : S₂.Q) × SYT (S₂.lab q))) ℂ :=
  (Matrix.kroneckerMap (· * ·) S₁.W S₂.W)ᴴ * M * Matrix.kroneckerMap (· * ·) S₁.W S₂.W

/-- `tr_{Q₂,λ}(⟨⟨I_{P_λ}| M |I_{P_λ}⟩⟩)`, for `λ = lab q₁ = lab q₁'`, as an operator on
`Q₁,λ` (entries `(q₁, q₁')`; `0` when the labels differ), where `|I_{P_λ}⟩⟩ = ∑_t |t⟩|t⟩` is the
unnormalized maximally entangled vector of `P_{1,λ} ⊗ P_{2,λ}` in Young's orthogonal basis and
`M` is an operator on `(ℂ^{X₁})^{⊗n} ⊗ (ℂ^{X₂})^{⊗n}` (Eq. (10), p. 23; Lemma 3.9, p. 23). Two
tableaux of the two factors are "the same basis vector" when they are equal as maps. -/
def swBlock {X₁ X₂ : Type} [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂] {n : ℕ}
    (S₁ : SWBasis X₁ n) (S₂ : SWBasis X₂ n)
    (M : Matrix ((Fin n → X₁) × (Fin n → X₂)) ((Fin n → X₁) × (Fin n → X₂)) ℂ) :
    Matrix S₁.Q S₁.Q ℂ :=
  Matrix.of fun q₁ q₁' =>
    if S₁.lab q₁ = S₁.lab q₁' then
      ∑ q₂, if S₂.lab q₂ = S₁.lab q₁ then
        ∑ u : SYT (S₁.lab q₁), ∑ w : SYT (S₂.lab q₂), ∑ u' : SYT (S₁.lab q₁'),
          ∑ w' : SYT (S₂.lab q₂),
            if u.1 = w.1 ∧ u'.1 = w'.1 then swOp2 S₁ S₂ M (⟨q₁, u⟩, ⟨q₂, w⟩) (⟨q₁', u'⟩, ⟨q₂, w'⟩)
            else 0
      else 0
    else 0

/-- `dim Q_λ` in the basis `S`: the number of multiplicity indices with label `λ`. -/
def SWBasis.dimQ {X : Type} [Fintype X] [DecidableEq X] {n : ℕ} (S : SWBasis X n)
    (p : Nat.Partition n) : ℕ :=
  (Finset.univ.filter fun q => S.lab q = p).card

end ChanTomoPT


