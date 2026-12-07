-- Prove2me | Definitions.hex_e3.hex_6b.Def_FoxmanQFT_Section6
-- name    : FoxmanQFT_Section6
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:20:11.382603+00:00
-- url     : https://prove2.me/theorems/e36b5bec-ba50-5674-a4a8-7cc28a246980
-- title:
--   Operators of the separation-of-variables algorithm: $\mathcal E(A,C)$, controlled irreps, $\tilde F$, $\tilde H_1,\tilde H_2$
-- statement:
--   The Fourier register of the level-$t$ algebra of a chain has the basis states $|\sigma,P,Q\rangle$, $P,Q$ Bratteli paths to $\sigma$; it is stored by the bit strings of $P$ and $Q$ (p. 36). On it:
--
--   1. the **embedding map** of Definition 6.3, $\mathcal E(A,C)|\sigma,P,Q\rangle=\sum_{\rho:\sigma\in\mathrm{Res}(\rho)}\frac{\|E^\rho_{P\circ\rho,Q\circ\rho}\|_2}{\|E^\sigma_{PQ}\|_2}|\rho,P\circ\rho,Q\circ\rho\rangle$ (between any two levels $t\le t'$);
--   2. left and right multiplication by a permutation diagram on the scaled diagram basis, and the **controlled-$\rho(w)$ gates** on the row and the column register (Lemma 6.6);
--   3. the maps $\tilde F|\varnothing,P,Q\rangle=|\varnothing,P\circ\square\circ\varnothing,Q\circ\square\circ\varnothing\rangle$ of (6.53), (6.55) and $\tilde F_1,\dots,\tilde F_4$ of (6.60)–(6.63), which are $0$ on the states with $\sigma\ne\varnothing$;
--   4. the operators $\tilde H_1$, $\tilde H_2$ of Algorithm 2 (p. 73): $\tilde H_1|\rho,P,Q\rangle=\sum_{R\sim_{2n-2}P}\alpha_R|\tau,R\circ\tau,Q\circ\tau\rangle$, $\tau=P(2n-3)$, with $\alpha_R=\sqrt{\tau(b_{n-1})_{R\circ\tau,R\circ\tau}}$ (Eq. (F.40)), and $\tilde H_2$ with rows and columns exchanged.
--
--   **Formalization Note** The amplitudes of $|\psi[P]\rangle$ are taken nonnegative, consistent with the sign convention for $\lambda(b_i)$.
-- source:
--   Foxman, Nehoran, Ding, Efficient Quantum Fourier Transforms For Semisimple Algebras, arXiv:2605.05337v2, pp. 36–49, 72–73

import Definitions.hex_7d.hex_46.Def_FoxmanQFT_PaperBasis

/-!
# Operators of the separation-of-variables algorithm

Foxman, Nehoran, Ding, *Efficient Quantum Fourier Transforms For Semisimple Algebras*,
arXiv:2605.05337v2, Section 6 and Appendix F (PDF pp. 36–52, 69–75).

All operators are matrices between Fourier registers: the register of the level-`t` algebra of a
chain has the basis states `|σ, P, Q⟩`, `P`, `Q` Bratteli paths of length `t` with the common
endpoint `σ` (the index type `(G.F t ht).Idx`). On a quantum computer `|σ, P, Q⟩` is stored by the
bit strings of `P` and `Q` (`fourierBits`), a basis element `a ∈ B(A)` by the bit string of its
diagram (`diagramBits`, public `SemisimpleQFT_Circuit`).
-/

set_option warn.classDefReducibility false

namespace FoxmanQFT

open SemisimpleQFT
open scoped BigOperators ComplexConjugate

variable {n m : ℕ} {level : ℕ → Set (Diagram n)} {d : ℕ} {V : Type} [Finite V] {B : Bratteli V}

/-- The bit string of a Fourier basis state `|σ, P, Q⟩` of the level-`t` algebra: the bit strings
of the Bratteli paths `P` and `Q` (PDF p. 36), the labels of the path entries being written with
`encV`. -/
noncomputable def fourierBits (encV : V → List Bool) {t : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    (F : FourierData A (B.Vtx t) (B.Path t)) (p : F.Idx) : List Bool :=
  pathBits encV p.row ++ pathBits encV p.col

/-- Definition 6.3 (PDF p. 43): the embedding map `E(A, C)` from the Fourier register of the
level-`t` algebra `C` to that of the level-`t'` algebra `A` (`t ≤ t'`):
`E |σ, P, Q⟩ = Σ_{ρ : σ ∈ Res(ρ)} (‖E^ρ_{P∘ρ, Q∘ρ}‖₂ / ‖E^σ_{PQ}‖₂) |ρ, P∘ρ, Q∘ρ⟩`, where for
`t' > t + 1` the extensions `P∘ρ` run over all paths of length `t'` whose truncation to length `t`
is `P` (multiplicity-free branching: `m_{ρ,σ} = 1`). Each norm is taken in the scaled diagram basis
of its own algebra. -/
noncomputable def embedE (G : ChainGT m level d B) (t t' : ℕ) (ht : t ≤ t') (ht' : t' ≤ m) :
    Matrix (G.F t' ht').Idx (G.F t (ht.trans ht')).Idx ℂ :=
  Matrix.of fun p q =>
    if restrict p.row t ht = q.row ∧ restrict p.col t ht = q.col then
      (((diagBasis (level t') d).norm ((G.F t' ht').EI p) /
        (diagBasis (level t) d).norm ((G.F t (ht.trans ht')).EI q) : ℝ) : ℂ)
    else 0

/-- The element of the bigger algebra with the same coordinates as an element of the smaller one:
a coordinate vector on the scaled diagram basis of `level t` extended by zero to the diagrams of
`level t'` (`B(C) ⊆ B(A)`: a diagram of the smaller algebra has the same scaling in both). -/
noncomputable def extendCoords {t t' : ℕ} (v : level t → ℂ) : level t' → ℂ :=
  fun D => by
    classical
    exact if h : D.1 ∈ level t then v ⟨D.1, h⟩ else 0

/-- Left multiplication by an invertible diagram `g` (a permutation) on the scaled diagram basis:
`|a⟩ ↦ |g a⟩` (for a permutation diagram, `g D` is a diagram with the same number of blocks, so the
scaled basis element of `D` goes to that of `g D`). -/
noncomputable def leftPerm (S : Set (Diagram n)) (g : Diagram n) : Matrix S S ℂ :=
  Matrix.of fun D' D => by
    classical
    exact if comp g D.1 = D'.1 then 1 else 0

/-- Right multiplication by a permutation diagram `g`: `|a⟩ ↦ |a g⟩`. -/
noncomputable def rightPerm (S : Set (Diagram n)) (g : Diagram n) : Matrix S S ℂ :=
  Matrix.of fun D' D => by
    classical
    exact if comp D.1 g = D'.1 then 1 else 0

/-- Lemma 6.6 (PDF p. 46): the controlled-`ρ(w)` gate on the row register,
`|ρ, P, Q⟩ ↦ Σ_R ρ(w)_{RP} |ρ, R, Q⟩`, `M = ⊕_ρ ρ(w)` in the adapted basis. -/
noncomputable def ctrlRow {A : Type*} [Ring A] [Algebra ℂ A] {Λ J : Type*} [Fintype J]
    [DecidableEq J] (F : FourierData A Λ J) (M : Matrix J J ℂ) : Matrix F.Idx F.Idx ℂ :=
  Matrix.of fun p' p => if p'.col = p.col then M p'.row p.row else 0

/-- Lemma 6.6 (PDF p. 46): the controlled gate on the column register that turns `F̃T_A|a⟩` into
(approximately) `F̃T_A|a w⟩`: `|ρ, P, Q⟩ ↦ Σ_R ρ(w)_{QR} |ρ, P, R⟩` (for the swap generators in the
orthogonal form `ρ(w)_{QR} = (ρ(w)^†)_{RQ}`, PDF p. 46). -/
noncomputable def ctrlCol {A : Type*} [Ring A] [Algebra ℂ A] {Λ J : Type*} [Fintype J]
    [DecidableEq J] (F : FourierData A Λ J) (M : Matrix J J ℂ) : Matrix F.Idx F.Idx ℂ :=
  Matrix.of fun p' p => if p'.row = p.row then M p.col p'.col else 0

/-- The vector `Σ_D c_D M|D⟩` for a matrix `M` whose columns are indexed by the scaled diagram
basis and coefficients `c` on a family `f` of basis elements. -/
noncomputable def combo {κ S' : Type*} [Fintype S'] {S : Type*} (M : Matrix κ S ℂ) (c : S' → ℂ)
    (f : S' → S) : κ → ℂ :=
  fun p => ∑ D : S', c D * M p (f D)

/-- Lemmas 6.7, 6.8 (PDF p. 46, Eqs. (6.53), (6.55)): the map
`F̃ |∅, P, Q⟩ = |∅, P∘□∘∅, Q∘□∘∅⟩` from the level-`t` register to the level-`t'` register
(`t' = t + 2`), `sz` giving the number of boxes of a label (`∅` resp. `(∅, ∅)` is the label with
`0` boxes; the intermediate label is then forced). It is `0` on the states with `σ ≠ ∅`. -/
noncomputable def extendEmpty {A A' : Type*} [Ring A] [Algebra ℂ A] [Ring A'] [Algebra ℂ A']
    {t t' : ℕ} (FA : FourierData A' (B.Vtx t') (B.Path t')) (FB : FourierData A (B.Vtx t) (B.Path t))
    (sz : V → ℕ) (ht : t ≤ t') : Matrix FA.Idx FB.Idx ℂ :=
  Matrix.of fun p q => by
    classical
    exact if sz q.row.last = 0 ∧ sz p.row.last = 0 ∧ restrict p.row t ht = q.row ∧
        restrict p.col t ht = q.col then 1 else 0

/-- Lemma 6.9 (PDF pp. 46–47, Eqs. (6.60)–(6.63)): the map
`F̃ |∅, P, Q⟩ = |∅, P_{≤k}∘α_1∘…∘α_4, Q_{≤k}∘β_1∘…∘β_4⟩` from the register of `P_{n-1}(d)` (paths
of length `t = k + 2`) to that of `P_n(d)` (paths of length `t' = k + 4`), where the appended labels
are given by their numbers of boxes, `rowSz j` resp. `colSz j` at level `k + j` (`0` for `∅`, `1`
for `□`). It is `0` on the states with `σ ≠ ∅`. -/
noncomputable def extendPattern {A A' : Type*} [Ring A] [Algebra ℂ A] [Ring A'] [Algebra ℂ A']
    {t t' : ℕ} (FA : FourierData A' (B.Vtx t') (B.Path t')) (FB : FourierData A (B.Vtx t) (B.Path t))
    (sz : V → ℕ) (k : ℕ) (hk : k ≤ t) (hk' : k ≤ t') (rowSz colSz : ℕ → ℕ) :
    Matrix FA.Idx FB.Idx ℂ :=
  Matrix.of fun p q => by
    classical
    exact if sz q.row.last = 0 ∧ restrict p.row k hk' = restrict q.row k hk ∧
        restrict p.col k hk' = restrict q.col k hk ∧
        (∀ j : ℕ, 1 ≤ j → k + j ≤ t' → sz (lv p.row (k + j)) = rowSz j) ∧
        (∀ j : ℕ, 1 ≤ j → k + j ≤ t' → sz (lv p.col (k + j)) = colSz j) then 1 else 0

/-- Algorithm 2 (PDF p. 73): the operator `H̃_1` from the register of `P_{n-1}(d)` (paths of length
`t = 2n - 2`) to that of `P_{n-1/2}(d)` (paths of length `t + 1`), `b = b_{n-1}`:
`H̃_1 |ρ, P, Q⟩ = Σ_{R ∼_{2n-2} P} α_R |τ, R∘τ, Q∘τ⟩`, `τ = P(2n-3)`, where
`|ψ[P]⟩ = Σ_R α_R |R∘τ⟩` is the normalized `+1` eigenvector of `τ(b_{n-1})` supported on the
class of `P∘τ` (Lemma D.6), taken with the nonnegative amplitudes `α_R = √(τ(b_{n-1})_{R∘τ,R∘τ})`
(Eq. (F.40)). The matrix `bMat` is `⊕_τ τ(b_{n-1})` in the adapted basis of `P_{n-1/2}(d)`. -/
noncomputable def algTwoH1 {A A' : Type*} [Ring A] [Algebra ℂ A] [Ring A'] [Algebra ℂ A']
    {t : ℕ} (FA : FourierData A' (B.Vtx (t + 1)) (B.Path (t + 1)))
    (FB : FourierData A (B.Vtx t) (B.Path t)) (bMat : Matrix (B.Path (t + 1)) (B.Path (t + 1)) ℂ) :
    Matrix FA.Idx FB.Idx ℂ :=
  Matrix.of fun p q => by
    classical
    exact if restrict p.row (t - 1) (by omega) = restrict q.row (t - 1) (by omega) ∧
        p.row.last = lv q.row (t - 1) ∧ restrict p.col t (by omega) = q.col then
      ((Real.sqrt (bMat p.row p.row).re : ℝ) : ℂ) else 0

/-- The operator `H̃_2` (PDF p. 72: "the same up to exchanging the role of the row and column
registers"): `H̃_2 |ρ, P, Q⟩ = Σ_{R ∼_{2n-2} Q} α_R |τ', P∘τ', R∘τ'⟩`, `τ' = Q(2n-3)`. -/
noncomputable def algTwoH2 {A A' : Type*} [Ring A] [Algebra ℂ A] [Ring A'] [Algebra ℂ A']
    {t : ℕ} (FA : FourierData A' (B.Vtx (t + 1)) (B.Path (t + 1)))
    (FB : FourierData A (B.Vtx t) (B.Path t)) (bMat : Matrix (B.Path (t + 1)) (B.Path (t + 1)) ℂ) :
    Matrix FA.Idx FB.Idx ℂ :=
  Matrix.of fun p q => by
    classical
    exact if restrict p.col (t - 1) (by omega) = restrict q.col (t - 1) (by omega) ∧
        p.col.last = lv q.col (t - 1) ∧ restrict p.row t (by omega) = q.row then
      ((Real.sqrt (bMat p.col p.col).re : ℝ) : ℂ) else 0

end FoxmanQFT


