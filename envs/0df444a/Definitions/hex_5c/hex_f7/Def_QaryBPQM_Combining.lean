-- Prove2me | Definitions.hex_5c.hex_f7.Def_QaryBPQM_Combining
-- name    : QaryBPQM_Combining
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:32:02.695047+00:00
-- url     : https://prove2.me/theorems/5cf7dad8-9b3a-532b-b0a3-c3aeacd04d83
-- title:
--   Check-node and bit-node combining, heralded mixtures, and the eigen-list update rules
-- statement:
--   For $q$-ary CQ channels $W_1,W_2$ (Definitions 10–11):
--
--   1. **check-node combining** $[W_1\boxplus W_2](l)=\frac1q\sum_{u\in[q]}W_1(u)\otimes W_2(u-l)$;
--   2. **bit-node combining** $[W_1\circledast W_2](l)=W_1(l)\otimes W_2(l)$.
--
--   A **heralded mixture of symmetric $q$-ary PSCs** (Definition 24) has outputs
--   $$W_H(j)=\sum_{x\in X}p_x\,W_x(j)\otimes|x\rangle\langle x| ,$$
--   where $X$ is finite, $p$ is a probability distribution on $X$, $\{|x\rangle\}$ is an orthonormal basis of the herald register and each $W_x:j\mapsto|\psi^x_j\rangle\langle\psi^x_j|$ is a symmetric $q$-ary PSC.
--
--   For lists $\lambda^{(1)},\lambda^{(2)}$ the eigen-list update rules of Lemmas 12–13 are
--   $$p^{\boxplus}_m=\frac1{q^2}\sum_{j}\lambda^{(1)}_{m+j}\lambda^{(2)}_{-j},\qquad \lambda^{(\boxplus,m)}_j=\frac{\lambda^{(1)}_{m+j}\lambda^{(2)}_{-j}}{q\,p^{\boxplus}_m},\qquad \lambda^{\circledast}_j=\frac1q\sum_k\lambda^{(1)}_k\lambda^{(2)}_{j-k}.$$
--
--   These are the operations BPQM performs at the check and bit nodes of a factor graph.
--
--   **Formalization Note** Tensor products are Kronecker products on $\mathbb C^{\iota_1\times\iota_2}$. All components of a heralded mixture share one output space, as the sum in Definition 24 requires; the herald projector $|x\rangle\langle x|$ is the standard matrix unit. $\lambda^{(\boxplus,m)}$ is only meaningful when $p^\boxplus_m>0$ (Lean returns $0$ when it is $0$).
-- source:
--   A. Mandal, H. D. Pfister, Belief Propagation with Quantum Messages for Symmetric Q-ary Pure-State Channels, arXiv:2601.21330v1, Definitions 10–11 and Lemmas 12–13 (PDF p. 3), Definition 24 (PDF p. 18)

import Mathlib
import Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic

/-!
# Check-node and bit-node channel combining, heralded mixtures, eigen-list update rules

Mandal, Pfister, arXiv:2601.21330v1, Definitions 10–11 (PDF p. 3), Lemmas 12–13 (PDF p. 3),
Definition 24 (PDF p. 18).
-/

noncomputable section

namespace QaryBPQM

open Finset
open scoped Kronecker

/-- **Check-node combining** (Definition 10, PDF p. 3):
`[W₁ ⊞ W₂](l) = (1/q) Σ_{u ∈ [q]} W₁(u) ⊗ W₂(u − l)` for every `l ∈ [q]`. Defined by the same
formula for any two q-ary CQ channels (the paper applies it to heralded mixtures in Lemma 25). The
tensor product is the Kronecker product on `ℂ^{ι₁} ⊗ ℂ^{ι₂} = ℂ^{ι₁ × ι₂}`. -/
def checkComb {q : ℕ} [NeZero q] {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂]
    (W₁ : ZMod q → Matrix ι₁ ι₁ ℂ) (W₂ : ZMod q → Matrix ι₂ ι₂ ℂ) :
    ZMod q → Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ :=
  fun l => (1 / (q : ℂ)) • ∑ u : ZMod q, W₁ u ⊗ₖ W₂ (u - l)

/-- **Bit-node combining** (Definition 11, PDF p. 3): `[W₁ ⊛ W₂](l) = W₁(l) ⊗ W₂(l)`. -/
def bitComb {q : ℕ} {ι₁ ι₂ : Type}
    (W₁ : ZMod q → Matrix ι₁ ι₁ ℂ) (W₂ : ZMod q → Matrix ι₂ ι₂ ℂ) :
    ZMod q → Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ :=
  fun l => W₁ l ⊗ₖ W₂ l

/-- The output of a **heralded mixture of pure-state channels** (Definition 24, PDF p. 18):
`W_H(j) = Σ_{x ∈ X} p_x W_x(j) ⊗ |x⟩⟨x|` with `W_x(j) = |ψ^x_j⟩⟨ψ^x_j|` and `{|x⟩}` the
orthonormal (standard) basis of the herald register `ℂ^X`. All components share the output space
`ℂ^κ`, as the sum in the definition requires. -/
def heraldOut {q : ℕ} {κ X : Type} [Fintype X] [DecidableEq X] (p : X → ℝ)
    (ψ : X → ZMod q → EuclideanSpace ℂ κ) : ZMod q → Matrix (κ × X) (κ × X) ℂ :=
  fun j => ∑ x : X, ((p x : ℝ) : ℂ) • (pureDM (ψ x j) ⊗ₖ Matrix.single x x (1 : ℂ))

/-- `W_H` is a **heralded mixture of symmetric q-ary PSCs** (Definition 24, PDF p. 18): `p` is a
probability distribution on the finite alphabet `X` and every component `W_x : j ↦ |ψ^x_j⟩⟨ψ^x_j|`
is a symmetric q-ary PSC. -/
def IsHeraldedSymMix {q : ℕ} {κ X : Type} [Fintype κ] [Fintype X] (p : X → ℝ)
    (ψ : X → ZMod q → EuclideanSpace ℂ κ) : Prop :=
  IsProbVec p ∧ ∀ x, IsSymPSC (ψ x)

/-- The check-node mixture weights of Lemma 12 (PDF p. 3):
`p^⊞_m = (1/q²) Σ_{j ∈ [q]} λ^{(1)}_{m+j} λ^{(2)}_{−j}`. -/
def checkWeight {q : ℕ} [NeZero q] (lam₁ lam₂ : ZMod q → ℝ) (m : ZMod q) : ℝ :=
  (1 / (q : ℝ) ^ 2) * ∑ j : ZMod q, lam₁ (m + j) * lam₂ (-j)

/-- The check-node component eigen lists of Lemma 12 (PDF p. 3):
`λ^{(⊞,m)}_j = λ^{(1)}_{m+j} λ^{(2)}_{−j} / (q p^⊞_m)` (meaningful when `p^⊞_m > 0`). -/
def checkEigen {q : ℕ} [NeZero q] (lam₁ lam₂ : ZMod q → ℝ) (m j : ZMod q) : ℝ :=
  lam₁ (m + j) * lam₂ (-j) / ((q : ℝ) * checkWeight lam₁ lam₂ m)

/-- The bit-node eigen list of Lemma 13 (PDF p. 3):
`λ^⊛_j = (1/q) Σ_{k ∈ [q]} λ^{(1)}_k λ^{(2)}_{j−k}`. -/
def bitEigen {q : ℕ} [NeZero q] (lam₁ lam₂ : ZMod q → ℝ) (j : ZMod q) : ℝ :=
  (1 / (q : ℝ)) * ∑ k : ZMod q, lam₁ k * lam₂ (j - k)

end QaryBPQM


