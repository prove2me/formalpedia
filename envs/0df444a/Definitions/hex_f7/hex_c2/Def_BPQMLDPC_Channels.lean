-- Prove2me | Definitions.hex_f7.hex_c2.Def_BPQMLDPC_Channels
-- name    : BPQMLDPC_Channels
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:16:56.964362+00:00
-- url     : https://prove2.me/theorems/f7c2f01a-f337-5e82-8bf0-46e11b73e7a6
-- title:
--   Multiplication nodes, shift unitaries, the canonical PGM, optimal discrimination and the heralded-mixture class $M_q$
-- statement:
--   The input alphabet $[q]$ is $\mathbb F_q=\mathbb Z_q$ and a CQ channel is a map $W$ from $[q]$ to density matrices on a finite-dimensional space $\mathbb C^\iota$.
--
--   1. **Multiplication node** (Definition 13): $W^{(a)}(l)=W(a^{-1}l)$, and for a PSC with states $\psi_u$ the multiplied states are $\psi^{(a)}_l=\psi_{a^{-1}l}$; the eigen-list permutation is $\lambda^{(a)}_m=\lambda_{am}$.
--   2. **Shift unitary** (Eq. (3)): $U_d=\sum_j\omega^{-dj}|v_j\rangle\langle v_j|$. **Multiplication unitary** (Eq. (7)): $U_{\times a}|v_j\rangle=|v_{a^{-1}j}\rangle$.
--   3. **Canonical PGM** (Eq. (8)): $\Pi_j=|\Gamma_j\rangle\langle\Gamma_j|$ with $|\Gamma_j\rangle=q^{-1/2}\sum_m\omega^{-jm}|v_m\rangle$; on $\mathbb C^q\otimes\mathbb C^X$ the measurement $\{\Pi_j\otimes I\}$.
--   4. A **POVM** with outcomes $[q]$; its uniform-prior success probability $\frac1q\sum_j\operatorname{Tr}[N_jW(j)]$; the **optimal success probability** (supremum over all POVMs, a maximum over a compact set) and the **optimal error** $P_{\rm err}(W)=1-$ optimal success. This is the paper's $P_{\rm err}$ for heralded mixtures and tree channels (Lemma 18).
--   5. **Isometric equivalence** (Definition 2): $W'(j)=VW(j)V^\dagger$ for a map $V$ that is an isometry on the support of the outputs of $W$.
--   6. The **heralded-mixture class** $M_q$ (Definition 17): channels isometrically equivalent to $W_H(j)=\sum_{x\in X}p_xW_x(j)\otimes|x\rangle\langle x|$ with $X$ finite, $p$ a probability vector and each $W_x$ a symmetric $q$-ary PSC. Its **canonical form** uses the canonical states of Eq. (2) for eigen lists $\lambda_x$.
--   7. The measurement $\{V(\Pi_j\otimes I)V^\dagger\}$ transported through $V$, completed to a POVM by adding $I-VV^\dagger$ to one outcome.
--   8. **Exact BPQM on a tree** (Theorem 19): the channels generated from leaf channels in $M_q$ by check-node $W_1\boxplus W_2$, bit-node $W_1\circledast W_2$ and multiplication nodes $W^{(a)}$, $a\neq0$, composed finitely many times on disjoint registers.
--   9. **$d$-fold nodes** (Lemma 25): $[W_1\circledast\cdots\circledast W_d](l)=\bigotimes_iW_i(l)$ and $W_1\boxplus(W_2\boxplus(\cdots\boxplus W_d))$.
--
--   **Formalization Note** The isometry of Definition 2 is a partial isometry $V$ ($VV^\dagger V=V$) with $V^\dagger VW(j)=W(j)$, so it is isometric on the support of the outputs; this allows the target space to be smaller than the ambient one, as Definition 2 does when it is read on the output support. The $d$-fold check node is folded from the right as in the proof of Lemma 25; its registers are relabelled as $\bigotimes_i\mathbb C^{\kappa_i}$. The inverse $a^{-1}$ is the field inverse in `ZMod q` (the theorems assume $q$ prime).
-- source:
--   A. Mandal, C. Piveteau, J. M. Renes, H. D. Pfister, Quantum Message Passing Convergence and Vanishing Block-Error Probability for Random LDPC Codes, arXiv:2609.05857v2, Definitions 2, 13, 17, Eqs. (3), (7), (8), pp. 6, 9, 11-12; Lemmas 18, 25, pp. 12, 23

import Mathlib
import Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic
import Definitions.hex_d9.hex_f9.Def_QaryBPQM_Measures
import Definitions.hex_5c.hex_f7.Def_QaryBPQM_Combining
import Definitions.hex_cd.hex_bf.Def_QaryBPQM_Unitaries

/-!
# Multiplication nodes, shift unitaries, the canonical PGM, optimal discrimination, heralded mixtures

Mandal, Piveteau, Renes, Pfister, *Quantum Message Passing Convergence and Vanishing Block-Error
Probability for Random LDPC Codes*, arXiv:2609.05857v2, Section 2 (Definition 2, Eqs. (2)–(4),
PDF pp. 5–7), Section 3 (Definition 13, PDF p. 9; Eq. (7), PDF p. 11; Definition 17 and Eq. (8),
PDF p. 12; Lemmas 18, 25, PDF pp. 12, 23).

The input alphabet `[q]` is `ZMod q` (the paper takes `q` prime and identifies `[q]` with `𝔽_q`;
every theorem of the mission carries the primality hypothesis). A CQ channel with input `[q]` is
a map `W : ZMod q → Matrix ι ι ℂ` on a finite-dimensional output space `ℂ^ι`, as in the published
`QaryBPQM` definitions which this module reuses (`canonState`, `pureChan`, `chanFid`, `pgmErr`,
`checkComb`, `bitComb`, `heraldOut`, `IsHeraldedSymMix`).
-/

noncomputable section

namespace BPQMLDPC

open Finset QaryBPQM
open scoped Kronecker Matrix ComplexConjugate ComplexOrder

/-! ## Tensor products of finitely many operators -/

/-- The tensor product `⊗_{k ∈ K} M_k` of a finite family of square matrices, as a matrix on
`ℂ^{Π_k α_k} = ⊗_k ℂ^{α_k}`: its entry at `(x, y)` is `Π_k (M_k)_{x_k, y_k}`. -/
def piKron {K : Type} [Fintype K] {α : K → Type} (M : (k : K) → Matrix (α k) (α k) ℂ) :
    Matrix ((k : K) → α k) ((k : K) → α k) ℂ :=
  fun x y => ∏ k, M k (x k) (y k)

/-! ## Multiplication nodes (Definition 13, Lemma 16, Eq. (7)) -/

/-- The output states of the **multiplication channel** `W^{(a)}` of a pure-state channel
`W : u ↦ |ψ_u⟩⟨ψ_u|` (Definition 13, PDF p. 9): `ψ^{(a)}_l := ψ_{a⁻¹ l}`, the inverse taken in
`ZMod q` (a field inverse when `q` is prime and `a ≠ 0`). -/
def mulState {q : ℕ} {ι : Type} (ψ : ZMod q → EuclideanSpace ℂ ι) (a : ZMod q) :
    ZMod q → EuclideanSpace ℂ ι :=
  fun l => ψ (a⁻¹ * l)

/-- The **multiplication channel** `W^{(a)}(l) := W(a⁻¹ l)` (Definition 13, PDF p. 9), written for
an arbitrary CQ channel: for a heralded mixture `Σ_x p_x W_x(j) ⊗ |x⟩⟨x|` it is the mixture of the
multiplied components `W_x^{(a)}` ("applied to every PSC component", Lemma 24, PDF p. 23). -/
def mulChan {q : ℕ} {ι : Type} (W : ZMod q → Matrix ι ι ℂ) (a : ZMod q) :
    ZMod q → Matrix ι ι ℂ :=
  fun l => W (a⁻¹ * l)

/-- The eigen-list permutation of a multiplication node, `λ^{(a)}_m = λ_{am}` (Lemma 16, PDF p. 10). -/
def mulEig {q : ℕ} (a : ZMod q) (lam : ZMod q → ℝ) : ZMod q → ℝ :=
  fun m => lam (a * m)

/-- The **shift unitary** `U_d = Σ_{j ∈ [q]} ω^{−dj} |v_j⟩⟨v_j|` of Eq. (3) (PDF p. 6); it satisfies
`U_d |ψ_u⟩ = |ψ_{u+d}⟩` on the canonical states (Eq. (4)). -/
def shiftU (q : ℕ) [NeZero q] (d : ZMod q) : Matrix (ZMod q) (ZMod q) ℂ :=
  ∑ j : ZMod q, rou q (-(d * j)) • ketbra (fourierVec q j) (fourierVec q j)

/-- The **multiplication unitary** `U_{×a}` of Eq. (7) (PDF p. 11), the Fourier-basis permutation
`U_{×a} |v_j⟩ = |v_{a⁻¹ j}⟩`, i.e. `U_{×a} = Σ_j |v_{a⁻¹ j}⟩⟨v_j|`. -/
def Umul (q : ℕ) [NeZero q] (a : ZMod q) : Matrix (ZMod q) (ZMod q) ℂ :=
  ∑ j : ZMod q, ketbra (fourierVec q (a⁻¹ * j)) (fourierVec q j)

/-! ## The canonical PGM (Eq. (8)) and optimal discrimination -/

/-- The vector `|Γ_j⟩ = q^{−1/2} Σ_{m ∈ [q]} ω^{−jm} |v_m⟩` of Eq. (8) (PDF p. 12). -/
def gammaVec (q : ℕ) [NeZero q] (j : ZMod q) : EuclideanSpace ℂ (ZMod q) :=
  ∑ m : ZMod q, (rou q (-(j * m)) / ((Real.sqrt q : ℝ) : ℂ)) • fourierVec q m

/-- The projector `Π_j = |Γ_j⟩⟨Γ_j|` of the canonical pretty good measurement (Eq. (8), PDF p. 12). -/
def pgmProj (q : ℕ) [NeZero q] (j : ZMod q) : Matrix (ZMod q) (ZMod q) ℂ :=
  pureDM (gammaVec q j)

/-- A **POVM with outcomes `[q]`** on `ℂ^κ`: positive semidefinite operators summing to the
identity. -/
def IsPOVMq {q : ℕ} [NeZero q] {κ : Type} [Fintype κ] [DecidableEq κ]
    (N : ZMod q → Matrix κ κ ℂ) : Prop :=
  (∀ j, (N j).PosSemidef) ∧ ∑ j : ZMod q, N j = 1

/-- The **success probability** `(1/q) Σ_j Tr[N_j W(j)]` of the measurement `{N_j}` for the uniform
input distribution (real part stored; it is real for PSD operators). -/
def succProb {q : ℕ} [NeZero q] {κ : Type} [Fintype κ]
    (N : ZMod q → Matrix κ κ ℂ) (W : ZMod q → Matrix κ κ ℂ) : ℝ :=
  (1 / (q : ℝ)) * ∑ j : ZMod q, (N j * W j).trace.re

/-- The **optimal success probability** of minimum-error discrimination of the outputs of `W` with
uniform prior: the supremum of `succProb N W` over all POVMs `N` with outcomes `[q]` (PDF p. 7,
p. 12). The set is nonempty (`N_0 = I`, `N_j = 0` otherwise) and bounded above (POVM elements are
bounded), so the supremum is a maximum over the compact set of POVMs. -/
def optSucc {q : ℕ} [NeZero q] {κ : Type} [Fintype κ] [DecidableEq κ]
    (W : ZMod q → Matrix κ κ ℂ) : ℝ :=
  sSup (Set.range fun N : {N : ZMod q → Matrix κ κ ℂ // IsPOVMq N} => succProb N.1 W)

/-- The **optimal (minimum) symbol-error probability** `Perr(W) = 1 − optSucc W` for the uniform
prior (Lemma 18, PDF p. 12: the paper's `Perr` of a heralded mixture or a tree channel). For a
symmetric PSC the paper's `Perr` is the PGM error `QaryBPQM.pgmErr` (Lemma 9). -/
def optErr {q : ℕ} [NeZero q] {κ : Type} [Fintype κ] [DecidableEq κ]
    (W : ZMod q → Matrix κ κ ℂ) : ℝ :=
  1 - optSucc W

/-! ## Isometric equivalence and heralded mixtures (Definitions 2, 17) -/

/-- **Isometric equivalence** of CQ channels (Definition 2, PDF p. 6): `W'` is an isometric
realization of `W` when there is an isometry `V`, defined on the support of the outputs of `W`, with
`W'(j) = V W(j) V†` for every input `j`. The isometry is encoded as a partial isometry
`V : ℂ^ι → ℂ^{ι'}` (`V V† V = V`) that is isometric on the support of every `W(j)`
(`V† V W(j) = W(j)`), as in Definition 2 of the q-ary BPQM paper read on the output span
(`QaryBPQM.IsoEquivPSC`); for `V† V = I` this is an isometry of the whole space. -/
def IsIsoEquiv {q : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι']
    (W : ZMod q → Matrix ι ι ℂ) (W' : ZMod q → Matrix ι' ι' ℂ) : Prop :=
  ∃ V : Matrix ι' ι ℂ, V * Vᴴ * V = V ∧ (∀ j, Vᴴ * V * W j = W j) ∧ ∀ j, W' j = V * W j * Vᴴ

/-- The **heralded-mixture class `M_q`** (Definition 17, PDF p. 12): `W` is isometrically equivalent
to a channel `W_H(j) = Σ_{x ∈ X} p_x W_x(j) ⊗ |x⟩⟨x|` with `X` finite, `p` a probability
distribution and every `W_x : j ↦ |ψ^x_j⟩⟨ψ^x_j|` a symmetric q-ary PSC (`QaryBPQM.heraldOut`,
`QaryBPQM.IsHeraldedSymMix`). -/
def InMq {q : ℕ} {ι : Type} [Fintype ι] (W : ZMod q → Matrix ι ι ℂ) : Prop :=
  ∃ (κ X : Type) (_ : Fintype κ) (_ : DecidableEq κ) (_ : Fintype X) (_ : DecidableEq X)
    (p : X → ℝ) (ψ : X → ZMod q → EuclideanSpace ℂ κ),
    IsHeraldedSymMix p ψ ∧ IsIsoEquiv (heraldOut p ψ) W

/-- The **canonical form** of Definition 17 used in Lemma 18: the heralded mixture
`W_H(j) = Σ_x p_x |ψ^{λ_x}_j⟩⟨ψ^{λ_x}_j| ⊗ |x⟩⟨x|` whose components are the canonical states of
Eq. (2) for the eigen lists `λ_x`, on `ℂ^q ⊗ ℂ^X`. -/
def canonHerald {q : ℕ} [NeZero q] {X : Type} [Fintype X] [DecidableEq X] (p : X → ℝ)
    (lam : X → ZMod q → ℝ) : ZMod q → Matrix (ZMod q × X) (ZMod q × X) ℂ :=
  heraldOut p (fun x => canonState (lam x))

/-- The measurement `{Π_j ⊗ I}_{j ∈ [q]}` on `ℂ^q ⊗ ℂ^X` (Lemma 18, PDF p. 12). -/
def pgmHerald (q : ℕ) [NeZero q] (X : Type) [Fintype X] [DecidableEq X] (j : ZMod q) :
    Matrix (ZMod q × X) (ZMod q × X) ℂ :=
  pgmProj q j ⊗ₖ (1 : Matrix X X ℂ)

/-- The measurement `{V(Π_j ⊗ I)V†}` transported through an isometry `V` (Lemma 18, PDF p. 12),
completed to a POVM on the whole output space by adding `I − VV†` to the outcome `0`. Since
`(I − VV†) V = 0`, the completion does not change any success probability on the support of
`V W_H V†`. For a partial isometry `V`, `VV†` is a projection, so this is a POVM. -/
def pgmTransported {q : ℕ} [NeZero q] {X ι' : Type} [Fintype X] [DecidableEq X] [Fintype ι']
    [DecidableEq ι'] (V : Matrix ι' (ZMod q × X) ℂ) (j : ZMod q) : Matrix ι' ι' ℂ :=
  V * pgmHerald q X j * Vᴴ + if j = 0 then 1 - V * Vᴴ else 0

/-! ## Inductive BPQM trees of node updates (Theorem 19) -/

/-- The channels generated by **exact BPQM on a tree factor graph** (Theorem 19, PDF p. 13): leaf
messages are given channels in `M_q`, and every internal message is obtained from earlier messages
by a check-node update `W₁ ⊞ W₂` (Definition 11, `QaryBPQM.checkComb`), a bit-node update
`W₁ ⊛ W₂` (Definition 12, `QaryBPQM.bitComb`) or a multiplication node `W^{(a)}`, `a ≠ 0`
(Definition 13), composed finitely many times. The two inputs of a binary update act on disjoint
output registers (their tensor product), which is what makes the factor graph a tree. -/
inductive IsBPQMTree {q : ℕ} : {ι : Type} → [Fintype ι] → [DecidableEq ι] →
    (ZMod q → Matrix ι ι ℂ) → Prop
  | leaf {ι : Type} [Fintype ι] [DecidableEq ι] (W : ZMod q → Matrix ι ι ℂ) :
      InMq W → IsBPQMTree W
  | check [NeZero q] {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
      (W₁ : ZMod q → Matrix ι₁ ι₁ ℂ) (W₂ : ZMod q → Matrix ι₂ ι₂ ℂ) :
      IsBPQMTree W₁ → IsBPQMTree W₂ → IsBPQMTree (checkComb W₁ W₂)
  | bit {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
      (W₁ : ZMod q → Matrix ι₁ ι₁ ℂ) (W₂ : ZMod q → Matrix ι₂ ι₂ ℂ) :
      IsBPQMTree W₁ → IsBPQMTree W₂ → IsBPQMTree (bitComb W₁ W₂)
  | mul {ι : Type} [Fintype ι] [DecidableEq ι] (W : ZMod q → Matrix ι ι ℂ) (a : ZMod q) :
      a ≠ 0 → IsBPQMTree W → IsBPQMTree (mulChan W a)

/-! ## d-fold node combinations (Lemma 25) -/

/-- The **d-fold bit-node combination** `W_1 ⊛ ⋯ ⊛ W_d` (Lemma 25, PDF p. 23), `d = n + 1`:
`[⊛_i W_i](l) = ⊗_i W_i(l)` on `⊗_i ℂ^{κ_i}`. Bit-node combining (Definition 12) is associative up
to the ordering of tensor factors, so this is every bracketing of the binary operation. -/
def bitFold {q : ℕ} {n : ℕ} {κ : Fin (n + 1) → Type} [∀ i, Fintype (κ i)]
    (W : (i : Fin (n + 1)) → ZMod q → Matrix (κ i) (κ i) ℂ) :
    ZMod q → Matrix ((i : Fin (n + 1)) → κ i) ((i : Fin (n + 1)) → κ i) ℂ :=
  fun l => piKron (fun i => W i l)

/-- The **d-fold check-node combination** `W_1 ⊞ (W_2 ⊞ (⋯ ⊞ W_d))` (Lemma 25, PDF p. 23,
`d = n + 1`), the binary check-node combining of Definition 11 (`QaryBPQM.checkComb`) folded from
the right as in the proof of Lemma 25; the output registers `ℂ^{κ_1} ⊗ (ℂ^{κ_2} ⊗ ⋯)` are
relabelled as `⊗_i ℂ^{κ_i}` (a permutation of basis vectors). For `d = 1` it is `W_1`. -/
def checkFold {q : ℕ} [NeZero q] : (n : ℕ) → {κ : Fin (n + 1) → Type} → [∀ i, Fintype (κ i)] →
    ((i : Fin (n + 1)) → ZMod q → Matrix (κ i) (κ i) ℂ) →
    ZMod q → Matrix ((i : Fin (n + 1)) → κ i) ((i : Fin (n + 1)) → κ i) ℂ
  | 0, _, _, W => fun l => (W 0 l).submatrix (fun x => x 0) (fun x => x 0)
  | n + 1, κ, _, W => fun l =>
      (checkComb (W 0) (checkFold n (κ := fun i => κ i.succ) (fun i => W i.succ)) l).submatrix
        (fun x => (x 0, fun i => x i.succ)) (fun x => (x 0, fun i => x i.succ))

end BPQMLDPC


