-- Prove2me | Definitions.hex_14.hex_eb.Def_MaoLowDegree_TL_Spec
-- name    : MaoLowDegree_TL_Spec
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T05:55:30.506422+00:00
-- url     : https://prove2.me/theorems/14eb065b-1cc5-4f0e-8bf9-e4af4d0de242
-- title:
--   Tensor planted law and block tensor rank test
-- statement:
--   Supporting definitions for a formal proof of Theorem 1.2 of Mao, *The Polynomial-Time Low-Degree Conjecture is False*, using a tensor-structured variant of the paper's construction and rank test.
--
--   **Planted law.** For vertex vectors $v_1,\dots,v_n\in\mathbb F_2^K$ and an alternating form $B_c$ with independent uniform upper-triangular bits $c$, the graph $G_c$ has edge $\{i,j\}$ equal to $B_c(v_i,v_j)$. The law `vecLaw v` samples $c$ uniformly, samples a uniform vertex permutation $\pi$, and outputs the relabeled graph $\pi G_c$. The paper's `plantedLaw d` is `vecLaw` applied to the evaluation vectors of `d`.
--
--   **Tensor data.** A `TData r n` consists of block size $m$, dimension $K$, latent points $x_i=(x_i^1,\dots,x_i^r)\in(\mathbb F_2^m)^r$ and coefficient tensors $a_k\in\mathbb F_2^{m^r}$. The vertex vector of $i$ is
--   $$v_i=\Big(\sum_{J\in[m]^r} a_k(J)\prod_{b=1}^r x_i^b(J_b)\Big)_{k\le K},$$
--   so every coordinate is an $r$-linear form in the latent point (a degree-$r$ Reed–Muller function, as in the paper's Remark 2.3).
--
--   **Block tensor test.** With $\ell=\lfloor\log_2 n\rfloor$, $s=\lfloor \ell/B\rfloor$ and $t=2^B-1$, the first $T=st$ vertices are anchors, split into $s$ blocks of $t$. For each of the $N_0=2^{\lfloor \ell/5\rfloor}$ following vertices $j$, the column $y_j\in\mathbb F_2^T$ records its edges to the anchors, and its lift is the rank-one tensor
--   $$\Psi(y)=\bigotimes_{b=1}^{s}(1,y_{b,1},\dots,y_{b,t})\in\mathbb F_2^{(t+1)^s}.$$
--   The test outputs "planted" iff $T+N_0\le n$ and the lifted columns $\Psi(y_1),\dots,\Psi(y_{N_0})$ are linearly dependent over $\mathbb F_2$.
--
--   This is the analogue of Algorithm 1 (p.11) with the degree-$s$ monomial lift replaced by a block tensor lift; the clean-column argument of Lemma 3.4 applies verbatim, and the null analysis follows from the Sauer–Shelah lemma.
-- source:
--   Mao, The Polynomial-Time Low-Degree Conjecture is False, STOC 2027 submission #509, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/509.pdf, §2.2 pp.10-11 (planted law), §3.1 p.11 Algorithm 1 (rank test), Remark 2.3 p.9

import Definitions.hex_ae.hex_16.Def_MaoLowDegree_Counterexample_computationalClaims

open Classical
noncomputable section
set_option autoImplicit false

namespace MaoLowDegree.Counterexample

/-- The graph obtained from vertex vectors `v` and alternating-form bits `c`:
edge `{i,j}` is `B_c(v_i, v_j)`. -/
def vecGraph {n K : ℕ} (v : Fin n → Vec K) (c : FormBits K) : Graph n :=
  fun e => decide (alternatingForm c (v e.val.1) (v e.val.2) = 1)

/-- Planted law with arbitrary vertex vectors: uniform alternating form, uniform relabeling.
`plantedLaw d = vecLaw (evaluations d)` definitionally. -/
def vecLaw {n K : ℕ} (v : Fin n → Vec K) : GraphLaw n :=
  (PMF.uniformOfFintype (FormBits K)).bind fun c =>
    (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map fun π => relabel π (vecGraph v c)

/-- Tensor-structured construction data: `r` blocks of `m` latent bits per vertex and `K`
`r`-linear coordinate forms, given by coefficient tensors. -/
structure TData (r n : ℕ) where
  m : ℕ
  K : ℕ
  pts : Fin n → Fin r → Vec m
  coef : Fin K → (Fin r → Fin m) → F₂

/-- The rank-one tensor monomial `∏_b x_b(J_b)`. -/
def tensorMono {r m : ℕ} (x : Fin r → Vec m) (J : Fin r → Fin m) : F₂ := ∏ b, x b (J b)

/-- The `r`-linear evaluation map `x ↦ (∑_J coef_k(J) ∏_b x_b(J_b))_k`. -/
def tPhi {r m K : ℕ} (coef : Fin K → (Fin r → Fin m) → F₂) (x : Fin r → Vec m) : Vec K :=
  fun k => ∑ J, coef k J * tensorMono x J

def TData.vecs {r n : ℕ} (D : TData r n) : Fin n → Vec D.K := fun i => tPhi D.coef (D.pts i)

/-! ### The block-tensor rank test -/

/-- Number of lift blocks `s = ⌊log₂ n / B⌋`. -/
def tlS (B n : ℕ) : ℕ := Nat.log2 n / B

/-- Anchors: `s` blocks of `2^B - 1` vertices each. -/
def tlAnchors (B n : ℕ) : ℕ := tlS B n * (2 ^ B - 1)

/-- Number of tested columns `2^{⌊log₂ n / 5⌋}`. -/
def tlCols (n : ℕ) : ℕ := 2 ^ (Nat.log2 n / 5)

/-- Anchor column of vertex `anchors + j`: entry `i` is the edge between anchor `i` and it. -/
def tlColumn {n : ℕ} (B : ℕ) (Y : Graph n) (j : ℕ) : ℕ → F₂ :=
  fun i => if edgeAt Y i (tlAnchors B n + j) then 1 else 0

/-- Block tensor lift: coordinate `c : Fin s → Fin 2^B` is `∏_b y(b(2^B-1) + c_b - 1)`,
where `c_b = 0` contributes the factor `1`. -/
def tlLift (B s : ℕ) (y : ℕ → F₂) (c : Fin s → Fin (2 ^ B)) : F₂ :=
  ∏ b : Fin s, if (c b).val = 0 then 1 else y (b.val * (2 ^ B - 1) + (c b).val - 1)

/-- The test: `true` ("planted") iff the lifted columns are linearly dependent over `F₂`. -/
def tlTest {n : ℕ} (B : ℕ) (Y : Graph n) : Bool :=
  if tlAnchors B n + tlCols n ≤ n then
    !decide (LinearIndependent F₂ (fun j : Fin (tlCols n) => tlLift B (tlS B n) (tlColumn B Y j.val)))
  else false

end MaoLowDegree.Counterexample


