-- Prove2me | Definitions.hex_7a.hex_64.Def_OptDQI_Bent
-- name    : OptDQI_Bent
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:26:48.293646+00:00
-- url     : https://prove2.me/theorems/7a64de86-4fd9-5ede-8932-e5097c95c7f3
-- title:
--   Maiorana–McFarland sets $R_k$, $S_k$ and the root/suffix projections
-- statement:
--   Let $k$ be a positive integer. We write a vector of $\mathbb F_2^{2k}$ as a pair $(x,y)$ of $k$-bit strings, $x=(x_1,\dots,x_k)$ and $y=(x_{k+1},\dots,x_{2k})$, and use the standard dot product $\langle x,y\rangle=\sum_{i=1}^k x_iy_i\in\mathbb F_2$. The **Maiorana–McFarland sets** are
--
--   $$
--   R_k=\{(x,y)\in\mathbb F_2^k\times\mathbb F_2^k:\langle x,y\rangle=0\},\qquad S_k=\{(x,y)\in\mathbb F_2^k\times\mathbb F_2^k:\langle x,y\rangle=1\},
--   $$
--
--   so $S_k=\{(x_1,\dots,x_{2k}):\sum_{i=1}^k x_ix_{i+k}=1 \bmod 2\}$ and $R_k\sqcup S_k=\mathbb F_2^{2k}$.
--
--   For the recursion from $k$ to $k-1$, a vector of $\mathbb F_2^{2k}$ is written $w=xayb$ with $x,y\in\mathbb F_2^{k-1}$ and $a,b\in\mathbb F_2$ (so $a$ and $b$ are coordinates $k$ and $2k$). The **root** and **suffix** projections are $\pi_0(xayb)=xy\in\mathbb F_2^{2k-2}$ and $\pi_1(xayb)=ab\in\mathbb F_2^2$; their joint inverse is $xy\otimes ab=xayb$, and $X\otimes\sigma=\{x\otimes\sigma:x\in X\}$. For $A\subseteq\mathbb F_2^{2k}$ and $\sigma\in\mathbb F_2^2$, $A'_\sigma=\pi_0(A\cap\pi_1^{-1}\{\sigma\})$ is the set of roots of the elements of $A$ with suffix $\sigma$.
--
--   These objects carry every statement about affine intersections of $S_k$ in the mission (Lemmas E.1–E.4, IV.1–IV.3, Corollaries E.1, E.2, IV.1 and Theorem IV.4).
--
--   **Formalization Note** `V k` is $\mathbb F_2^k\times\mathbb F_2^k$. The projections are defined from `V (k+1)` to `V k`: `pi0` drops the last coordinate of each half (`Fin.init`), `pi1` reads it (`Fin.last`), and `tensor` appends it (`Fin.snoc`).
-- source:
--   Khattar, Shutty, Gidney, Zalcman, Yosri, Maslov, Babbush, Jordan, Verifiable Quantum Advantage via Optimized DQI Circuits, arXiv:2510.10967v2, pp. 21-22, eqs. (10)-(14) and the proof of Lemma IV.1; p. 27, eq. (98)

import Mathlib

namespace OptDQI

/-- The space $\mathbb F_2^{2k}$, written as pairs $(x, y)$ of $k$-bit strings: $x = (x_1,\dots,x_k)$ is the
first half of the coordinates and $y = (x_{k+1},\dots,x_{2k})$ the second half (arXiv:2510.10967v2, eqs. (10)–(11)). -/
abbrev V (k : ℕ) := (Fin k → ZMod 2) × (Fin k → ZMod 2)

/-- The standard dot product $\langle x, y\rangle = \sum_{i=1}^k x_i y_i \in \mathbb F_2$ on $\mathbb F_2^k$. -/
def ip {k : ℕ} (x y : Fin k → ZMod 2) : ZMod 2 := ∑ i, x i * y i

/-- $R_k = \{(x,y) \in \mathbb F_2^k \times \mathbb F_2^k : \langle x, y\rangle = 0\}$ (eq. (10)). -/
def Rset (k : ℕ) : Set (V k) := {w | ip w.1 w.2 = 0}

/-- $S_k = \{(x,y) \in \mathbb F_2^k \times \mathbb F_2^k : \langle x, y\rangle = 1\}$ (eq. (11)); equivalently
$\{(x_1,\dots,x_{2k}) : \sum_{i=1}^k x_i x_{i+k} = 1 \bmod 2\}$ (eq. (98)). -/
def Sset (k : ℕ) : Set (V k) := {w | ip w.1 w.2 = 1}

/-- The root projection $\pi_0 : \mathbb F_2^{2k+2} \to \mathbb F_2^{2k}$, $\pi_0(x a y b) = x y$ for
$x, y \in \mathbb F_2^{k}$, $a, b \in \mathbb F_2$ (eq. (12) with $k+1$ in place of $k$): it deletes the last
coordinate of each half, i.e. coordinates $k+1$ and $2k+2$. -/
def pi0 {k : ℕ} (w : V (k + 1)) : V k := (Fin.init w.1, Fin.init w.2)

/-- The suffix projection $\pi_1 : \mathbb F_2^{2k+2} \to \mathbb F_2^2$, $\pi_1(x a y b) = a b$ (eq. (12)). -/
def pi1 {k : ℕ} (w : V (k + 1)) : ZMod 2 × ZMod 2 := (w.1 (Fin.last k), w.2 (Fin.last k))

/-- The inverse $\otimes$ of $(\pi_0, \pi_1)$: $x y \otimes a b = x a y b$ (eq. (13)). -/
def tensor {k : ℕ} (r : V k) (σ : ZMod 2 × ZMod 2) : V (k + 1) :=
  (Fin.snoc (α := fun _ => ZMod 2) r.1 σ.1, Fin.snoc (α := fun _ => ZMod 2) r.2 σ.2)

/-- $X \otimes \sigma = \{x \otimes \sigma : x \in X\}$ for $X \subseteq \mathbb F_2^{2k}$, $\sigma \in \mathbb F_2^2$. -/
def tensorSet {k : ℕ} (X : Set (V k)) (σ : ZMod 2 × ZMod 2) : Set (V (k + 1)) :=
  (fun r => tensor r σ) '' X

/-- For $A \subseteq \mathbb F_2^{2k+2}$ and a suffix $\sigma$: $A'_\sigma = \pi_0(A_\sigma)$ with
$A_\sigma = A \cap \pi_1^{-1}(\{\sigma\})$, the set of roots of the elements of $A$ with suffix $\sigma$
(proof of Lemma IV.1, p. 22). -/
def aPrime {k : ℕ} (A : Set (V (k + 1))) (σ : ZMod 2 × ZMod 2) : Set (V k) :=
  pi0 '' (A ∩ pi1 ⁻¹' {σ})

end OptDQI


