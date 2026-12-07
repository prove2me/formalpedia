-- Prove2me | Definitions.hex_8e.hex_b8.Def_DCPFourierNoGo_RegevState
-- name    : DCPFourierNoGo_RegevState
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:19:59.72555+00:00
-- url     : https://prove2.me/theorems/8eb8c3b4-5824-505b-953a-b54a904819e1
-- title:
--   Regev's Steps 1-2, $f_y$, $f^0_y$, $f^1_y$ and the input state $\rho_d$ of Theorem 2.1
-- statement:
--   Let $n\ge1$, $N=2^n$, and let $m$ Fourier samples carry labels $y=(y_1,\dots,y_m)\in\mathbb Z_N^m$, chosen uniformly. For a control string $b\in\{0,1\}^m$ put
--
--   $$
--   f_y(b)=\langle y,b\rangle \bmod N=2^{n-1}f^0_y(b)+f^1_y(b),
--   $$
--
--   where $f^0_y(b)\in\{0,1\}$ is the highest-order bit of $f_y(b)$ and $f^1_y(b)\in\mathbb Z_{N/2}$ the remaining $n-1$ bits. In Step 2 of Regev's template the value $z=f^1_y(b)$ is measured, leaving (up to the global phase $\omega_N^{dz}$) the state $|\psi^2_{y,z,d}\rangle\propto\sum_{b:\,f^1_y(b)=z}(-1)^{d f^0_y(b)}|b,f^0_y(b)\rangle$.
--
--   Fix digest functions $H_1,\dots,H_m:\mathbb Z_N\to[K]$ and write $H(y)=(H_1(y_1),\dots,H_m(y_m))$. The state handed to an algorithm that keeps only the digests is
--
--   $$
--   \rho_d=\frac{1}{2^mN^m}\sum_{y\in\mathbb Z_N^m}\sum_{z\in\mathbb Z_{N/2}}\ \sum_{\substack{b,b'\in\{0,1\}^m\\ f^1_y(b)=f^1_y(b')=z}}(-1)^{d(f^0_y(b)-f^0_y(b'))}\,|H(y),z\rangle\langle H(y),z|\otimes|b,f^0_y(b)\rangle\langle b',f^0_y(b')|.
--   $$
--
--   The register $(H(y),z)$ is classical and $(b,h)$ is quantum. Terms with different $y$ but the same digest $H(y)$ add coherently. For a set $S$ of coordinates, $\rho_{d,S}$ is $\rho_d$ with the control qubits $b_j$, $j\in S$, dephased. In particular $\rho_{d,i}$ ($S=\{i\}$) is the same sum restricted to $b_i=b'_i$, and $\rho_{d,[i]}$ dephases $b_1,\dots,b_i$.
--
--   These states are the objects of Theorem 2.1 and Claim 4.1.
--
--   **Formalization Note** The coordinates are an arbitrary finite type $\iota$ ($m=|\iota|$). The secret is $d\in\mathbb Z_N$ and the sign is $(-1)^{d\,h}$ computed from $d$'s representative in $[0,N)$, so only $d \bmod 2$ matters. The paper's Section 4 writes $d\in\{0,1\}$. The sign $(-1)^{d(f^0(b)-f^0(b'))}$ is written as the equal product $(-1)^{d f^0(b)}(-1)^{d f^0(b')}$. $[K]$ is `Fin K`. $\mathbb Z_{N/2}$ is `ZMod (2^(n-1))`, exact for $n\ge1$, which every statement assumes. $|e\rangle\langle e'|$ is the matrix unit `Matrix.single e e' 1`.
-- source:
--   Gupte, Ragavan, Zhandry, A Fourier-Label Information-Loss Barrier for Dihedral Coset Algorithms, arXiv:2609.40062v1, Section 2.1 pp. 2-3 (Steps 1-2); Section 4.1 p. 7 (ρ_d, ρ_{d,i}); proof of Theorem 2.1 p. 9 (ρ_{d,[i]})

import Mathlib
import Definitions.hex_33.hex_8d.Def_DCPFourierNoGo_Dephase

/-!
Gupte, Ragavan, Zhandry, *A Fourier-Label Information-Loss Barrier for Dihedral Coset
Algorithms*, arXiv:2609.40062v1: Section 2.1 (Steps 1-2 of Regev's template, pp. 2-3) and
Section 4.1 (the input state `ρ_d` of Theorem 2.1 and its dephased versions, p. 7).

Conventions.
* `n` is the security parameter and `N = 2^n` the DCP modulus; `Z_N = ZMod (2^n)` and
  `Z_{N/2} = ZMod (2^(n-1))` (statements assume `1 ≤ n`, so `N/2 = 2^(n-1)` is exact).
* The `m` Fourier samples are indexed by a finite type `ι` (`m = |ι|`; `ι = Fin m` is the
  paper's indexing). A vector of labels is `y : ι → Z_N`, a control string `b : ι → Bool`.
* A digest family `H_j : Z_N → [K]` is `H : ι → ZMod (2^n) → Fin K` (`Fin K` for `[K]`).
* The secret is `d ∈ Z_N`; only `(-1)^{d h}`, i.e. the least-significant bit of `d`, enters.
-/

open scoped BigOperators

namespace DCPFourierNoGo

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `f_y(b) = ⟨y, b⟩ mod N` (Section 2.1, p. 2): the subset sum of the labels `y_j` with
`b_j = 1`, computed in `Z_N`. -/
def fy (n : ℕ) (y : ι → ZMod (2 ^ n)) (b : ι → Bool) : ZMod (2 ^ n) :=
  ∑ j, if b j then y j else 0

/-- `f⁰_y(b)`, the highest-order bit of `f_y(b) ∈ {0, …, 2^n − 1}` (Section 2.1, p. 2). -/
def f0 (n : ℕ) (y : ι → ZMod (2 ^ n)) (b : ι → Bool) : Bool :=
  decide (2 ^ (n - 1) ≤ (fy n y b).val)

/-- `f¹_y(b) ∈ Z_{N/2}`, the remaining `n − 1` low-order bits of `f_y(b)`, so that
`f_y(b) = 2^{n−1} f⁰_y(b) + f¹_y(b)` (Section 2.1, p. 2). Measuring it gives `z`. -/
def f1 (n : ℕ) (y : ι → ZMod (2 ^ n)) (b : ι → Bool) : ZMod (2 ^ (n - 1)) :=
  ((fy n y b).val : ZMod (2 ^ (n - 1)))

/-- The sign `(-1)^{d h}` for the secret `d ∈ Z_N` and a bit `h` (Section 2.1, p. 2). -/
def phase (n : ℕ) (d : ZMod (2 ^ n)) (h : Bool) : ℂ :=
  (-1 : ℂ) ^ (d.val * h.toNat)

/-- The digest vector `H(y) = (H_1(y_1), …, H_m(y_m))` (Section 4.1, p. 7). -/
def digestVec {n K : ℕ} (H : ι → ZMod (2 ^ n) → Fin K) (y : ι → ZMod (2 ^ n)) : ι → Fin K :=
  fun j => H j (y j)

/-- Computational basis of the system held by the algorithm of Theorem 2.1: the classical
register `(H(y), z) ∈ [K]^m × Z_{N/2}` and the quantum register `(b, h) ∈ {0,1}^m × {0,1}`. -/
abbrev InSpace (ι : Type) (K n : ℕ) : Type :=
  ((ι → Fin K) × ZMod (2 ^ (n - 1))) × ((ι → Bool) × Bool)

/-- **The input state `ρ_d` of Theorem 2.1** (Section 4.1, p. 7):
`ρ_d = (1/(2^m N^m)) Σ_{y ∈ Z_N^m} Σ_{z ∈ Z_{N/2}} Σ_{b,b′ : f¹_y(b) = f¹_y(b′) = z}
(-1)^{d(f⁰_y(b) − f⁰_y(b′))} |H(y), z⟩⟨H(y), z| ⊗ |b, f⁰_y(b)⟩⟨b′, f⁰_y(b′)|`.
It is the joint state of the classical digest/subset-sum register and of the post-Step-2 state
`|ψ²_{y,z,d}⟩` (global phase `ω_N^{dz}` dropped; it cancels in the density matrix), with `y`
uniform on `Z_N^m`. The sign is written `(-1)^{d f⁰(b)} (-1)^{d f⁰(b′)}`, equal to
`(-1)^{d(f⁰(b) − f⁰(b′))}`. -/
noncomputable def rho {n K : ℕ} (H : ι → ZMod (2 ^ n) → Fin K) (d : ZMod (2 ^ n)) :
    Matrix (InSpace ι K n) (InSpace ι K n) ℂ :=
  ((2 : ℂ) ^ Fintype.card ι * ((2 : ℂ) ^ n) ^ Fintype.card ι)⁻¹ •
    ∑ y : ι → ZMod (2 ^ n), ∑ z : ZMod (2 ^ (n - 1)), ∑ b : ι → Bool, ∑ b' : ι → Bool,
      if f1 n y b = z ∧ f1 n y b' = z then
        (phase n d (f0 n y b) * phase n d (f0 n y b')) •
          Matrix.single (((digestVec H y, z), (b, f0 n y b)) : InSpace ι K n)
            ((digestVec H y, z), (b', f0 n y b')) (1 : ℂ)
      else 0

/-- `ρ_{d,S}`: the state `ρ_d` with the control qubits `b_j`, `j ∈ S`, dephased
(Definition 3.4 applied to the register `(b_j)_{j ∈ S}`). For `S = {i}` this is the state
`ρ_{d,i}` of Section 4.1 (p. 7), i.e. the defining sum of `ρ_d` restricted to `b_i = b′_i`; for
`S` the first `i` coordinates it is the hybrid `ρ_{d,[i]}` of the proof of Theorem 2.1 (p. 9). -/
noncomputable def rhoDeph {n K : ℕ} (H : ι → ZMod (2 ^ n) → Fin K) (d : ZMod (2 ^ n))
    (S : Finset ι) : Matrix (InSpace ι K n) (InSpace ι K n) ℂ :=
  dephaseBy (fun e : InSpace ι K n => fun j : S => e.2.1 j) (rho H d)

/-- `ρ_{d,i}` (Section 4.1, p. 7): `ρ_d` with the single control qubit `b_i` dephased. -/
noncomputable def rhoDephOne {n K : ℕ} (H : ι → ZMod (2 ^ n) → Fin K) (d : ZMod (2 ^ n))
    (i : ι) : Matrix (InSpace ι K n) (InSpace ι K n) ℂ :=
  dephaseBy (fun e : InSpace ι K n => e.2.1 i) (rho H d)

end DCPFourierNoGo


