-- Prove2me | Definitions.hex_cc.hex_bf.Def_PhotonicLXEB_gbs
-- name    : PhotonicLXEB_gbs
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:14:05.630512+00:00
-- url     : https://prove2.me/theorems/ccbf6cba-63e0-5d5e-8348-5fc30b96de21
-- title:
--   Uniformly squeezed Gaussian Boson Sampling input $\rho_{(2N)}$ and $\mathrm{AC}_{\mathrm{GBS}}(m,n,d)$
-- statement:
--   - The single-mode squeezed vacuum $|r\rangle=\exp(\tfrac r2[(a^\dagger)^2-a^2])|0\rangle$ (Eq. (9)) has Fock amplitudes $\langle 2k|r\rangle=(\cosh r)^{-1/2}(\tanh r)^k\sqrt{(2k)!}/(2^kk!)$ (`sqAmp r k`) and $\langle 2k+1|r\rangle=0$.
--   - The input $|r\rangle^{\otimes d}\otimes|0\rangle^{\otimes(m-d)}$ has $2N$-photon component $\psi=\sum_{\mathbf k\in\mathcal S_{d,N}}\prod_{a=1}^d\langle2k_a|r\rangle\,|2k_1,\dots,2k_d,0,\dots,0\rangle$ (`gbsVec`).
--   - $\rho_{(2N)}=|\psi\rangle\langle\psi|/\langle\psi|\psi\rangle$, the normalized $2N$-particle component (Eq. (34)) (`gbsState m d N r`).
--   - $\mathrm{AC}_{\mathrm{GBS}}(m,2N,d)=|\mathcal S_{m,2N}|\,\mathrm{LXE}^{(2N)}_{\mathrm{ref}}(\rho_{(2N)})$ (Eq. (99)) (`acGBS m N d r`).
--
--   **Formalization Note** The squeezed vacuum is defined by its standard Fock expansion rather than by the operator exponential on the infinite-dimensional Fock space; the $2N$-photon component of the product state is therefore the displayed finite sum. Only even photon numbers occur (Sec. VI C), so the photon number is written $2N$. Used for $1\le d\le m$, $r>0$.
-- source:
--   arXiv:2604.15258v2, Eq. (9), p. 5; Eq. (34), p. 11; Sec. VI C, p. 14; Eq. (99), p. 21

import Mathlib
import Definitions.hex_f3.hex_61.Def_PhotonicLXEB_lxeRef

namespace PhotonicLXEB

/-!
# Uniformly squeezed Gaussian Boson Sampling input and `AC_GBS(m, n, d)`

Kolarovszki, Kaposi, Zimborás, Oszmaniec, arXiv:2604.15258v2, Eq. (9), p. 5; Eq. (34), p. 11;
Sec. VI C, p. 14; Theorem 4, p. 34; Eq. (99), p. 21.

* The single-mode squeezed vacuum `|r⟩ = exp((r/2)[(a†)² − a²])|0⟩` (Eq. (9)) has the Fock expansion
  `|r⟩ = Σ_{k≥0} (cosh r)^{−1/2} (tanh r)^k √((2k)!)/(2^k k!) |2k⟩`; `sqAmp r k` is the amplitude
  `⟨2k|r⟩`.
* The input is `|r⟩^{⊗d} ⊗ |0⟩^{⊗(m−d)}` (`d` squeezed modes with one common squeezing `r`, `m − d`
  vacua). Its `n = 2N`-photon component is
  `ψ = Σ_{k∈S_{d,N}} ∏_{a=1}^{d} ⟨2k_a|r⟩ |2k_1, …, 2k_d, 0, …, 0⟩` (`gbsVec`, a vector of
  `Sym^{2N}(ℂ^m) ⊂ (ℂ^m)^{⊗2N}` written with the Fock states of Eq. (2)).
* `gbsState m d N r = ρ_{(2N)} = |ψ⟩⟨ψ| / ⟨ψ|ψ⟩`, the normalized `2N`-particle component of the input
  (Eq. (34)).
* `acGBS m N d r = AC_GBS(m, 2N, d) = |S_{m,2N}| LXE^{(2N)}_ref(ρ_{(2N)})` (Eq. (99)). Only even photon
  numbers `n = 2N` occur (Sec. VI C). Used for `1 ≤ d ≤ m` and `r > 0`.
-/

open Matrix

/-- `⟨2k|r⟩ = (cosh r)^{−1/2} (tanh r)^k √((2k)!)/(2^k k!)`, the Fock amplitude of the single-mode
squeezed vacuum `|r⟩ = exp((r/2)[(a†)² − a²])|0⟩` (Eq. (9)). -/
noncomputable def sqAmp (r : ℝ) (k : ℕ) : ℝ :=
  (Real.sqrt (Real.cosh r))⁻¹ * Real.tanh r ^ k * Real.sqrt (Nat.factorial (2 * k) : ℝ) /
    ((2 : ℝ) ^ k * (Nat.factorial k : ℝ))

/-- The `2N`-photon component `Σ_{k∈S_{d,N}} ∏_a ⟨2k_a|r⟩ |2k_1, …, 2k_d, 0, …, 0⟩` of
`|r⟩^{⊗d} ⊗ |0⟩^{⊗(m−d)}`, as a vector of `(ℂ^m)^{⊗2N}`. -/
noncomputable def gbsVec (m d N : ℕ) (r : ℝ) : Tup m (2 * N) → ℂ :=
  ∑ k ∈ occPatterns d N,
    ((∏ a, sqAmp r (k a) : ℝ) : ℂ) • fockVec (n := 2 * N) (padOcc m fun a => 2 * k a)

/-- `ρ_{(2N)} = |ψ⟩⟨ψ| / ⟨ψ|ψ⟩`: the normalized `2N`-particle restriction of `d` uniformly squeezed
single-mode states and `m − d` vacua (Eq. (34)). -/
noncomputable def gbsState (m d N : ℕ) (r : ℝ) : Op m (2 * N) :=
  ((∑ j, Complex.normSq (gbsVec m d N r j) : ℝ) : ℂ)⁻¹ •
    Matrix.vecMulVec (gbsVec m d N r) (star (gbsVec m d N r))

/-- `AC_GBS(m, 2N, d) = |S_{m,2N}| LXE^{(2N)}_ref(ρ_{(2N)})` (Eq. (99)). -/
noncomputable def acGBS (m N d : ℕ) (r : ℝ) : ℝ :=
  ((occPatterns m (2 * N)).card : ℝ) * lxeRef (gbsState m d N r)

end PhotonicLXEB


