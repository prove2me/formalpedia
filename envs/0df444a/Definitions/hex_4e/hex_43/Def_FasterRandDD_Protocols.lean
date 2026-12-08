-- Prove2me | Definitions.hex_4e.hex_43.Def_FasterRandDD_Protocols
-- name    : FasterRandDD_Protocols
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:18:32.366534+00:00
-- url     : https://prove2.me/theorems/4e430d12-1c1d-5e2b-89b4-183f70717320
-- title:
--   XY8, CDD_K and UDD_K propagators, the CDD sign functions f_X, f_Y, f_Z, and randomized UDD
-- statement:
--   - **XY8**: Eq. (6) with $L=8$ and frames $g_\ell=(I,X,Y,Z,Z,Y,X,I)^{\otimes n}$, $\ell=0,\dots,7$ (these give exactly the toggling-frame signs (S61)-(S63)).
--   - **CDD$_K$ frames**: for $\ell=\ell_0+4\ell_1+\cdots+4^{K-1}\ell_{K-1}$, $g_\ell=g_{\ell_{K-1}}\cdots g_{\ell_1}g_{\ell_0}$ with $(g_0,g_1,g_2,g_3)=(I,X,Y,Z)^{\otimes n}$, $L=4^K$. (The printed (S70) conjugates $g_{\ell_0}$ by the higher digits, which would give $f_X=x_{\ell_0}$; the digit product is the form under which (S72) with (S76)-(S78) holds.)
--   - **Sign functions** (Eqs. (S76)-(S78)): $f_\alpha(t)=\prod_{k=0}^{K-1}\alpha_{\ell_k}$ for $\lfloor t/\tau\rfloor=\ell=\sum_k\ell_k4^k$, with $x=(1,1,-1,-1)$, $y=(1,-1,1,-1)$, $z=(1,-1,-1,1)$.
--   - **UDD$_K$** (Eqs. (S148)-(S149)): one system qubit, $H=I\otimes B_I+Z\otimes B_Z$; $N=K$ ($K$ even) or $K+1$ ($K$ odd) $X$ pulses at $t_j=T\sin^2(j\pi/(2K+2))$, $t_0=0$; $D=e^{-iH(T-t_N)}(X\otimes I)e^{-iH(t_N-t_{N-1})}\cdots(X\otimes I)e^{-iH(t_1-t_0)}$ (for odd $K$, $t_{K+1}=T$).
--   - **Randomized UDD** (Eq. (15), (S153)): $\rho_S^{\rm ran}(T)=\operatorname{tr}_B\big(\tfrac12D\rho D^\dagger+\tfrac12(XDX)\rho(XDX)^\dagger\big)$, $\rho=\rho_S\otimes\rho_B$ ($G=\{I,X\}$).
-- source:
--   C. Yi, L. Kim, M. Marvian, Faster Randomized Dynamical Decoupling, arXiv:2409.18369v2, Eqs. (S56)-(S63), (S69)-(S70), (S76)-(S78), (15), (S148)-(S153), p. 4 and SM pp. 7-9, 16-17 (PDF pp. 4, 14-16, 23-24)

import Mathlib
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_42.hex_c8.Def_FasterRandDD_Pauli
import Definitions.hex_af.hex_4f.Def_FasterRandDD_DD

/-!
The XY8, CDD_K and UDD_K protocols, the CDD toggling-frame sign functions, and randomized UDD —
Yi, Kim, Marvian, *Faster Randomized Dynamical Decoupling*, arXiv:2409.18369v2, SM pp. 7–9,
Eqs. (S56)–(S63), (S69)–(S70), (S76)–(S78); main text p. 4, Eq. (15); SM pp. 16–17,
Eqs. (S148)–(S150), (S153) (PDF pp. 4, 14–16, 23–24).
-/

noncomputable section

open Matrix
open scoped Kronecker

namespace FasterRandDD

/-- The XY8 frames `g_ℓ = (I, X, Y, Z, Z, Y, X, I)^{⊗n}`, `ℓ = 0, …, 7`. With Eq. (6) they give
exactly the toggling-frame signs (S61)–(S63) (`x_ℓ = (1,1,-1,-1,-1,-1,1,1)`, etc.). -/
def xy8Frames (n : ℕ) : Fin 8 → Matrix (Qubits n) (Qubits n) ℂ :=
  fun ℓ => globalPauli n (![0, 1, 2, 3, 3, 2, 1, 0] ℓ)

/-- The `k`-th base-4 digit `ℓ_k` of `ℓ` (`ℓ = Σ_k ℓ_k 4^k`). -/
def digit4 (ℓ k : ℕ) : Fin 4 :=
  ⟨(ℓ / 4 ^ k) % 4, Nat.mod_lt _ (by norm_num)⟩

/-- The CDD_K frames: for `ℓ = ℓ₀ + 4ℓ₁ + ⋯ + 4^{K-1}ℓ_{K-1}`,
`g_ℓ = g_{ℓ_{K-1}} ⋯ g_{ℓ₁} g_{ℓ₀}` with `(g₀, g₁, g₂, g₃) = (I, X, Y, Z)^{⊗n}`
(digit-product form; the printed (S70) conjugates `g_{ℓ₀}` and is a typo). -/
def cddFrame (n K : ℕ) (ℓ : Fin (4 ^ K)) : Matrix (Qubits n) (Qubits n) ℂ :=
  (List.ofFn fun k : Fin K => globalPauli n (digit4 ℓ k)).reverse.prod

/-- The sign arrays `x = (1, 1, -1, -1)`, `y = (1, -1, 1, -1)`, `z = (1, -1, -1, 1)` of
Eqs. (S76)–(S78). -/
def signX : Fin 4 → ℝ := ![1, 1, -1, -1]
/-- See `signX`. -/
def signY : Fin 4 → ℝ := ![1, -1, 1, -1]
/-- See `signX`. -/
def signZ : Fin 4 → ℝ := ![1, -1, -1, 1]

/-- The CDD toggling-frame sign function of Eqs. (S76)–(S78):
`f(t) = Π_{k=0}^{K-1} c_{ℓ_k}` where `ℓ = ⌊t/τ⌋ = Σ_k ℓ_k 4^k`. -/
def cddSign (c : Fin 4 → ℝ) (K : ℕ) (τ t : ℝ) : ℝ :=
  ∏ k : Fin K, c (digit4 ⌊t / τ⌋₊ k)

/-- The number of X pulses of UDD_K: `K` for even `K`, `K + 1` for odd `K` (Eq. (S149)). -/
def uddPulseCount (K : ℕ) : ℕ :=
  if Even K then K else K + 1

/-- The UDD_K pulse times `t_j = T sin²(jπ/(2K+2))` (Eq. (S149)); `t₀ = 0`. -/
def uddTime (K : ℕ) (T : ℝ) (j : ℕ) : ℝ :=
  T * Real.sin (j * Real.pi / (2 * K + 2)) ^ 2

/-- The UDD_K propagator for one system qubit and `H = I ⊗ B_I + Z ⊗ B_Z` (Eq. (S148)):
`D = e^{-iH(T - t_N)} (X ⊗ I) e^{-iH(t_N - t_{N-1})} ⋯ (X ⊗ I) e^{-iH(t₁ - t₀)}`,
with `N = uddPulseCount K` X pulses at the times `t_j` (for odd `K` the last pulse is at
`t_{K+1} = T`). -/
def uddPropagator {b : Type} [Fintype b] [DecidableEq b] (K : ℕ) (BI BZ : Matrix b b ℂ)
    (T : ℝ) : Matrix (Fin 2 × b) (Fin 2 × b) ℂ :=
  let H : Matrix (Fin 2 × b) (Fin 2 × b) ℂ := (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ BI + pauli 3 ⊗ₖ BZ
  let seg : ℝ → Matrix (Fin 2 × b) (Fin 2 × b) ℂ := fun Δ =>
    NormedSpace.exp ((-(Complex.I * (Δ : ℂ))) • H)
  let N := uddPulseCount K
  seg (T - uddTime K T N) *
    (List.ofFn fun j : Fin N =>
        liftSys b (pauli 1) * seg (uddTime K T ((j : ℕ) + 1) - uddTime K T (j : ℕ))).reverse.prod

/-- The system state after randomized UDD (Eq. (15) / (S153)):
`ρ_S^ran(T) = tr_B(½ D ρ D† + ½ (XDX) ρ (XDX)†)`, `ρ = ρ_S ⊗ ρ_B`, `G = {I, X}`. -/
def randomizedUDDState {b : Type} [Fintype b] [DecidableEq b] (K : ℕ) (BI BZ : Matrix b b ℂ)
    (T : ℝ) (ρS : Matrix (Fin 2) (Fin 2) ℂ) (ρB : Matrix b b ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  WildeQIT.partialTraceRight
    (randChannel ![(1 : Matrix (Fin 2) (Fin 2) ℂ), pauli 1] (uddPropagator K BI BZ T) (ρS ⊗ₖ ρB))

end FasterRandDD


