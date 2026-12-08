-- Prove2me | Definitions.hex_da.hex_0e.Def_GibbsBlockSep_Staircase
-- name    : GibbsBlockSep_Staircase
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:29:50.040385+00:00
-- url     : https://prove2.me/theorems/da0e2530-5a03-5cfc-a1fc-161667afc635
-- title:
--   Staircase of QPIs, blocks, $B_j$, $\bar k_j$, the middle operator $\Omega$, App. A.3 parameters and the operators $G_j$, $G'_j$, $\Delta_j$, $R$
-- statement:
--   For QPIs $X_0,\dots,X_{n-1}$, `stair X` is $X_{n-1}\cdots X_0$.
--
--   **Blocks.** For block boundaries $k_0,\dots,k_n$:
--
--   * block $j$ is $[k_{j-1}+1,k_j]$ (modulo $N$; with $k_n=N+1$ the last block contains site 1);
--   * $B_j=[k_{j-1}+1,k_j-1]$;
--   * $\bar k_j=\lfloor(k_{j-1}+k_j)/2\rfloor$;
--   * the left half of block $j$ is $[k_{j-1}+1,\bar k_j]$ and the right half is $[\bar k_j+1,k_j]$.
--
--   **Middle operator** (Corollary A1): $\Omega=\prod_{j=1}^ne^{-\beta H_{B_j}/2}\,(X_{n-1}\cdots X_0)(X_{n-1}\cdots X_0)^\dagger\,\prod_{j=1}^ne^{-\beta H_{B_j}/2}$.
--
--   **App. A.3 parameters.**
--
--   * $m$ is Theorem A1's $m$ at $\gamma=1/112$.
--   * $L=\lceil e^{9m}\rceil$.
--   * `kEven m j` is $1+jm$.
--   * `kA3 N m j` is $1+jm$ for $j<n=\lfloor N/m\rfloor$ and $N+1$ for $j=n$, so the leftover sites join block $n$.
--
--   **Operators of Eq. (A6).** With $\omega_j=\bigotimes_{i\in\text{block }j}\tau_i$:
--
--   * $G_j=e^{-\beta H_{B_j}/2}\omega_je^{-\beta H_{B_j}/2}$;
--   * $G'_j=64^{-m}\tilde C_\beta^{-1}e^{-\beta H_{[k_{j-1}+1,\bar k_j-1]}}\otimes e^{-\beta H_{[\bar k_j+1,k_j-1]}}$, the identity on $\bar k_j$ and $k_j$;
--   * $\Delta_j=G_j-G'_j$;
--   * for a superblock $S=\{s_0+1,\dots,s_0+L\}$ and $j_0\in S$, $R=G'_{j_0}\otimes\bigotimes_{j\in S,j\ne j_0}G_j$.
--
--   All operators act on the whole ring and are the identity off their blocks, so tensor products are ordered products of commuting operators.
-- source:
--   Pilatowsky-Cameo, Styliaris, Bakshi, Malz, One-dimensional quantum Gibbs states in constant circuit depth, arXiv:2609.35973v1, p. 6 (Lemma A1), p. 7 (Corollary A1, App. A.3), p. 8 (Eqs. (A6)–(A8))

import Mathlib
import Definitions.hex_7d.hex_96.Def_ThermalMPSChain_Chain
import Definitions.hex_28.hex_b3.Def_ThermalMPSChain_Hamiltonian
import Definitions.hex_db.hex_6e.Def_GibbsBlockSep_Ring
import Definitions.hex_15.hex_19.Def_GibbsBlockSep_Hamiltonian

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

noncomputable section

namespace GibbsBlockSep

open Classical
open ThermalMPSChain

variable {N r : ℕ} [NeZero N]

/-- The staircase `X_{n-1} ⋯ X_1 X_0` of operators `X_0, …, X_{n-1}` (Lemma A1). -/
def stair {n : ℕ} (X : Fin n → Op N) : Op N := ((List.ofFn X).reverse).prod

/-- For anchors `1 = k_0 < k_1 < ⋯ < k_n = N + 1`, the elementary block
`[k_{j-1} + 1, k_j]` (labels modulo `N`, so the last block `[k_{n-1}+1, N+1]` contains site 1)
for the paper's block label `j`. -/
def blockSet (N : ℕ) [NeZero N] (k : ℕ → ℤ) (j : ℕ) : Finset (Fin N) := cyc N (k (j - 1) + 1) (k j)

/-- `B_j = [k_{j-1} + 1, k_j - 1]`: the block without its last site (Corollary A1). -/
def interiorSet (N : ℕ) [NeZero N] (k : ℕ → ℤ) (j : ℕ) : Finset (Fin N) :=
  cyc N (k (j - 1) + 1) (k j - 1)

/-- `k̄_j = ⌊(k_{j-1} + k_j)/2⌋`, the qubit before the midpoint of the `j`th block (App. A.3). -/
def kbar (k : ℕ → ℤ) (j : ℕ) : ℤ := (k (j - 1) + k j) / 2

/-- The left half `[k_{j-1} + 1, k̄_j]` of block `j`. -/
def leftHalf (N : ℕ) [NeZero N] (k : ℕ → ℤ) (j : ℕ) : Finset (Fin N) := cyc N (k (j - 1) + 1) (kbar k j)

/-- The right half `[k̄_j + 1, k_j]` of block `j`. -/
def rightHalf (N : ℕ) [NeZero N] (k : ℕ → ℤ) (j : ℕ) : Finset (Fin N) := cyc N (kbar k j + 1) (k j)

/-- The middle operator of Corollary A1,
`Ω = ∏_{j=1}^n e^{-βH_{B_j}/2} (X_{n-1}⋯X_0)(X_{n-1}⋯X_0)† ∏_{j=1}^n e^{-βH_{B_j}/2}`, for
block boundaries `k` (`k 0 = 1`, …, `k n = N + 1`) and QPIs `X_0, …, X_{n-1}`. -/
def middleOp (H : RingHam N r) (β : ℝ) (n : ℕ) (k : ℕ → ℤ) (X : Fin n → Op N) : Op N :=
  let E : Op N := ((List.ofFn (fun j : Fin n =>
    expNeg (β / 2) (H.hamRegion (interiorSet N k (j.val + 1))))).prod)
  E * (stair X * (stair X)ᴴ) * E

/-- `m` of App. A.3: Theorem A1's `m` at decay `γ = 1/112`, i.e. the least odd natural number
`≥ exp[r β̃ (20·112)^{2r}]`. -/
def mA3 (r : ℕ) (β : ℝ) : ℕ := mParam r β (1 / 112)

/-- The superblock size `L = exp(9m)`, read as `⌈exp(9m)⌉` (App. A.3). -/
def Lsb (m : ℕ) : ℕ := ⌈Real.exp (9 * (m : ℝ))⌉₊

/-- Evenly spaced anchors `k_j = 1 + j m` (App. A.3). -/
def kEven (m : ℕ) (j : ℕ) : ℤ := 1 + (j : ℤ) * m

/-- The anchors of App. A.3 with the rounding of the leftover sites: `k_j = 1 + j m` for `j < n`
and `k_n = N + 1`, where `n = ⌊N/m⌋`; the fewer than `m` leftover sites join block `n`. -/
def kA3 (N m : ℕ) (j : ℕ) : ℤ := if j < N / m then 1 + (j : ℤ) * m else (N : ℤ) + 1

/-- `G_j = e^{-(β/2) H_{B_j}} ω_j e^{-(β/2) H_{B_j}}` (Eq. (A6)) with `ω_j = ⊗_{i ∈ block j} τ_i`. -/
def Gop (H : RingHam N r) (β : ℝ) (k : ℕ → ℤ) (τ : Fin N → Matrix (Fin 2) (Fin 2) ℂ) (j : ℕ) :
    Op N :=
  expNeg (β / 2) (H.hamRegion (interiorSet N k j)) * siteProd (embedOn (blockSet N k j) τ) *
    expNeg (β / 2) (H.hamRegion (interiorSet N k j))

/-- `G'_j = 64^{-m} C̃_β^{-1} e^{-βH_{[k_{j-1}+1, k̄_j - 1]}} ⊗ e^{-βH_{[k̄_j+1, k_j-1]}}`
(Eq. (A6)); the identity on the sites `k̄_j` and `k_j` (and off the block). -/
def Gprime (H : RingHam N r) (β : ℝ) (m : ℕ) (k : ℕ → ℤ) (j : ℕ) : Op N :=
  ((((64 : ℝ) ^ (-(m : ℤ)) * (Ctilde r β)⁻¹ : ℝ) : ℂ)) •
    (expNeg β (H.hamRegion (cyc N (k (j - 1) + 1) (kbar k j - 1))) *
      expNeg β (H.hamRegion (cyc N (kbar k j + 1) (k j - 1))))

/-- `Δ_j = G_j - G'_j` (before Eq. (A7)). -/
def DeltaOp (H : RingHam N r) (β : ℝ) (m : ℕ) (k : ℕ → ℤ) (τ : Fin N → Matrix (Fin 2) (Fin 2) ℂ)
    (j : ℕ) : Op N :=
  Gop H β k τ j - Gprime H β m k j

/-- For the superblock `S = {s₀+1, …, s₀+L}` and `j₀ ∈ S`:
`R = G'_{j₀} ⊗ ⨂_{j ∈ S, j ≠ j₀} G_j` (before Eq. (A8)). -/
def Rop (H : RingHam N r) (β : ℝ) (m : ℕ) (k : ℕ → ℤ) (τ : Fin N → Matrix (Fin 2) (Fin 2) ℂ)
    (s₀ L j₀ : ℕ) : Op N :=
  Gprime H β m k j₀ *
    lprod (fun j => if j = j₀ then (1 : Op N) else Gop H β k τ j) (s₀ + 1) L

end GibbsBlockSep


