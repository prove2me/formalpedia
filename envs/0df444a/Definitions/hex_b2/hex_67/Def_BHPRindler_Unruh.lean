-- Prove2me | Definitions.hex_b2.hex_67.Def_BHPRindler_Unruh
-- name    : BHPRindler_Unruh
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:49:33.830119+00:00
-- url     : https://prove2.me/theorems/b26709a4-449c-524a-a8bf-24635a0c8530
-- title:
--   The qudit Unruh channel $\mathcal E$ (Definition 11, Eqs. (50)–(52), (74)), its complementary channel and tensor powers, $T_{d,z}$, $\rho_A$, $\rho_C$, $\omega_0$ and the series of (91)
-- statement:
--   Occupation numbers of $d$ modes are tuples $l\in\mathbb N^d$, $|l|=\sum_il_i$. The output space $A=\bigoplus_{k\ge1}\mathrm{Sym}^k(\mathbb C^d)$ has basis the tuples with $|m|\ge1$ (A-block $k$ holds $k$ photons); the environment $C=\bigoplus_{k\ge0}\mathrm{Sym}^k(\mathbb C^d)$ has basis all tuples (C-block $k$, the paper’s $\sigma_C^{(k)}$, holds $k-1$ photons). The input is the $d$-rail space $\mathbb C^d$, $|\psi\rangle=\sum_i\beta_ia_i^\dagger|\mathrm{vac}\rangle$.
--
--   * The isometry $V:\mathbb C^d\to\ell^2(A\otimes C)$ of (50)/(74): $V\,e_i=(1-z)^{(d+1)/2}\sum_I z^{|I|/2}\sqrt{I_i+1}\,|I+e_i\rangle_A|I\rangle_C$.
--   * **Definition 11.** The qudit Unruh channel $\mathcal E(\rho)=\operatorname{Tr}_CV\rho V^\dagger$ (on pure inputs it is (51)–(52)); the complementary channel $\mathcal E_c(\rho)=\operatorname{Tr}_AV\rho V^\dagger$; the tensor powers $\mathcal E^{\otimes n}$ through $V^{\otimes n}$.
--   * $T_{d,z}=\frac1d(1-z)^{d+1}$; $\rho_A=\mathcal E(\pi_A)$, $\rho_C=\mathcal E_c(\pi_A)$ with $\pi_A=I/d$; $\rho_{A'C}=(\mathrm{id}\otimes\mathcal E_c)(\Phi_d)$.
--   * The $k$-th term of (91), $\binom{d+k-1}{k}k z^{k-1}\log_2\frac{d+k-1}{k}$ ($k\ge1$; Lean index $k-1$).
--   * $\omega_0=(1-z)^d(|0\ldots0\rangle\langle0\ldots0|\oplus zI\oplus z^2I\oplus\cdots)$, diagonal with entry $(1-z)^dz^{|I|}$ at $I$; and the embedding $J$ of operators on $A$ into operators on $C$ placing A-block $k$ in C-block $k+1$ (the same tuples).
--
--   **Formalization Note** The channel is defined by its action on the $d$-rail input (the restriction of $U=\bigotimes_iU_{A_iC_i}(r)$ to it, (47)–(50)), not by the two-mode squeezers on the full Fock space. The output is the full countable direct sum; the photon number is never truncated. The printed $T_{d,z}=1/d(1-z)^{d+1}$ is read as $(1/d)(1-z)^{d+1}$, which is what normalizes (86). The published Unruh definitions (Support50.P01) fix $d=2$ and are not reused.
-- source:
--   Brádler, Hayden, Panangaden, Quantum Communication in Rindler Spacetime, arXiv:1007.0997v3, Eqs. (42)–(52) and Definition 11, pp. 16–19; Eq. (74), p. 28; (82)–(83), p. 30; (86), (88), T_d,z, pp. 30–32

import Mathlib
import Definitions.hex_59.hex_a2.Def_BHPRindler_Capacities

open Matrix
open scoped Kronecker ComplexOrder ComplexConjugate

noncomputable section

namespace BHPRindler

/-!
# The qudit Unruh channel and its complementary channel

Brádler, Hayden, Panangaden, *Quantum Communication in Rindler Spacetime*, arXiv:1007.0997v3,
Sec. 3.1–3.2, Eqs. (42)–(52) and Definition 11 (pp. 16–19), Eq. (74) (p. 28), Eqs. (82)–(83)
(p. 30), Eqs. (86), (88) and `T_{d,z}` (pp. 30–32).

* Occupation numbers of `d` bosonic modes are tuples `l : Fin d → ℕ` (`Occ d`); `|l| = ∑ᵢ lᵢ` is
  the photon number. The occupation-number states `|l⟩` with `|l| = k` form the basis of the
  completely symmetric space `Sym^k(ℂ^d)` (dimension `C(d+k−1, k)`).
* The input is the `d`-rail single-photon space `ℂ^d`, `|ψ⟩ = ∑ᵢ βᵢ a_i†|vac⟩` (44), `e_i = |i⟩`.
* The output system `A` (Eve's, or Bob's, Rindler mode) is `⊕_{k≥1} Sym^k(ℂ^d)` with basis the
  tuples with `|m| ≥ 1` (`OutA d`): **A-block `k`** holds `k` photons. The environment `C` is
  `⊕_{k≥0} Sym^k(ℂ^d)` with basis all tuples (`Occ d`): **C-block `k`** (the paper's `σ_C^{(k)}`)
  holds `k − 1` photons, so the tuple `I` lies in C-block `|I| + 1`.
* `z = tanh² r ∈ [0, 1)`, `cosh² r = 1/(1 − z)`.
* Eq. (50)/(74): the input `|ψ⟩` is mapped to
  `|σ⟩_{AC} = (1−z)^{(d+1)/2} ∑_{k≥1} z^{(k−1)/2} ∑_I ∑ᵢ βᵢ √(l_{I,i}+1) |I(i)⟩_A |I⟩_C`, where `I`
  runs over the `(k−1)`-photon tuples and `I(i) = I + e_i`. This linear isometry
  `unruhIso d z : ℂ^d → ℓ²(OutA d × Occ d)` is the restriction of `U = ⊗ᵢ U_{AᵢCᵢ}(r)` (42), (45),
  (47) to the single-photon input with vacuum environment, so (Definition 11)
  `E(ρ) = Tr_C (V ρ V†)` and `E_c(ρ) = Tr_A (V ρ V†)`.
-/

/-- Occupation numbers of `d` modes. -/
abbrev Occ (d : ℕ) := Fin d → ℕ

/-- The photon number `|l| = ∑ᵢ lᵢ`. -/
def photons {d : ℕ} (l : Occ d) : ℕ := ∑ i, l i

/-- Basis of the output space `⊕_{k≥1} Sym^k(ℂ^d)`: occupation tuples with at least one photon. -/
abbrev OutA (d : ℕ) := {l : Occ d // 0 < photons l}

/-- The amplitude `⟨m|_A ⟨I|_C σ⟩` of Eq. (50) without the prefactor
`(1−z)^{(d+1)/2} z^{|I|/2}`: `∑ᵢ βᵢ √(I_i + 1) [m = I + e_i]` (`I(i) = I + e_i`). -/
def amp {d : ℕ} (β : Fin d → ℂ) (m I : Occ d) : ℂ :=
  ∑ i, if m = I + Pi.single i 1 then β i * (Real.sqrt ((I i : ℝ) + 1) : ℂ) else 0

/-- The Stinespring isometry `V : ℂ^d → ℓ²(A ⊗ C)` of the qudit Unruh channel, Eq. (50)/(74):
`V((m, I), i) = (1−z)^{(d+1)/2} z^{|I|/2} √(I_i+1) [m = I + e_i]`
(`1/cosh^{d+1} r = (1−z)^{(d+1)/2}`, `tanh^{k−1} r = z^{(k−1)/2}`, `k − 1 = |I|`). -/
def unruhIso (d : ℕ) (z : ℝ) : Matrix (OutA d × Occ d) (Fin d) ℂ :=
  fun p i =>
    ((Real.sqrt ((1 - z) ^ (d + 1)) * Real.sqrt z ^ photons p.2 : ℝ) : ℂ) *
      amp (Pi.single i 1) p.1.1 p.2

/-- **Definition 11.** The qudit Unruh channel `E(ρ) = Tr_C (V ρ V†)` from operators on `ℂ^d` to
operators on `⊕_{k≥1} Sym^k(ℂ^d)`; on a pure input (44) it is (51)–(52). -/
def unruh (d : ℕ) (z : ℝ) : Matrix (Fin d) (Fin d) ℂ → Matrix (OutA d) (OutA d) ℂ :=
  chanOfIso (unruhIso d z)

/-- The complementary channel `E_c(ρ) = Tr_A (V ρ V†)` of the qudit Unruh channel (p. 8, (82)),
with output on the environment `⊕_{k≥0} Sym^k(ℂ^d)`. -/
def unruhComp (d : ℕ) (z : ℝ) : Matrix (Fin d) (Fin d) ℂ → Matrix (Occ d) (Occ d) ℂ :=
  compOfIso (unruhIso d z)

/-- The tensor powers `E^{⊗n}` of the qudit Unruh channel (Stinespring isometry `V^{⊗n}`). -/
def unruhFam (d : ℕ) (z : ℝ) : ChannelFamily (Fin d) (OutA d) :=
  isoFam (unruhIso d z)

/-- `T_{d,z} = (1/d)(1 − z)^{d+1}` (p. 32; the printed `1/d(1−z)^{d+1}` read as
`(1/d)·(1−z)^{d+1}`, the normalization of (86)). -/
def Tdz (d : ℕ) (z : ℝ) : ℝ := (1 / (d : ℝ)) * (1 - z) ^ (d + 1)

/-- `ρ_A = E(π_A)`, the Unruh channel output of the maximally mixed input `π_A = I/d` (86). -/
def rhoA (d : ℕ) (z : ℝ) : Matrix (OutA d) (OutA d) ℂ := unruh d z (maxMixed (Fin d))

/-- `ρ_C = E_c(π_A)`, the complementary output of the maximally mixed input (88). -/
def rhoC (d : ℕ) (z : ℝ) : Matrix (Occ d) (Occ d) ℂ := unruhComp d z (maxMixed (Fin d))

/-- The state `ρ_{A'C} = (id_{A'} ⊗ E_c)(Φ_d)`: `Φ_d` purifies `π_A` on `A' ⊗ A` with `A' ≅ ℂ^d`. -/
def rhoA'C (d : ℕ) (z : ℝ) : Matrix (Fin d × Occ d) (Fin d × Occ d) ℂ :=
  idTensor (unruhComp d z) (maxEnt (Fin d))

/-- The `k`-th term (paper's index `k + 1 ≥ 1`) of the series of (91)–(92):
`C(d+k, k+1) (k+1) z^k log₂((d+k)/(k+1))`, i.e. `C(d+k'−1, k') k' z^{k'−1} log((d+k'−1)/k')` at
`k' = k + 1`. -/
def unruhTerm (d : ℕ) (z : ℝ) (k : ℕ) : ℝ :=
  ((d + k).choose (k + 1) : ℝ) * ((k : ℝ) + 1) * z ^ k *
    Real.logb 2 (((d : ℝ) + k) / ((k : ℝ) + 1))

/-- The diagonal state `ω₀ = (1−z)^d (|0…0⟩⟨0…0| ⊕ z I ⊕ z² I ⊕ …)` on the environment (p. 30):
the entry at the tuple `I` (C-block `|I|+1`) is `(1−z)^d z^{|I|}`. -/
def omega0 (d : ℕ) (z : ℝ) : Matrix (Occ d) (Occ d) ℂ :=
  Matrix.diagonal fun I => (((1 - z) ^ d * z ^ photons I : ℝ) : ℂ)

/-- The embedding `J` of operators on `A = ⊕_{k≥1} Sym^k` into operators on the environment
`C = ⊕_{k≥0} Sym^k`: A-block `k` (`k` photons) goes to C-block `k + 1` (also `k` photons), i.e.
the same occupation tuples; the vacuum row and column of `C` are zero. -/
def embedAC {d : ℕ} (X : Matrix (OutA d) (OutA d) ℂ) : Matrix (Occ d) (Occ d) ℂ :=
  fun I J => if h : 0 < photons I ∧ 0 < photons J then X ⟨I, h.1⟩ ⟨J, h.2⟩ else 0

end BHPRindler


