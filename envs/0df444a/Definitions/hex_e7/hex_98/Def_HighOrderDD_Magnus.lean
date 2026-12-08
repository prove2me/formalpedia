-- Prove2me | Definitions.hex_e7.hex_98.Def_HighOrderDD_Magnus
-- name    : HighOrderDD_Magnus
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:21:11.355467+00:00
-- url     : https://prove2.me/theorems/e7985e0f-e31c-5af9-a5f3-0ac97ad1a00f
-- title:
--   Interaction picture $\widetilde H(t)=e^{iH_0t}\widehat H(t/T)e^{-iH_0t}$ and the Magnus terms $\Omega_1$, $\Omega_2$ in a Banach algebra
-- statement:
--   In a complex Banach algebra $A$ (the bounded operators on $\mathbb C^{2^n}\otimes\mathcal H_B$ are one), for $H_0\in A$ and a toggling-frame interaction $\widehat H:[0,1]\to A$ on normalized time:
--
--   - $\widetilde H(t)=e^{iH_0t}\,\widehat H(t/T)\,e^{-iH_0t}$ (Eqs. (13), (16));
--   - the **first Magnus term** $\Omega_1(T)=-i\int_0^T\widetilde H(t)\,dt$ (Eq. (15));
--   - for any $\widetilde H:\mathbb R\to A$, the **second Magnus term** $\Omega_2(T)=\frac12(-i)^2\int_0^T dt_1\int_0^{t_1}dt_2\,[\widetilde H(t_1),\widetilde H(t_2)]=-\frac12\int_0^T\!\!\int_0^{t_1}[\widetilde H(t_1),\widetilde H(t_2)]\,dt_2\,dt_1$.
--
--   **Formalization Note** The exponential is the power series `NormedSpace.exp`. The paper uses $\Omega_2$ in Eq. (21) without printing its definition; this is the standard second term of the Magnus expansion of $\mathcal T\exp(-i\int\widetilde H)$.
-- source:
--   Kim and Marvian, arXiv:2602.05343v2, End Matter, Eqs. (12)-(16) and (21), pp. 7-8

import Mathlib

set_option autoImplicit false

/-!
The interaction-picture Hamiltonian and the first two Magnus terms (L. Kim and M. Marvian,
*High-order dynamical decoupling in the weak-coupling regime*, arXiv:2602.05343v2, End Matter,
Eqs. (12)-(16) and (21), pp. 7-8), in a complex Banach algebra `A` (the bounded operators on
`ℂ^{2^n} ⊗ H_B` form one).
-/

noncomputable section

open NormedSpace

namespace HighOrderDD

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- `H̃(t) = e^{iH_0t} Ĥ(t/T) e^{-iH_0t}`, the interaction-picture interaction at time `t` built from
the toggling-frame interaction `Ĥ` on normalized time (arXiv:2602.05343v2, Eq. (13) with
Eq. (5), and Eq. (16), pp. 3, 7-8). -/
def interactionPic (H0 : A) (Hhat : ℝ → A) (T t : ℝ) : A :=
  exp ((Complex.I * t) • H0) * Hhat (t / T) * exp ((-(Complex.I * t)) • H0)

/-- The first Magnus term `Ω_1(T) = -i ∫_0^T H̃(t) dt` (arXiv:2602.05343v2, Eq. (15), p. 8). -/
def magnusOne (H0 : A) (Hhat : ℝ → A) (T : ℝ) : A :=
  (-Complex.I) • ∫ t in (0 : ℝ)..T, interactionPic H0 Hhat T t

/-- The second Magnus term of a time-dependent generator `H̃`,
`Ω_2(T) = ½ (-i)² ∫_0^T dt_1 ∫_0^{t_1} dt_2 [H̃(t_1), H̃(t_2)]` (the standard second Magnus term,
used in arXiv:2602.05343v2, Eq. (21), p. 8). -/
def magnusTwo (Ht : ℝ → A) (T : ℝ) : A :=
  (-(1 / 2 : ℂ)) • ∫ t₁ in (0 : ℝ)..T, ∫ t₂ in (0 : ℝ)..t₁, (Ht t₁ * Ht t₂ - Ht t₂ * Ht t₁)

end HighOrderDD


