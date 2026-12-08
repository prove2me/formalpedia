-- Prove2me | Definitions.hex_d3.hex_62.Def_WitnessExpansion_Qudit
-- name    : WitnessExpansion_Qudit
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:46:44.044228+00:00
-- url     : https://prove2.me/theorems/d362f227-4b7d-5d18-80e5-dab69878beff
-- title:
--   Odd-prime qudit stabilizer theory: Weyl operators, Heisenberg–Weyl and Clifford groups, stabilizer polytope, phase-space point operators, Wigner function, $G_X$
-- statement:
--   $n$ qudits of local dimension $q$ (an odd prime in the theorems), basis $\mathbb Z_q^n$, $d=q^n$, phase space $V=\mathbb Z_q^n\times\mathbb Z_q^n$.
--
--   * `omegaPow q a` $=\omega_q^a$, $\omega_q=e^{2\pi i/q}$; `weylZ z`, `weylX x`: $Z(z)|t\rangle=\omega_q^{z\cdot t}|t\rangle$, $X(x)|t\rangle=|t+x\rangle$; `weylT z x` $=T_{z,x}=\omega_q^{-2^{-1}z\cdot x}Z(z)X(x)$ (38).
--   * `hwSet n q` $=\mathcal P_{n,q}=\{\omega_q^aT_{z,x}\}$ (39); `cliffordQ n q` $=\mathrm{Cl}_{n,q}=\{U\in U(d)\mid U\mathcal P_{n,q}U^\dagger=\mathcal P_{n,q}\}$, the normalizer (40).
--   * `stabPureQ n q` $=\Sigma_{n,q}=\{U|0^n\rangle\langle0^n|U^\dagger\mid U\in\mathrm{Cl}_{n,q}\}$ (41), `stabQ n q` $=\mathrm{STAB}_{n,q}=\mathrm{Conv}(\Sigma_{n,q})$ (42).
--   * `symp u v` $=[u,v]=z_u\cdot x_v-x_u\cdot z_v$ (D2); `pointOp u` $=A_u=d^{-1}\sum_{v\in V}\omega_q^{-[u,v]}T_v^\dagger$ (D8), so $A_{0_{2n}}=d^{-1}\sum_{z,x}T_{z,x}^\dagger$ (44); `wignerSeed n q` $=\tilde A_{0_{2n}}=I-A_{0_{2n}}$ (44).
--   * `wigner ρ u` $=W_\rho(u)=d^{-1}\mathrm{Tr}(A_u\rho)$ (46)/(D7).
--   * `shiftGroup n q` $=G_X=\{X(x)\mid x\in\mathbb Z_q^n\}$ (49).
--
--   **Formalization Note.** The Clifford group contains all global phases; it is compact and its normalized Haar measure is used. $G_X$ is finite, so its Haar measure is the uniform average.
-- source:
--   arXiv:2606.27105v1, Section V, Eqs. (38)-(49), pp. 8-9; Appendix D, Eqs. (D1)-(D8), p. 34

import Mathlib
import Definitions.hex_c0.hex_7a.Def_WitnessExpansion_Framework

set_option autoImplicit false

open Matrix MeasureTheory
open scoped ComplexOrder

noncomputable section

/-!
# Qudit magic for an odd prime local dimension (Section V and Appendix D)

arXiv:2606.27105v1, Section V, Eqs. (38)-(50), pp. 8-9; Appendix D, Eqs. (D1)-(D8), p. 34.

`n` qudits of local dimension `q` (an odd prime in every theorem): the computational basis is
`Fin n → ZMod q` (`|t⟩`, `t ∈ Z_q^n`), `d = q^n`. Phase space is `V = Z_q^n × Z_q^n`, a point
`u = (z, x)`.

* `omegaPow q a = ω_q^a` with `ω_q = e^{2πi/q}` and `a ∈ Z_q`.
* `weylZ z`, `weylX x`: `Z(z)|t⟩ = ω_q^{z·t}|t⟩`, `X(x)|t⟩ = |t + x⟩` (38).
* `weylT z x = ω_q^{−2⁻¹ z·x} Z(z) X(x)` (38), `2⁻¹` the inverse of `2` in `Z_q`.
* `hwSet n q` is the Heisenberg–Weyl group `P_{n,q} = {ω^a T_{z,x}}` (39), as unitaries.
* `cliffordQ n q` is the Clifford group `Cl_{n,q} = {U ∈ U(d) | U P_{n,q} U† = P_{n,q}}` (40), the
  normalizer of `P_{n,q}` in `U(d)` (it contains all global phases).
* `stabPureQ n q` is `Σ_{n,q} = {U|0^n⟩⟨0^n|U† | U ∈ Cl_{n,q}}` (41) and `stabQ n q` is
  `STAB_{n,q} = Conv(Σ_{n,q})` (42).
* `symp u v = z_u·x_v − x_u·z_v` (D2); `pointOp u = A_u = d⁻¹ Σ_{v∈V} ω^{−[u,v]} T_v†` (D8), which
  at `u = 0_{2n}` is `A_{0_{2n}} = d⁻¹ Σ_{z,x} T_{z,x}†` (44); `wignerSeed = Ã_{0_{2n}} = I − A_{0_{2n}}`
  (44).
* `wigner ρ u = W_ρ(u) = d⁻¹ Tr(A_u ρ)` (46)/(D7) (real part; `A_u` is Hermitian).
* `shiftGroup n q` is `G_X = {X(x) | x ∈ Z_q^n}` (49), a finite subgroup of the Clifford group; its
  Haar measure is the uniform average.
-/

namespace WitnessExpansion

variable {n q : ℕ} [NeZero q]

/-- The qudit register basis `Z_q^n`. -/
abbrev Qudits (n q : ℕ) := Fin n → ZMod q

/-- Phase space `V = Z_q^n × Z_q^n`, points `u = (z, x)`. -/
abbrev PhaseSpace (n q : ℕ) := Qudits n q × Qudits n q

/-- `ω_q^a = e^{2πi a/q}` for `a ∈ Z_q`. -/
def omegaPow (q : ℕ) (a : ZMod q) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℂ) / (q : ℂ)))

/-- The dot product `z·t = Σ_i z_i t_i` in `Z_q`. -/
def zdot (z t : Qudits n q) : ZMod q := ∑ i, z i * t i

/-- `Z(z)|t⟩ = ω_q^{z·t}|t⟩` (Eq. (38)). -/
def weylZ (z : Qudits n q) : Matrix (Qudits n q) (Qudits n q) ℂ :=
  fun s t => if s = t then omegaPow q (zdot z t) else 0

/-- `X(x)|t⟩ = |t + x⟩` (Eq. (38)). -/
def weylX (x : Qudits n q) : Matrix (Qudits n q) (Qudits n q) ℂ :=
  fun s t => if s = t + x then 1 else 0

/-- `T_{z,x} = ω_q^{−2⁻¹ z·x} Z(z) X(x)` (Eq. (38)/(D1)). -/
def weylT (z x : Qudits n q) : Matrix (Qudits n q) (Qudits n q) ℂ :=
  omegaPow q (-(2 : ZMod q)⁻¹ * zdot z x) • (weylZ z * weylX x)

/-- The Heisenberg–Weyl group `P_{n,q} = {ω_q^a T_{z,x} | a ∈ Z_q, z, x ∈ Z_q^n}` (Eq. (39)/(D4)),
as a set of unitaries. -/
def hwSet (n q : ℕ) [NeZero q] : Set (unitaryGroup (Qudits n q) ℂ) :=
  {U | ∃ (a : ZMod q) (z x : Qudits n q),
    (U : Matrix (Qudits n q) (Qudits n q) ℂ) = omegaPow q a • weylT z x}

/-- The qudit Clifford group `Cl_{n,q} = {U ∈ U(d) | U P_{n,q} U† = P_{n,q}}` (Eq. (40)/(D5)). -/
def cliffordQ (n q : ℕ) [NeZero q] : Subgroup (unitaryGroup (Qudits n q) ℂ) :=
  Subgroup.normalizer (hwSet n q)

/-- The computational basis vector `|0^n⟩`. -/
def zeroKet (n q : ℕ) [NeZero q] : Qudits n q → ℂ := fun t => if t = 0 then 1 else 0

/-- The pure stabilizer states `Σ_{n,q} = {U|0^n⟩⟨0^n|U† | U ∈ Cl_{n,q}}` (Eq. (41)). -/
def stabPureQ (n q : ℕ) [NeZero q] : Set (Matrix (Qudits n q) (Qudits n q) ℂ) :=
  {ρ | ∃ U ∈ cliffordQ n q, ρ = (U : Matrix (Qudits n q) (Qudits n q) ℂ) * proj (zeroKet n q) *
      star (U : Matrix (Qudits n q) (Qudits n q) ℂ)}

/-- The stabilizer polytope `STAB_{n,q} = Conv(Σ_{n,q})` (Eq. (42)). -/
def stabQ (n q : ℕ) [NeZero q] : Set (Matrix (Qudits n q) (Qudits n q) ℂ) :=
  convexHull ℝ (stabPureQ n q)

/-- The symplectic form `[u, v] = z_u·x_v − x_u·z_v` (Eq. (D2)). -/
def symp (u v : PhaseSpace n q) : ZMod q := zdot u.1 v.2 - zdot u.2 v.1

/-- The phase-space point operator `A_u = d⁻¹ Σ_{v∈V} ω_q^{−[u,v]} T_v†` (Eq. (D8)); at `u = 0`
this is `A_{0_{2n}} = d⁻¹ Σ_{z,x} T_{z,x}†` (Eq. (44)). -/
def pointOp (u : PhaseSpace n q) : Matrix (Qudits n q) (Qudits n q) ℂ :=
  ((Fintype.card (Qudits n q) : ℂ)⁻¹) •
    ∑ v : PhaseSpace n q, omegaPow q (-(symp u v)) • star (weylT v.1 v.2)

/-- The seed `Ã_{0_{2n}} = I − A_{0_{2n}}` (Eq. (44)). -/
def wignerSeed (n q : ℕ) [NeZero q] : Matrix (Qudits n q) (Qudits n q) ℂ :=
  1 - pointOp (0 : PhaseSpace n q)

/-- The discrete Wigner function `W_ρ(u) = d⁻¹ Tr(A_u ρ)` (Eq. (46)/(D7)). -/
def wigner (ρ : Matrix (Qudits n q) (Qudits n q) ℂ) (u : PhaseSpace n q) : ℝ :=
  ((Fintype.card (Qudits n q) : ℝ)⁻¹) * (pointOp u * ρ).trace.re

/-- The shift subgroup `G_X = {X(x) | x ∈ Z_q^n}` (Eq. (49)), generated by the `X(x)` (which form a
group: `X(x)X(y) = X(x+y)`). -/
def shiftGroup (n q : ℕ) [NeZero q] : Subgroup (unitaryGroup (Qudits n q) ℂ) :=
  Subgroup.closure {U | ∃ x : Qudits n q, (U : Matrix (Qudits n q) (Qudits n q) ℂ) = weylX x}

end WitnessExpansion


