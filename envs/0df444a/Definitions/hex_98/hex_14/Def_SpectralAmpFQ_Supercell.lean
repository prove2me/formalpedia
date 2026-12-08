-- Prove2me | Definitions.hex_98.hex_14.Def_SpectralAmpFQ_Supercell
-- name    : SpectralAmpFQ_Supercell
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:30:06.723263+00:00
-- url     : https://prove2.me/theorems/9814412e-59e7-555c-8292-968289e7e1dc
-- title:
--   Cubic supercell of $m^3$ copies of a primitive cell
-- statement:
--   A cubic supercell of $N_c=m^3$ copies ($m$ per axis) of a cubic primitive cell of volume $\Omega$ has volume $\Omega'=m^3\Omega$. For every primitive nucleus $\ell$ and every translation $t\in\{0,\dots,m-1\}^3$ it contains a nucleus of charge $\zeta_\ell$ at $R_\ell+\Omega^{1/3}t$.
-- source:
--   arXiv:2607.15358v1, Appendix A, Eqs. (A14)-(A17), p. 20

import Mathlib
import Definitions.hex_06.hex_8a.Def_SpectralAmpFQ_SOS

set_option autoImplicit false

noncomputable section

/-!
# Cubic supercells of a periodic crystal

arXiv:2607.15358v1, Appendix A, Eqs. (A14)-(A17), p. 20.

A cubic supercell of `N_c = m³` copies (`m` per axis) of a cubic primitive cell of volume `Ω`
has volume `Ω' = m³ Ω` and contains, for every primitive nucleus `ℓ` and every lattice
translation `t ∈ {0, …, m-1}³`, a nucleus of charge `ζ_ℓ` at `R_ℓ + Ω^{1/3} t`.

* `superVol m Ω = m³ Ω`
* `superCharge ζ (ℓ, t) = ζ_ℓ`, `superPos Ω R (ℓ, t) = R_ℓ + Ω^{1/3} t`.
-/

namespace SpectralAmpFQ

/-- Supercell volume `Ω' = m³ Ω`. -/
def superVol (m : ℕ) (Ω : ℝ) : ℝ := (m : ℝ) ^ 3 * Ω

/-- Supercell charges: the copy `(ℓ, t)` of nucleus `ℓ` carries `ζ_ℓ`. -/
def superCharge {L m : ℕ} (ζ : Fin L → ℝ) : Fin L × (Fin 3 → Fin m) → ℝ :=
  fun x => ζ x.1

/-- Supercell positions: the copy `(ℓ, t)` sits at `R_ℓ + Ω^{1/3} t`. -/
def superPos {L m : ℕ} (Ω : ℝ) (R : Fin L → Fin 3 → ℝ) : Fin L × (Fin 3 → Fin m) → Fin 3 → ℝ :=
  fun x w => R x.1 w + cbrtVol Ω * ((x.2 w : ℕ) : ℝ)

end SpectralAmpFQ


