-- Prove2me | Definitions.hex_78.hex_64.Def_SpecBeyondKW_RelErr
-- name    : SpecBeyondKW_RelErr
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:28:11.745683+00:00
-- url     : https://prove2.me/theorems/7864b3c9-8a37-5d31-8583-dcb407ab0576
-- title:
--   The relative error bound (the event of Theorem 4.8)
-- statement:
--   $\mathrm{RelErr}_C(\rho,\hat\rho,n)$: for every unit $|w\rangle\in\mathbb C^d$, $|\langle w|(\hat\rho-\rho)|w\rangle|\le C\sqrt{(d/n)(\langle w|\rho|w\rangle+d/n)}$.
-- source:
--   Pelecanos, Spilecki, Tang, Wright, The Keyl–Werner algorithm is not optimal for spectrum estimation, arXiv:2607.27117v1, Theorem 4.8, p. 30 (PDF 30)

import Mathlib
import Definitions.hex_0a.hex_5c.Def_SpecBeyondKW_Basic

noncomputable section

open Matrix

namespace SpecBeyondKW

/-- **The relative error bound with constant `C`** (the event of Theorem 4.8, p. 30; "the relative
error bound holds", pp. 33, 39, 49–54): for all pure states `|w⟩ ∈ ℂ^d`,
`|⟨w|(ρ̂ − ρ)|w⟩| ≤ C · √((d/n) · (⟨w|ρ|w⟩ + d/n))`. -/
def RelErr (C : ℝ) {d : ℕ} (n : ℕ) (ρ ρhat : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ w : Fin d → ℂ, IsUnitVec w →
    |expect (ρhat - ρ) w| ≤ C * Real.sqrt ((d / n : ℝ) * (expect ρ w + d / n))

end SpecBeyondKW


