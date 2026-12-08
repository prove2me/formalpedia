-- Prove2me | Definitions.hex_b1.hex_a4.Def_LocalInfoDeficit_Deficit
-- name    : LocalInfoDeficit_Deficit
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:08:20.316478+00:00
-- url     : https://prove2.me/theorems/b1a4d3d0-c5a0-5bcb-aa34-7047ed23afa5
-- title:
--   Localisable information $I_l$ and quantum deficit $\Delta=I-I_l$ (Definitions 3-4)
-- statement:
--   The **localisable information** of a state $\rho$ is
--
--   $$
--   I_l(\rho)=\sup_{\Lambda\in\mathrm{CLOCC}}\sum_X I\big((\Lambda\rho)_X\big),
--   $$
--
--   the reduced states taken with respect to the final allocation of $\Lambda$ (eq. (8)). The **quantum deficit** is $\Delta(\rho)=I(\rho)-I_l(\rho)$ (eq. (10)). Since $\sum_X\log_2\dim\mathcal H_X=\log_2D$ for every allocation, $\Delta(\rho)=\inf_\Lambda\sum_XS((\Lambda\rho)_X)-S(\rho)$ (eq. (11)). Both depend on the configuration, not only on the state (p. 8).
--
--   **Formalization Note** The supremum is a real `⨆` over the valid protocols. The empty protocol is valid, and for a density matrix every value is at most $\log_2D$, so the supremum is a genuine least upper bound.
-- source:
--   M. Horodecki, P. Horodecki, R. Horodecki, J. Oppenheim, A. Sen(De), U. Sen, B. Synak, Local versus non-local information in quantum information theory: formalism and phenomena, arXiv:quant-ph/0410090v1, Definitions 3-4, eqs. (8)-(11), p. 8

import Mathlib
import Definitions.hex_35.hex_76.Def_LocalInfoDeficit_CLOCC

open Matrix

namespace LocalInfoDeficit

/-!
# Localisable information and quantum deficit (Definitions 3-4)

arXiv:quant-ph/0410090v1, Definition 3 (eq. (8)) and Definition 4 (eqs. (10)-(11)), p. 8.

* `localisable own ρ = Il(ρ) = sup_Λ Σ_X I((Λρ)_X)`, the supremum over valid CLOCC protocols `Λ`
  of the local information of the final state with respect to the final allocation (eq. (8)).
* `deficit own ρ = ∆(ρ) = I(ρ) − Il(ρ)` (eq. (10)); since `Σ_X log₂ dim H_X = log₂ D` for every
  allocation this is `inf_Λ Σ_X S((Λρ)_X) − S(ρ)` (eq. (11)).

Both depend on the configuration (dimensions and allocation), not only on the state (p. 8).

**Formalization Note** The supremum is Mathlib's real `⨆` over the valid protocols. The empty
protocol is valid, so the index set is nonempty; for a density matrix `ρ` every value is at most
`log₂ D` (the reduced states of `Λρ` are density matrices, whose entropies are `≥ 0`), so the
supremum is a genuine least upper bound and no junk value occurs.
-/

variable {J : Type} [Fintype J] [DecidableEq J] {P : Type} [Fintype P] [DecidableEq P]

/-- The localisable information `Il(ρ)` (Definition 3, eq. (8)). -/
noncomputable def localisable {d : J → ℕ} (own : J → P) (ρ : Matrix (Sp d) (Sp d) ℂ) : ℝ :=
  ⨆ l : {l : Protocol P d // l.Valid own}, localInfo (l.1.finalOwn own) (l.1.run ρ)

/-- The quantum deficit `∆(ρ) = I(ρ) − Il(ρ)` (Definition 4, eq. (10)). -/
noncomputable def deficit {d : J → ℕ} (own : J → P) (ρ : Matrix (Sp d) (Sp d) ℂ) : ℝ :=
  information ρ - localisable own ρ

end LocalInfoDeficit


