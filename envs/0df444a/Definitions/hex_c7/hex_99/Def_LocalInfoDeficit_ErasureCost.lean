-- Prove2me | Definitions.hex_c7.hex_99.Def_LocalInfoDeficit_ErasureCost
-- name    : LocalInfoDeficit_ErasureCost
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:08:18.488114+00:00
-- url     : https://prove2.me/theorems/c799b6b6-664e-58a4-a508-982ac871f732
-- title:
--   Thermodynamical cost of erasing entanglement $\Delta_{\rm sep}$ (Definition 6)
-- statement:
--   The **thermodynamical cost of erasing entanglement** is
--
--   $$
--   \Delta_{\rm sep}(\rho)=\inf_{\Lambda}\big(S(\Lambda\rho)-S(\rho)\big),
--   $$
--
--   the infimum over the CLOCC protocols $\Lambda$ whose output $\Lambda\rho$ is separable with respect to the final allocation of $\Lambda$ (eq. (22)).
--
--   **Formalization Note** The infimum is taken in `EReal`, so an empty index set gives $+\infty$, not a junk value. For a state the index set is nonempty (dephase everything and send it to one party) and the values are $\ge0$.
-- source:
--   M. Horodecki, P. Horodecki, R. Horodecki, J. Oppenheim, A. Sen(De), U. Sen, B. Synak, Local versus non-local information in quantum information theory: formalism and phenomena, arXiv:quant-ph/0410090v1, Definition 6, eq. (22), p. 13

import Mathlib
import Definitions.hex_35.hex_76.Def_LocalInfoDeficit_CLOCC
import Definitions.hex_8c.hex_e3.Def_LocalInfoDeficit_Separable

open Matrix

namespace LocalInfoDeficit

/-!
# Thermodynamical cost of erasing entanglement `∆sep` (Definition 6)

arXiv:quant-ph/0410090v1, Definition 6, eq. (22), p. 13:
`∆sep(ρ) = inf_P (S(ρ′) − S(ρ))`, the infimum over the CLOCC protocols `P` that transform `ρ` into a
separable output state `ρ′` (separable w.r.t. the protocol's final allocation).

**Formalization Note** The infimum is taken in `EReal`, so an empty index set would give `+∞`
rather than a junk `0`. For a density matrix the set is nonempty (dephase every subsystem and send
it to one party: a state held by one party is separable) and its values are `≥ 0` (unitaries keep
the entropy and dephasing does not lower it).
-/

variable {J : Type} [Fintype J] [DecidableEq J] {P : Type} [Fintype P] [DecidableEq P]

/-- `∆sep(ρ)` (Definition 6, eq. (22)). -/
noncomputable def erasureCost {d : J → ℕ} (own : J → P) (ρ : Matrix (Sp d) (Sp d) ℂ) : EReal :=
  ⨅ l : {l : Protocol P d // l.Valid own ∧ IsSep (l.finalOwn own) (l.run ρ)},
    ((QAlgorithms.vnEntropy (l.1.run ρ) - QAlgorithms.vnEntropy ρ : ℝ) : EReal)

end LocalInfoDeficit


