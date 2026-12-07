-- Prove2me | Definitions.hex_48.hex_99.Def_ClassicalSimQ_Ccl
-- name    : ClassicalSimQ_Ccl
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:20:03.081655+00:00
-- url     : https://prove2.me/theorems/48991d7c-dbcf-5d23-bbb5-578a8c6ddbf2
-- title:
--   Exact classical communication cost $C_{\mathrm{cl}}(d_Q)$
-- statement:
--   The **exact classical communication cost** of $d_Q$-dimensional quantum communication is
--   $$
--   C_{\mathrm{cl}}(d_Q)=\inf\{d_C\in\mathbb N:\ \text{an exact classical simulation (Definition A.1) with message dimension } d_C \text{ exists}\},
--   $$
--   with $C_{\mathrm{cl}}(d_Q)=\infty$ when no finite $d_C$ works.
--
--   It is the quantity bounded in the mission's main results: $C_{\mathrm{cl}}(d_Q)=\infty$ for $d_Q\ge4$ (Theorem B.1) and $C_{\mathrm{cl}}(3)<2^{357}$ (Theorem D.1).
--
--   **Formalization Note** The value is in $\mathbb N_\infty$ (`ℕ∞`), where the infimum of the empty set is $\top=\infty$, exactly the source's convention.
-- source:
--   de Gois, Santos & Vieira, Quantum communication and Bell nonlocality require infinite classical communication to simulate, arXiv:2609.04182v1, Eq. (66), p. 16 (also Eq. (4), p. 3)

import Mathlib
import Definitions.hex_d8.hex_85.Def_ClassicalSimQ_Sim

namespace ClassicalSimQ

universe u

/-- The **exact classical communication cost** of `dQ`-dimensional quantum communication
(de Gois, Santos and Vieira, arXiv:2609.04182v1, Eq. (66), p. 16; Eq. (4), p. 3):
`C_cl(d_Q) = inf {d_C ∈ ℕ : an exact classical simulation with message dimension d_C exists}`,
with `C_cl(d_Q) = ∞` if no finite `d_C` works.

**Formalization Note.** The value lies in `ℕ∞`; the infimum of the empty set is `⊤ = ∞`, which
is exactly the source's convention. Simulations are those of `Sim` (Definition A.1) with shared
randomness in universe `u`. -/
noncomputable def Ccl (dQ : ℕ) : ℕ∞ :=
  sInf {x : ℕ∞ | ∃ dC : ℕ, (dC : ℕ∞) = x ∧ Sim.{u} dQ dC}

end ClassicalSimQ


