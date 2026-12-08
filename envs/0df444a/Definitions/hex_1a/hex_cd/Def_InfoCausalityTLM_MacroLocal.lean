-- Prove2me | Definitions.hex_1a.hex_cd.Def_InfoCausalityTLM_MacroLocal
-- name    : InfoCausalityTLM_MacroLocal
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:12:26.872174+00:00
-- url     : https://prove2.me/theorems/1acd6d5a-a944-56e3-ba4a-c3163386eb6b
-- title:
--   Macroscopic locality as the first level $Q^1$ of the NPA hierarchy
-- statement:
--   A behaviour of the simplest Bell scenario is **macroscopically local** if there are reals $u,v$ such that the symmetric $5\times5$ moment matrix indexed by $(1,A_0,A_1,B_0,B_1)$,
--
--   $$
--   \Gamma=\begin{pmatrix}
--   1&\langle a_0\rangle&\langle a_1\rangle&\langle b_0\rangle&\langle b_1\rangle\\
--   \langle a_0\rangle&1&u&\langle a_0b_0\rangle&\langle a_0b_1\rangle\\
--   \langle a_1\rangle&u&1&\langle a_1b_0\rangle&\langle a_1b_1\rangle\\
--   \langle b_0\rangle&\langle a_0b_0\rangle&\langle a_1b_0\rangle&1&v\\
--   \langle b_1\rangle&\langle a_0b_1\rangle&\langle a_1b_1\rangle&v&1
--   \end{pmatrix},
--   $$
--
--   is positive semidefinite, i.e. the behaviour lies in the first level $Q^1$ of the NPA hierarchy.
--
--   **Formalization Note** The paper defines macroscopic locality operationally (coarse-grained measurements on many copies admit a local model in the macroscopic limit, [11]); Navascués and Wunderlich [11] proved that this set equals $Q^1$, which is used as the definition. Real symmetric moment matrices suffice since all prescribed entries are real.
-- source:
--   Gachechiladze and Miklin, Information Causality Characterizes the Set of Quantum Correlations in the Simplest Bell Scenario, arXiv:2609.10508v1, p. 1 (macroscopic locality, [11]) and p. 2

import Mathlib
import Definitions.hex_69.hex_5c.Def_InfoCausalityTLM_Box

/-!
# Macroscopic locality, as the first level `Q¹` of the NPA hierarchy

Gachechiladze and Miklin, arXiv:2609.10508v1, p. 1 ("Macroscopic locality (ML) requires that
coarse-grained measurements on many independent copies admit a local hidden-variable description in
the macroscopic limit [11]") and p. 2. Navascués and Wunderlich [11] proved that the
macroscopically local behaviours are exactly the first level `Q¹` of the NPA hierarchy [13]; that
set is used here as the definition.
-/

namespace InfoCausalityTLM

/-- The level-1 moment matrix with rows and columns indexed by `(1, A₀, A₁, B₀, B₁)` (±1-valued
observables): `Γ_{1,1} = Γ_{A_x,A_x} = Γ_{B_y,B_y} = 1`, `Γ_{1,A_x} = ⟨a_x⟩`, `Γ_{1,B_y} = ⟨b_y⟩`,
`Γ_{A_x,B_y} = ⟨a_x b_y⟩`, and free entries `Γ_{A₀,A₁} = u`, `Γ_{B₀,B₁} = v`. -/
def momentMatrix (P : Behaviour) (u v : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![1, corrA P 0, corrA P 1, corrB P 0, corrB P 1;
     corrA P 0, 1, u, corrAB P 0 0, corrAB P 0 1;
     corrA P 1, u, 1, corrAB P 1 0, corrAB P 1 1;
     corrB P 0, corrAB P 0 0, corrAB P 1 0, 1, v;
     corrB P 1, corrAB P 0 1, corrAB P 1 1, v, 1]

/-- **Macroscopic locality** (`Q¹`): some choice of the free entries `u, v` makes the moment matrix
positive semidefinite. -/
def MacroLocal (P : Behaviour) : Prop :=
  ∃ u v : ℝ, (momentMatrix P u v).PosSemidef

end InfoCausalityTLM


