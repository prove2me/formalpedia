-- Prove2me | Definitions.hex_1c.hex_df.Def_Rudin_Continuum_Indec
-- name    : Rudin_Continuum_Indec
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:12:45.041336+00:00
-- url     : https://prove2.me/theorems/1cdf3b1c-5e40-55f4-8a40-0eca65677fc0
-- title:
--   The end points of a chain of a given type
-- statement:
--   Contains the lemma `Chain.IsType.ends`: if a chain $\Gamma$ of 2-cells is of type $(x, y, z)$, then $x$ and $z$ lie in its two end links, $x \in L_0$ and $z \in L_{n-1}$ or the other way round. It is kept as a definition file because a definition elsewhere uses it; it is used in the proof that Rudin's continuum $I$ is indecomposable.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Indec.lean

import Mathlib
import Definitions.hex_3d.hex_5b.Def_Rudin_Continuum_Defs

open Set Metric Topology

namespace Erdos910.Rudin

variable {E : Type} [MetricSpace E]

namespace Chain

variable (Γ : Chain E)

variable {Γ}

theorem IsType.ends {x y z : E} (h : Γ.IsType x y z) :
    (x ∈ Γ.link 0 ∧ z ∈ Γ.link (Γ.len - 1)) ∨ (z ∈ Γ.link 0 ∧ x ∈ Γ.link (Γ.len - 1)) := by
  rcases h.1 with ⟨hx, hz⟩ | ⟨hz, hx⟩
  · exact Or.inl ⟨interior_subset hx, interior_subset hz⟩
  · exact Or.inr ⟨interior_subset hz, interior_subset hx⟩

end Chain

namespace RudinSeq

variable (Q : RudinSeq E)

end RudinSeq

end Erdos910.Rudin


