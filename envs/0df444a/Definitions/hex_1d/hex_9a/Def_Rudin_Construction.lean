-- Prove2me | Definitions.hex_1d.hex_9a.Def_Rudin_Construction
-- name    : Rudin_Construction
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:12:01.216473+00:00
-- url     : https://prove2.me/theorems/1d9a0848-6cc0-558b-adbe-495d94b8ebe2
-- title:
--   Rudin's transfinite construction of M
-- statement:
--   Given a `RudinContinuum` and an enumeration of its targets, defines one induction step (`step`, any successor data meeting the specification), the data $(A_\beta, Z_\beta, \mathcal K_\beta)$ at every ordinal $\beta$ (`stage`), and Rudin's set
--   $$M = \bigcup_{\alpha < \omega_1} A_\alpha$$
--   (`M`).
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Construction.lean

import Mathlib
import Definitions.hex_42.hex_50.Def_Rudin_Interface

open Set Metric Topology Cardinal Ordinal Order

namespace Erdos910.Rudin

section Card

variable {X : Type} [MetricSpace X] [TopologicalSpace.SeparableSpace X]

end Card

namespace RudinContinuum

variable {E : Type} [MetricSpace E] (R : RudinContinuum E)

variable {R}

open Classical in
/-- One step of the induction: any successor data satisfying the specification. -/
noncomputable def step (t : R.Tgt) (s : St E) : St E :=
  if h : ∃ s', R.Inv s' ∧ Mono s s' ∧ R.Handled t s s' then Classical.choose h else s

variable (R)

/-- Rudin's data `(A_β, Z_β, 𝒦_β)` for every ordinal `β`. -/
noncomputable def stage (g : Ordinal.{0} → R.Tgt) (o : Ordinal.{0}) : St E :=
  Ordinal.limitRecOn o R.init (fun α s => step (g α) s)
    (fun β _ f => ⟨⋃ α, ⋃ h : α < β, (f α h).A, ⋃ α, ⋃ h : α < β, (f α h).Z,
      ⋃ α, ⋃ h : α < β, (f α h).𝒦⟩)

variable {R} (g : Ordinal.{0} → R.Tgt)

variable (R)

/-- Rudin's set `M = ⋃_{α < ω₁} A_α`. -/
noncomputable def M : Set E := ⋃ α, ⋃ _ : α < ω₁, (R.stage g α).A

variable {R}

variable {g}

end RudinContinuum

end Erdos910.Rudin


