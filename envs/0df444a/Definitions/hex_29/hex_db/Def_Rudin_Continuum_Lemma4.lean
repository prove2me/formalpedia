-- Prove2me | Definitions.hex_29.hex_db.Def_Rudin_Continuum_Lemma4
-- name    : Rudin_Continuum_Lemma4
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:13:50.958663+00:00
-- url     : https://prove2.me/theorems/29db90e0-901a-51c0-b8f0-0061d402644f
-- title:
--   The construction in the proof of Lemma 4
-- statement:
--   Defines relatively open subsets of $I$ (`RelOpen`), the invariant of the construction, two disjoint relatively open sets (`Inv`), and one step that deals with one more member of the countable family (`step`).
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Lemma4.lean

import Mathlib
import Definitions.hex_1c.hex_df.Def_Rudin_Continuum_Indec

open Set Metric Topology

namespace Erdos910.Rudin

noncomputable section

variable {E : Type} [MetricSpace E]

namespace Lemma4

/-- `X` is open relative to `I`. -/
def RelOpen (I X : Set E) : Prop := ∃ O, IsOpen O ∧ X = I ∩ O

variable {ι : Type*} (c : ι → Set E)

open Classical in
/-- One step: deal with one more member of the family. -/
def step (p : Set E × Set E) : Option ι → Set E × Set E
  | none => p
  | some i =>
    if (c i ∩ p.1).Nonempty then (if (c i ∩ p.2).Nonempty then p else (p.1 ∪ c i, p.2))
    else (p.1, p.2 ∪ c i)

/-- Two disjoint relatively open sets. -/
def Inv (I : Set E) (p : Set E × Set E) : Prop :=
  RelOpen I p.1 ∧ RelOpen I p.2 ∧ Disjoint p.1 p.2

variable {c}

end Lemma4

namespace RudinSeq

variable (Q : RudinSeq E)

end RudinSeq

end

end Erdos910.Rudin


