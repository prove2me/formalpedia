-- Prove2me | Definitions.hex_ba.hex_f2.Def_Rudin_Continuum_Case2Tools
-- name    : Rudin_Continuum_Case2Tools
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:22:58.321067+00:00
-- url     : https://prove2.me/theorems/baf2433b-f99c-5b0f-af87-64b6a9dc2799
-- title:
--   Crossings
-- statement:
--   Defines a crossing (`Cross Y U P P'`): a horizontal segment of the section $Y$, inside the section $U$, from a point of $P$ to a point of $P'$. Used in Case 2(ii).
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Case2Tools.lean

import Mathlib
import Definitions.hex_01.hex_71.Def_Rudin_Continuum_Lemma3

open Set Metric Topology

namespace Erdos910.Rudin

noncomputable section

section exit

variable {X : Type} [TopologicalSpace X]

end exit

section sep

variable {X : Type} [TopologicalSpace X]

end sep

namespace Plane

open Chains
open RudinSeq (Section)

/-- A horizontal segment of `Y`, inside `U`, from a point of `P` to a point of `P'`. -/
def Cross (Y U : Section Q) (P P' : Set E) : Prop :=
  ∃ t ∈ heights Y, ∃ x₁ x₂ : ℝ, (Y.i : ℝ) < x₁ ∧ x₁ < x₂ ∧ x₂ < Y.j + 1 ∧
    (((stage Y.k).φ (x₁, t) ∈ P ∧ (stage Y.k).φ (x₂, t) ∈ P') ∨
      ((stage Y.k).φ (x₁, t) ∈ P' ∧ (stage Y.k).φ (x₂, t) ∈ P)) ∧
    ∀ x ∈ Icc x₁ x₂, (stage Y.k).φ (x, t) ∈ U.carrier

end Plane

end

end Erdos910.Rudin


