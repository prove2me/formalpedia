-- Prove2me | Definitions.hex_b2.hex_27.Def_Rudin_Continuum_L3Tools
-- name    : Rudin_Continuum_L3Tools
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:20:17.818176+00:00
-- url     : https://prove2.me/theorems/b2271bc6-723c-5297-9222-ecd77f981cc2
-- title:
--   Property λ for boxes
-- statement:
--   Defines property λ (`Lam A B U β`): the box $\beta$ is in $G(S)$ for some separator $S$ of $I$ missing $A$ such that every section in $G(S)$ meets $B$. Used in Lemma 3.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/L3Tools.lean

import Mathlib
import Definitions.hex_19.hex_e1.Def_Rudin_Continuum_BlockSec

open Set Metric Topology

namespace Erdos910.Rudin

noncomputable section

namespace Plane

open Chains
open RudinSeq (Section)

section tools

variable {U : Section Q}

end tools

/-- **Property λ** for boxes: the box is in `G(S)` for a separating set `S` missing `A` such
that every section in `G(S)` meets `B`. -/
def Lam (A B : Set E) (U : Section Q) (β : Box) : Prop :=
  ∃ S, IsSeparator Q.I S ∧ Disjoint S A ∧ GB U S β ∧ ∀ W ∈ Q.G S, (W.carrier ∩ B).Nonempty

section pbox

variable {U : Section Q}

end pbox

end Plane

end

end Erdos910.Rudin


