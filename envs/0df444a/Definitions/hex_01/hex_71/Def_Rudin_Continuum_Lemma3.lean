-- Prove2me | Definitions.hex_01.hex_71.Def_Rudin_Continuum_Lemma3
-- name    : Rudin_Continuum_Lemma3
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:22:36.168923+00:00
-- url     : https://prove2.me/theorems/01717fc7-4e32-5c59-8169-2d97f8ffae13
-- title:
--   The separator T of Lemma 3
-- statement:
--   Defines the region to the left of the leaves, in the coordinates of $U$ (`PD`), and the separating set $T$ as the frontier of its image (`TT`).
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Lemma3.lean

import Mathlib
import Definitions.hex_e2.hex_c1.Def_Rudin_Continuum_L3Step
import Definitions.hex_dc.hex_cb.Def_Rudin_Continuum_Subcontinua

open Set Metric Topology

namespace Erdos910.Rudin

noncomputable section

namespace Plane

open Chains
open RudinSeq (Section)

set_option linter.unusedSectionVars false

section final

variable {A B : Set E} {U : Section Q} {r : ℝ} {Ω : ℕ → ℝ × ℝ} {f : ℕ → St}

/-- The points of the plane, in the coordinates of `U`, to the left of the leaves. -/
def PD (U : Section Q) (r : ℝ) (f : ℕ → St) : Set (ℝ × ℝ) :=
  {p | p ∈ Islice (base planeHomeomorph) (U.k + 1) ∧
    (p.1 < U.i + r ∨ ∃ n, ∃ β ∈ (f n).L, p.1 < β.a ∧ p.2 ∈ β.C)}

/-- The separating set. -/
def TT (U : Section Q) (r : ℝ) (f : ℕ → St) : Set E :=
  closure ((stage U.k).φ '' PD U r f) \ (stage U.k).φ '' PD U r f

variable (hr : 0 < r) (hI : ∀ n, Inv A B U r Ω (f n)) (hR : ∀ n, Rel (f n) (f (n + 1)))
include hr hI hR

end final

end Plane

end

end Erdos910.Rudin


