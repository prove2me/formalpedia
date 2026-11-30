-- Prove2me | Definitions.hex_88.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_FlipDecomposition_OccurrenceOfWalk
-- name    : Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_FlipDecomposition_OccurrenceOfWalk
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-30T14:32:33.961528+00:00
-- url     : https://prove2.me/theorems/88410060-64c8-5491-8b9a-542ec12b2541
-- title:
--   Occurrence Of Walk
-- statement:
--   Definitions and structural lemmas for Occurrence Of Walk, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/FlipDecomposition/OccurrenceOfWalk.lean

import Definitions.hex_62.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_FlipDecomposition_FlipDecAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
namespace PositivityTheory.RgHe.Dec
open Formalism.REAL Formalism.MainNotions.S PositivityTheory.UnitaryDecomposition
variable {n : ℕ}
def shL (lam : Fin (n + 1) → ℝ) (b : Fin (n + 1) ⊕ Fin n → ℕ) : Fin (n + 1) → ℝ := lam + fun i => (b (Sum.inl i) : ℝ)
def shM (mu : Fin n → ℝ) (b : Fin (n + 1) ⊕ Fin n → ℕ) : Fin n → ℝ := mu + fun j => (b (Sum.inr j) : ℝ)
def Mono (lam : Fin (n + 1) → ℝ) (mu : Fin n → ℝ) (b : Fin (n + 1) ⊕ Fin n → ℕ) : Prop :=
  ∀ x y, Sum.elim lam mu x ≤ Sum.elim lam mu y → b x ≤ b y
section Step
variable {lam : Fin (n + 1) → ℝ} {mu : Fin n → ℝ} (hl : Formalism.QuantumDeterminants.IsHCParam lam) (hm : Formalism.QuantumDeterminants.IsHCParam mu)
  {b : Fin (n + 1) ⊕ Fin n → ℕ} (hb : Mono lam mu b) {x : Fin (n + 1) ⊕ Fin n} (hx : 0 < b x)
  (hmin : ∀ y, 0 < b y → Sum.elim lam mu x ≤ Sum.elim lam mu y)
include hl hm hb hx hmin
end Step
end PositivityTheory.RgHe.Dec


