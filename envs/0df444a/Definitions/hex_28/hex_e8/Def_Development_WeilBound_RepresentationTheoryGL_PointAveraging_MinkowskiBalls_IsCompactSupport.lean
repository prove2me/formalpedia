-- Prove2me | Definitions.hex_28.hex_e8.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_IsCompactSupport
-- name    : Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_IsCompactSupport
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T14:49:17.177243+00:00
-- url     : https://prove2.me/theorems/28e82643-3c7f-506a-ba42-c176bafe95d6
-- title:
--   Is Compact Support
-- statement:
--   Definitions and structural lemmas for Is Compact Support, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PointAveraging/MinkowskiBalls/IsCompactSupport.lean

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL ValuativeRel PositivityTheory.Tls2.Ming3
noncomputable section
namespace PositivityTheory.Rg.Ming.BallA
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n r : ℕ}
variable {M : Type} [TopologicalSpace M]
def rep (c : kˣ) (y : Matrix (Fin n) (Fin r) k) : Matrix (Fin n) (Fin r) k :=
  Classical.epsilon (fun z => z ∈ ballM c y)
end PositivityTheory.Rg.Ming.BallA
namespace PositivityTheory.Rg.Ming
end PositivityTheory.Rg.Ming
end


