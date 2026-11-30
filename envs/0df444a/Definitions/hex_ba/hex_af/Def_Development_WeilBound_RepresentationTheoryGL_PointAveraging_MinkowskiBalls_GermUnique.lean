-- Prove2me | Definitions.hex_ba.hex_af.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_GermUnique
-- name    : Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_GermUnique
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T14:49:23.652309+00:00
-- url     : https://prove2.me/theorems/baaf4c5e-21ca-552e-b9b0-2405fcfef6a8
-- title:
--   Germ Unique
-- statement:
--   Definitions and structural lemmas for Germ Unique, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PointAveraging/MinkowskiBalls/GermUnique.lean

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
open scoped Topology Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace PositivityTheory.Rg.Ming.UniqX
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n r : ℕ}
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
end PositivityTheory.Rg.Ming.UniqX
namespace PositivityTheory.Rg.Ming
end PositivityTheory.Rg.Ming
end


