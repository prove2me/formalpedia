-- Prove2me | Definitions.hex_cf.hex_81.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitaryDualGL_GenericUnitaryDual_PNueq
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_UnitaryDualGL_GenericUnitaryDual_PNueq
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T07:26:43.780632+00:00
-- url     : https://prove2.me/theorems/cf810577-29af-5d52-a28d-9ea13cca611e
-- title:
--   PNueq
-- statement:
--   Definitions and structural lemmas for PNueq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitaryDualGL/GenericUnitaryDual/PNueq.lean

import Mathlib
import Definitions.hex_09.hex_fe.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitaryDualGL_TemperedEigenvalueNorms_AddOneLeOfPrecedes
import Definitions.hex_08.hex_fd.Def_Development_WeilBound_CoreStatements_PublishedTheorems_LanglandsClassification_Bridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel
namespace PositivityTheory.Gud.Pf
section Local
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end Local
end PositivityTheory.Gud.Pf
end


