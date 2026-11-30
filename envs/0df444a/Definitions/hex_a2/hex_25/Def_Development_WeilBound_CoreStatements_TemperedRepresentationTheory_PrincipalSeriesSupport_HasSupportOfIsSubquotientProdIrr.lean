-- Prove2me | Definitions.hex_a2.hex_25.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PrincipalSeriesSupport_HasSupportOfIsSubquotientProdIrr
-- name    : Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PrincipalSeriesSupport_HasSupportOfIsSubquotientProdIrr
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T06:12:30.924605+00:00
-- url     : https://prove2.me/theorems/a2252454-9dc6-5bb0-ad54-c72e5b9b7aff
-- title:
--   Has Support Of Is Subquotient Prod Irr
-- statement:
--   Definitions and structural lemmas for Has Support Of Is Subquotient Prod Irr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/PrincipalSeriesSupport/HasSupportOfIsSubquotientProdIrr.lean

import Mathlib
import Definitions.hex_65.hex_96.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PrincipalSeriesSupport_PrinSeriesWord
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult GlobalTheory.SmGL.MultiIrr GlobalTheory.LocGL.SupportRing
namespace Ysupp
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V : Type} [AddCommGroup V] [Module ℂ V]
end Ysupp


