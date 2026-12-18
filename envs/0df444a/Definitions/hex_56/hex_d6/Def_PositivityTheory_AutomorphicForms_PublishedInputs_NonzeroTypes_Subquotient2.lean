-- Prove2me | Definitions.hex_56.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_Subquotient2
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_Subquotient2
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T11:28:21.109611+00:00
-- url     : https://prove2.me/theorems/56d6d120-41f8-567f-8bfd-4d70ff61264d
-- title:
--   Subquotient2
-- statement:
--   Definitions and structural lemmas for Subquotient2, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Subquotient2.lean

import Definitions.hex_ec.hex_7b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_CJDefs
import Definitions.hex_84.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NontrivialOfIrreducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
namespace UpperTheory.TNZ.Grp.Subquotient₂
variable {F H V : Type} [Field F] [Group H] [AddCommGroup V] [Module F V]
end UpperTheory.TNZ.Grp.Subquotient₂
namespace UpperTheory.TNZ.Grp
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end UpperTheory.TNZ.Grp


