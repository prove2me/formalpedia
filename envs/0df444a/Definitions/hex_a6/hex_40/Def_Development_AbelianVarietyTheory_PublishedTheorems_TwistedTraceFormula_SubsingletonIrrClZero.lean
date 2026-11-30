-- Prove2me | Definitions.hex_a6.hex_40.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SubsingletonIrrClZero
-- name    : Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SubsingletonIrrClZero
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T14:15:14.022661+00:00
-- url     : https://prove2.me/theorems/a6409b9a-0d91-5a75-bda6-08fcb0e278aa
-- title:
--   Subsingleton Irr Cl Zero
-- statement:
--   Definitions and structural lemmas for Subsingleton Irr Cl Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/SubsingletonIrrClZero.lean

import Mathlib
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.JHMult
namespace GlobalTheory.SmGL.SegModel
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
example : Unique (SizeMatrix (fun _ : Empty => Empty) (fun _ : Empty => Empty)) :=
  ⟨⟨⟨fun i => i.elim, fun i => i.elim, fun i => i.elim⟩⟩, fun _ => Subtype.ext (funext fun i => i.elim)⟩
end GlobalTheory.SmGL.SegModel


