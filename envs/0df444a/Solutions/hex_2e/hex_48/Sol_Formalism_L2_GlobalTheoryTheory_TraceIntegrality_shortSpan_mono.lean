-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.shortSpan_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:39:16.809381+00:00
-- url     : https://prove2.me/submissions/27065b51-88d4-4529-b610-7e9f8d9780a8

import Definitions.hex_12.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLemTMain
import Definitions.hex_b6.hex_0a.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PShortSpan
import Definitions.hex_57.hex_f7.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PShortFrame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution (S : HSpace E) (q : ℕ) {ρ ρ' : ℝ} (h : ShortSpan S q ρ) (hle : ρ ≤ ρ') :
    ShortSpan S q ρ' := by
  intro L hL hq
  rw [eq_top_iff, ← h L hL hq]
  exact Submodule.span_mono fun x hx ↦ ⟨hx.1, hx.2.trans hle⟩
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
