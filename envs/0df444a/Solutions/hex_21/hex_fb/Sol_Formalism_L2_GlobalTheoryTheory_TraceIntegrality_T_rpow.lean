-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.T_rpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:39:12.25454+00:00
-- url     : https://prove2.me/submissions/372dd92f-33f4-4e48-9cf9-2da8668384c9

import Definitions.hex_12.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLemTMain
import Definitions.hex_b6.hex_0a.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PShortSpan
import Definitions.hex_57.hex_f7.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PShortFrame
import Theorems.hex_68.hex_20.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_one_le_f
import Theorems.hex_61.hex_6a.Thm_Formalism_MainNotions_flipTwoThree_b_finrank_host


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
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution (D : D7) (u : D.what₂.Word) :
    (((Tu D u ^ (2 * D.R.f) : ℕ) : ℝ)) ^ (1 / (finrank ℚ D.host.E : ℝ)) = (Tu D u : ℝ) := by
  rw [Formalism.MainNotions.flipTwoThree.b_finrank_host]
  push_cast
  have hf : (2 * D.R.f : ℕ) ≠ 0 := by
    have := one_le_f D
    omega
  have := Real.pow_rpow_inv_natCast (x := (Tu D u : ℝ)) (by positivity) hf
  rw [one_div]
  push_cast at this
  exact this
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
