-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.disc_rpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:39:14.261489+00:00
-- url     : https://prove2.me/submissions/19d4b2a2-e49a-483a-aaef-da84a4039658

import Definitions.hex_12.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLemTMain
import Definitions.hex_b6.hex_0a.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PShortSpan
import Definitions.hex_57.hex_f7.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PShortFrame
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE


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
theorem _root_.solution (D : D7) :
    (((discr D.host.E).natAbs : ℝ) ^ 2) ^ (1 / (finrank ℚ D.host.E : ℝ)) = (2 * D.host.v) ^ 2 := by
  have h2v : 2 * D.host.v = D.host.rdE := by
    show 2 * (D.host.rdE / 2) = D.host.rdE
    ring
  rw [h2v]
  unfold Formalism.BasicNotions.Host.rdE
  have habs : |(discr D.host.E : ℝ)| = ((discr D.host.E).natAbs : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [habs, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    ← Real.rpow_mul (by positivity)]
  congr 1
  push_cast
  ring
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
