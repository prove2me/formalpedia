-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.msCount_of_frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:27:05.446034+00:00
-- url     : https://prove2.me/submissions/f0aacabb-69c2-4ec9-b96e-5fef9d2451ff

import Definitions.hex_32.hex_b7.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsShort
import Definitions.hex_32.hex_2c.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_CTEqConjTranspose
import Theorems.hex_d2.hex_6c.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_csAt_X
import Theorems.hex_8d.hex_52.Thm_P2M_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_csAt_X__3b4b7e9d9ee4
import Theorems.hex_61.hex_4a.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_msCount_of_short


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Matrix
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution (D : D7) (C₀ : ℝ) (hC : 3 ≤ C₀)
    (h : ∀ u : D.what₂.Word,
      (∀ i ≤ D.R.m, FrameCoordAt D u C₀ (D.sp.X i) (Tu D u ^ (2 * D.R.f)) (D.R.N i)) ∧
      FrameCoordAt D u C₀ D.sp.X' 1 (D.R.N D.R.m - 1)) : MsCount D C₀ :=
  msCount_of_short D C₀ hC fun u =>
    ⟨fun i hi => ⟨((h u).1 i hi).1, csAt_X D i hi, ((h u).1 i hi).2⟩, ⟨(h u).2.1, csAt_X' D, (h u).2.2⟩⟩
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
