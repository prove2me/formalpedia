-- Prove2me | solution 1 for GlobalTheory.Diag.PG.glob_relabelRec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T17:53:31.788799+00:00
-- url     : https://prove2.me/submissions/b792fd4e-bdce-42be-9112-b9797787ef70

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_e0.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SecondLabelsNonempty
import Definitions.hex_12.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OneScaleDatumRelabelRec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Diag GlobalTheory.Diag.PG
open Formalism.BasicNotions
variable {D : D7} {Lw : ℕ} {h : 2 ≤ Lw}
namespace GlobalTheory.Diag.PG
theorem _root_.solution {x eps CD Cg CT : ℝ} : Glob (relabelRec D Lw h) x eps CD Cg CT ↔ Glob D x eps CD Cg CT :=
  ⟨fun G => ⟨G.1, G.2, G.3, G.4, G.5, G.6, G.7⟩, fun G => ⟨G.1, G.2, G.3, G.4, G.5, G.6, G.7⟩⟩
end GlobalTheory.Diag.PG
