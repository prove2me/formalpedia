-- Prove2me | solution 1 for TunnellMap.orthogonalFrameExec_span_unique
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:15:27.998129+00:00
-- url     : https://prove2.me/submissions/cf23871e-3800-4295-b396-f77cb826b494

import Definitions.hex_33.hex_8f.Def_TunnellMap_OrthogonalFrameExistence
import Definitions.hex_be.hex_72.Def_TunnellMap_DeterministicFrame
import Theorems.hex_dc.hex_95.Thm_TunnellMap_frame_span_unique

set_option autoImplicit true
open TunnellMap
variable {p : Triple}
namespace TunnellMap
theorem _root_.solution (hp : tripleGCD p = 1) {r : Triple}
    (hr : dot p r = 0) :
    ∃! ab : ℤ × ℤ, r = span2 ab.1 ab.2 (frameE₁ p) (frameE₂ p) :=
  frame_span_unique (orthogonalFrameExec p hp) hr
end TunnellMap
