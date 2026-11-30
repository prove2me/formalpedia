-- Prove2me | Definitions.hex_d4.hex_d5.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_EquivariantCalculus_ImportsAlt
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_EquivariantCalculus_ImportsAlt
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T15:44:50.113293+00:00
-- url     : https://prove2.me/theorems/d4d52b37-5280-5b42-b581-d87272e9cd0c
-- title:
--   Imports Alt
-- statement:
--   Definitions and structural lemmas for Imports Alt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/EquivariantCalculus/ImportsAlt.lean

import Definitions.hex_2c.hex_a0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_EquivariantCalculus_Equi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace
namespace PositivityTheory.RgBcC.Calc2.L
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Calc2
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
def co (Y : Mat n) (p : Bool × Fin n × Fin n) : ℝ := if p.1 then (Y p.2.1 p.2.2).re else (Y p.2.1 p.2.2).im
end PositivityTheory.RgBcC.Calc2.L


