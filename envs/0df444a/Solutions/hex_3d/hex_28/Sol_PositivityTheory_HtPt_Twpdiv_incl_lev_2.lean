-- Prove2me | solution 2 for PositivityTheory.HtPt.Twpdiv.incl_lev
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:16:49.655761+00:00
-- url     : https://prove2.me/submissions/c78b33bb-1d02-4d7e-a65f-5f53d6d8cd5b

import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_0a.hex_cc.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwpdivHopf
import Definitions.hex_58.hex_b3.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwpdivTate
import Definitions.hex_56.hex_3b.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Twpdiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Twpdiv
open TensorProduct GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup WithConv GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.HT Coalgebra Bialgebra
variable {La : Type} [AddCommGroup La] (p : ℕ)
theorem solution (n : ℕ) (a : La) : incl p n (lev p n a) = lev p (n + 1) (p • a) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
