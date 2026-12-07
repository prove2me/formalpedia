-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DInt2.WMaj.al_im
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T15:57:14.665482+00:00
-- url     : https://prove2.me/submissions/82c9d118-d087-47b2-b049-57aaf056a1ff

import Mathlib
import Definitions.hex_38.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Qf
import Definitions.hex_92.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightVectorExplicitFormula
import Definitions.hex_bd.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightMajorantBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ad3.LR Ad3.LR.DTr GlobalTheory.CompanionTheory.DInt2
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DInt2 GlobalTheory.CompanionTheory.DInt2.WMaj
theorem solution (h : M22) : (al h).im = h 1 0 := by 
  simp [al]
