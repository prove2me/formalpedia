-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DInt2.WMaj.be_im
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T15:57:13.399266+00:00
-- url     : https://prove2.me/submissions/e7e1a620-e604-4607-a1a2-fb08f439f7b8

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
theorem solution (h : M22) : (be h).im = h 1 1 := by 
  simp [be]
