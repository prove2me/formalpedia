-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.MultiSeg.Rank.dec_eq_word
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:22:59.417563+00:00
-- url     : https://prove2.me/submissions/5619a757-ae40-49af-a571-b3fb80ddf225

import Mathlib
import Definitions.hex_97.hex_0f.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyInterleaving_Interleave
import Definitions.hex_56.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShuffleWeightSquareLengthLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Zc.Comb
open Classical
universe u
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MultiSeg GlobalTheory.CompanionTheory.MultiSeg.Rank
variable {T : Type u}
theorem solution (s : T → T) (Δ : ASeg T) : Δ.dec s = word s Δ.start Δ.len := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
