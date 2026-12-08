-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.MultiSeg.Rank.dec_eq_word
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:07:09.171016+00:00
-- url     : https://prove2.me/submissions/6b555f3d-661c-4bc1-9c14-30f2f61a0e78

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold dec; try unfold word; try unfold start; first | rfl | ring | abel | norm_num | simp_all | grind)
