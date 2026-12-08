-- Prove2me | solution 3 for GlobalTheory.OriginBox.basePt_inr_inl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:48:37.602677+00:00
-- url     : https://prove2.me/submissions/4290a314-e292-41e6-8ee8-320729af3917

import Mathlib
import Definitions.hex_8c.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AuxiliaryVectorUniformizerExponent
import Definitions.hex_5d.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingCharacterPhaseOriginValuationLeBox
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix
open GlobalTheory.OriginBox GlobalTheory.FunObj GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.RootEx
open GlobalTheory GlobalTheory.OriginBox
variable {k : Type} [Field k] {n n' : Type} {c : ℕ}
theorem solution (x₀ : Matrix n n' k) (l : Fin c) (s : n') : basePt c x₀ (.inr l) (.inl s) = 0 := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold basePt; try unfold inr; try unfold inl; first | rfl | omega | ring | norm_num | simp_all | grind)
