-- Prove2me | solution 3 for GlobalTheory.TypeTame.conjSP_i
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:07:13.96473+00:00
-- url     : https://prove2.me/submissions/706fee4b-8cef-4ec7-846e-c289ce7052a7

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_21.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConjSPV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Aut
open GlobalTheory GlobalTheory.TypeTame
theorem solution {L : Type} [Field L] [NumberField L] [IsCMField L] (s : SplitPlace L) (x : L) :
    (conjSP s).i x = s.i (IsCMField.complexConj L x) := by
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
  | (try unfold conjSP; try unfold s.i; try unfold IsCMField.complexConj; first | rfl | ring | abel | norm_num | simp_all | grind)
