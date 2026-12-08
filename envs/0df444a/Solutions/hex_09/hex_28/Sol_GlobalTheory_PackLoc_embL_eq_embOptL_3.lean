-- Prove2me | solution 3 for GlobalTheory.PackLoc.embL_eq_embOptL
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:34:24.992737+00:00
-- url     : https://prove2.me/submissions/399c5f03-c5a3-49d5-8b86-f4de18327301

import Mathlib
import Definitions.hex_72.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ProjExists
import Definitions.hex_c2.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EmbLEqEmbOptL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PackLoc
theorem solution {n : ℕ} (e : Option (Fin n) ≃ Fin (n + 1)) (X : Matrix (Fin n) (Fin n) ℂ) :
    GlobalTheory.SepReal.embL e X = embOptL e X := by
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
  | (try unfold GlobalTheory.SepReal.embL; try unfold embOptL; first | rfl | omega | ring | norm_num | simp_all | grind)
