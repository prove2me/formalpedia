-- Prove2me | solution 3 for Formalism.GM.gammaIntegralityLemmas.tieF_eq_FT
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:05:45.869433+00:00
-- url     : https://prove2.me/submissions/3d5365a8-32f9-4b14-9455-7a65514cc06f

import Definitions.hex_03.hex_f9.Def_Formalism_MahlerMeasure_GamInt
import Mathlib
import Definitions.hex_93.hex_dc.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_GamInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.GM Formalism.GM.gammaIntegralityLemmas
open MvPolynomial Finset
variable {p : ℕ} [hp : Fact p.Prime]
variable {σ : Type} [DecidableEq σ] {r : ℕ} (w e : Fin r → σ)
theorem solution : Formalism.GM.tieF w e = (FT (p := p) w e Finset.univ) := by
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
  | (try unfold Finset.univ; first | rfl | ring | abel | norm_num | simp_all | grind)
