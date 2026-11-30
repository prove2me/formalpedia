-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.Alc.alcove_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:16:07.874703+00:00
-- url     : https://prove2.me/submissions/0a071417-deb5-4973-9e7d-af576d8a32ec

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_95.hex_84.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLb
import Definitions.hex_db.hex_88.Def_Formalism_SharpRestriction_GlobalSchurBounds_AlcoveOf
import Theorems.hex_a3.hex_ac.Thm_Formalism_MainNotions_GlobalTheoryTheory_Alc_nums
import Theorems.hex_5c.hex_74.Thm_Formalism_MainNotions_GlobalTheoryTheory_Alc_entry_bd
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.MainNotions.GlobalTheoryTheory.Alc
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.MainNotions.GlobalTheoryTheory.Alc
theorem _root_.solution {D : D7} {L : SizeData₂ D} {Cn cL : ℝ} (hcL : 1 ≤ cL) (hN : J.NumsL D L Cn cL) (hW : J.WtsL D L Cn)
    (hT : L.TuGe) (hm : 4 ≤ D.R.m) (u : D.what₂.Word) : product_first_zeroth_parts.Alcove D u := by
  intro j hj τ a b
  obtain ⟨s1, s2, s3, _, _, _, _⟩ := nums hcL u hN
  have hx1 := L.sc.one_lt_alt
  have hb24 : 24 ≤ L.sc.b := by linarith
  have hb1 : 1 ≤ L.sc.b := by linarith
  have hb'0 : 0 ≤ L.sc.b' := by linarith
  have hb2 : L.sc.b ^ 2 ≤ ((D.mem u).A.T : ℝ) := by
    refine le_trans ?_ (hT u)
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le hb1 ?_
    have : (4 : ℝ) ≤ D.R.m := by exact_mod_cast hm
    push_cast
    linarith
  have hbb : L.sc.b ^ 2 = L.sc.b * L.sc.b := sq _
  have h24 : 24 * L.sc.b ≤ L.sc.b * L.sc.b := mul_le_mul_of_nonneg_right hb24 (by linarith)
  have h8 : 24 * L.sc.x * L.sc.b ≤ L.sc.b * L.sc.b := mul_le_mul_of_nonneg_right (s1.trans s2) (by linarith)
  have hq : L.sc.b' * L.sc.b' ≤ L.sc.b * L.sc.b := mul_le_mul s2 s2 hb'0 (by linarith)
  have hNj : (D.R.N j : ℝ) ≤ D.R.N D.R.m := by
    have : D.R.N j ≤ D.R.N D.R.m := by
      have := Nat.mul_le_mul_right (D.R.t + 1) hj
      unfold Ranks.N; omega
    exact_mod_cast this
  have ea := (entry_bd hcL hN hW u τ j hj a).2
  have eb := (entry_bd hcL hN hW u τ j hj b).1
  have : (2 * (((((D.fm u).lam j τ).w a : ℤ) : ℝ) - ((((D.fm u).lam j τ).w b : ℤ) : ℝ) + (D.R.N j : ℝ))) < ((D.mem u).A.T : ℝ) := by
    nlinarith
  exact_mod_cast this
end Formalism.MainNotions.GlobalTheoryTheory.Alc
