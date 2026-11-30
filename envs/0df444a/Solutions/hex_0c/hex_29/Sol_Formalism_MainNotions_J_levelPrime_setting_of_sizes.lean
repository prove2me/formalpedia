-- Prove2me | solution 1 for Formalism.MainNotions.J.levelPrime_setting_of_sizes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:28:30.349018+00:00
-- url     : https://prove2.me/submissions/c222fc02-7eee-4f28-a038-51dc6b307fa9

import Definitions.hex_5d.hex_5c.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLm
import Definitions.hex_db.hex_88.Def_Formalism_SharpRestriction_GlobalSchurBounds_AlcoveOf
import Definitions.hex_3e.hex_dd.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLo
import Theorems.hex_ea.hex_80.Thm_Formalism_MainNotions_J_nums_basic
import Theorems.hex_9a.hex_39.Thm_Formalism_MainNotions_J_bTop_eq
import Theorems.hex_cd.hex_12.Thm_Formalism_MainNotions_J_amax_le
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_32.hex_13.Thm_Formalism_MainNotions_GlobalTheoryTheory_Alc_alcove_of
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
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions
namespace Formalism.MainNotions.J
theorem _root_.solution {D : D7} {L : SizeData₂ D} {Cn cL : ℝ} (hcL : 3 ≤ cL) (hN : NumsL D L Cn cL) (hW : WtsL D L Cn)
    (hT : L.TuGe) (hm : 4 ≤ D.R.m) (u : D.what₂.Word) : product_first_zeroth_parts.HidaSetting D u := by
  obtain ⟨_, s2, s3, s4, s5⟩ := nums_basic (by linarith) u hN
  have hx1 := L.sc.one_lt_alt
  have hb24 : 24 ≤ L.sc.b := by linarith
  have hb1 : 1 ≤ L.sc.b := by linarith
  have hbb : L.sc.b ^ 2 = L.sc.b * L.sc.b := sq _
  have h24 : 24 * L.sc.b ≤ L.sc.b * L.sc.b := mul_le_mul_of_nonneg_right hb24 (by linarith)
  have hb2 : L.sc.b ^ 2 ≤ ((D.mem u).A.T : ℝ) := by
    refine le_trans ?_ (hT u)
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le hb1 ?_
    have : (4 : ℝ) ≤ D.R.m := by exact_mod_cast hm
    push_cast
    linarith
  refine ⟨?_, ⟨?_, GlobalTheoryTheory.Alc.alcove_of (by linarith) hN hW hT hm u⟩, fun τ hτ => ?_⟩
  · have hf : (D.R.f : ℝ) ≤ D.R.N D.R.m := by
      have h1 := D.R.f_le_k
      have : D.R.f ≤ D.R.N D.R.m := by unfold Ranks.f Ranks.n Ranks.N; omega
      exact_mod_cast this
    have hf0 : (0 : ℝ) ≤ D.R.f := Nat.cast_nonneg _
    have hN0 : (0 : ℝ) ≤ D.R.N D.R.m := Nat.cast_nonneg _
    have h3 : 3 * (D.R.N D.R.m : ℝ) ≤ L.sc.b := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, n11, _⟩ := hN u
      have hL1 : 1 ≤ L.sc.L := Real.one_le_rpow L.sc.one_lt_alt.le L.sc.eps_pos.le
      have hT0 : 0 ≤ Real.log ((flipTwoThree.Tu D u : ℕ) : ℝ) := Real.log_natCast_nonneg _
      have h1 : (D.R.N D.R.m : ℝ) * 3 ≤ (D.R.N D.R.m : ℝ) * (cL * L.sc.L) :=
        mul_le_mul_of_nonneg_left (by nlinarith) hN0
      linarith
    have hfN : (D.R.f : ℝ) * D.R.N D.R.m ≤ (D.R.N D.R.m : ℝ) * D.R.N D.R.m := mul_le_mul_of_nonneg_right hf hN0
    have h9 : (3 * (D.R.N D.R.m : ℝ)) * (3 * (D.R.N D.R.m : ℝ)) ≤ L.sc.b * L.sc.b :=
      mul_le_mul h3 h3 (by linarith) (by linarith)
    have : (2 * D.R.f * D.R.N D.R.m + 1 : ℝ) < ((D.mem u).A.T : ℝ) := by nlinarith
    exact_mod_cast this
  · have h1 := amax_le hW u
    have ha : L.sc.a = L.sc.x * L.sc.b := rfl
    have h8 : 24 * L.sc.x * L.sc.b ≤ L.sc.b * L.sc.b := mul_le_mul_of_nonneg_right (s5.trans s4) (by linarith)
    have : (4 * (product_first_zeroth_parts.amax D u : ℝ)) < ((D.mem u).A.T : ℝ) := by nlinarith
    exact_mod_cast this
  · have hTp : flipTwoThree.IsTop D τ := (Finset.mem_filter.1 hτ).2
    obtain ⟨_, w2, _⟩ := hW u τ
    have e3 := (w2 hTp).2.2.1
    have : (0 : ℝ) ≤ ((D.fm u).bTop τ : ℤ) := by rw [bTop_eq]; linarith
    exact_mod_cast this
end Formalism.MainNotions.J
