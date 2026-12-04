-- Prove2me | solution 1 for Formalism.L2.DIV.Cons.two_r_sq_le_b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T16:31:42.13415+00:00
-- url     : https://prove2.me/submissions/d3b565be-2824-4bfb-96de-2118ef71df5b

import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Definitions.hex_9c.hex_ce.Def_Formalism_LocalToGlobal_Divisibility_ZscOfNum
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_65.hex_1f.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_GZeroLogBound
import Definitions.hex_54.hex_a0.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityConstruction_RBLam
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_64.hex_91.Thm_GZeroLogBound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.Cons
open Formalism.L2.DIV
variable {D : D7}
namespace Formalism.L2.DIV.Cons
theorem _root_.solution (L : SizeData₂ D) (hSC : SizeCond L) : 2 * (D.R.r : ℝ) ^ 2 ≤ L.sc.b := by
  have hq : (1 : ℝ) ≤ D.host.q := by exact_mod_cast D.host.hyp.1.one_lt.le
  have hd : (1 : ℝ) ≤ D.host.d := by exact_mod_cast D.host.hyp.2.1.one_lt.le
  have hn : (1 : ℝ) ≤ D.R.n := by
    have : 1 ≤ D.R.n := D.R.ord_pos
    exact_mod_cast this
  have hc1 : (1 : ℝ) ≤ szCond L := by
    unfold szCond
    have h4 : (1 : ℝ) ≤ (D.host.QS : ℝ) := by exact_mod_cast D.host.QS_pos
    have h5 : (1 : ℝ) ≤ (D.host.QS : ℝ) * D.host.q := by nlinarith
    nlinarith
  have hrt : D.R.r + 5 ≤ D.R.t := by
    have := D.R.rank_add_five_le
    unfold Ranks.r
    omega
  have ht5 : (5 : ℝ) ≤ D.R.t := by exact_mod_cast (by omega : 5 ≤ D.R.t)
  have hrt' : (D.R.r : ℝ) ≤ D.R.t := by exact_mod_cast (by omega : D.R.r ≤ D.R.t)
  have ht0 : (0 : ℝ) ≤ D.R.t := by linarith
  have hr0 : (0 : ℝ) ≤ D.R.r := Nat.cast_nonneg _

  have hpow : (D.R.t : ℝ) ^ 150 ≤ Real.sqrt L.sc.b := by
    have h1 : (1 : ℝ) ≤ szCond L ^ 36 := one_le_pow₀ hc1
    have h2 : (0 : ℝ) ≤ (D.R.t : ℝ) ^ 150 := pow_nonneg ht0 _
    have := hSC
    unfold SizeCond at this
    nlinarith

  have h2t : 2 * (D.R.t : ℝ) ^ 2 ≤ (D.R.t : ℝ) ^ 150 := by
    have h148 : (2 : ℝ) ≤ (D.R.t : ℝ) ^ 148 := by
      calc (2 : ℝ) ≤ 5 := by norm_num
        _ ≤ (D.R.t : ℝ) := ht5
        _ = (D.R.t : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (D.R.t : ℝ) ^ 148 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have : (D.R.t : ℝ) ^ 150 = (D.R.t : ℝ) ^ 2 * (D.R.t : ℝ) ^ 148 := by ring
    rw [this]
    nlinarith [pow_nonneg ht0 2]

  have hb1 : (1 : ℝ) ≤ L.sc.b := by
    unfold Scale.b
    exact Real.one_le_exp (by unfold Scale.L; exact Real.rpow_nonneg (by linarith [L.sc.one_lt_alt]) _)
  have hsq : Real.sqrt L.sc.b ≤ L.sc.b := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have hr2 : (D.R.r : ℝ) ^ 2 ≤ (D.R.t : ℝ) ^ 2 := pow_le_pow_left₀ hr0 hrt' 2
  linarith
end Formalism.L2.DIV.Cons
