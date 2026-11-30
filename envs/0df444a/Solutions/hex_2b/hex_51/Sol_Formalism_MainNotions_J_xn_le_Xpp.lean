-- Prove2me | solution 1 for Formalism.MainNotions.J.xn_le_Xpp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:00:21.307186+00:00
-- url     : https://prove2.me/submissions/aacc9733-d66c-4ef5-9e0a-ccce5eae44d2

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_d0.hex_be.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_DualPl
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Theorems.hex_04.hex_ea.Thm_Formalism_MainNotions_J_Xpp_eq
import Theorems.hex_88.hex_d7.Thm_Formalism_MainNotions_J_one_le_Xp
import Theorems.hex_c0.hex_53.Thm_Formalism_MainNotions_J_n_pos
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Pointwise
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.HN
namespace Formalism.MainNotions.J
theorem _root_.solution (s : Scale) (R : Ranks) : s.x * R.n ≤ s.X'' R.n := by
  have hn := n_pos R
  rw [Xpp_eq s R.n hn]
  have h1 := one_le_Xp s
  have hx : 0 < s.x := by linarith [s.one_lt_alt]
  have h0 : (0 : ℝ) ≤ s.x * R.n := mul_nonneg hx.le (Nat.cast_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_right h1 h0]
end Formalism.MainNotions.J
