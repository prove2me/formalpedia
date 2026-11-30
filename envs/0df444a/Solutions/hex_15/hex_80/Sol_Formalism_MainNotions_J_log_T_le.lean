-- Prove2me | solution 1 for Formalism.MainNotions.J.log_T_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:02:31.41471+00:00
-- url     : https://prove2.me/submissions/fa1bd6ba-1954-4ad8-95d8-240ef9ed1345

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_d0.hex_be.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_DualPl
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Theorems.hex_51.hex_b1.Thm_Formalism_MainNotions_J_scale_rpow_le_self_of_le_one
import Theorems.hex_2b.hex_51.Thm_Formalism_MainNotions_J_xn_le_Xpp
import Theorems.hex_a4.hex_87.Thm_Formalism_MainNotions_J_th_bounds
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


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
variable {D : D7} (L : SizeData₂ D)
namespace Formalism.MainNotions.J
theorem _root_.solution (hT : SizeTu L) (u : D.what₂.Word) :
    Real.log ((D.mem u).A.T : ℝ) ≤ 2 * L.sc.X'' D.R.n := by
  unfold SizeTu at hT
  have hx : 0 < L.sc.x := by linarith [L.sc.one_lt_alt]
  have e1 : L.sc.x ^ szTh L * L.sc.L = L.sc.x ^ (szTh L + L.sc.eps) := by
    unfold Scale.L
    rw [Real.rpow_add hx]
  have h2 : L.sc.x ^ szTh L * L.sc.L ≤ L.sc.x := by
    rw [e1]
    exact scale_rpow_le_self_of_le_one L.sc (th_bounds L).2.1
  have hm : (D.R.m : ℝ) ≤ 2 * D.R.n := by
    have h' : D.R.m ≤ 2 * D.R.n := D.R.m_le_f
    exact_mod_cast h'
  have hxn := xn_le_Xpp L.sc D.R
  have hm0 : (0 : ℝ) ≤ D.R.m := Nat.cast_nonneg _
  calc Real.log ((D.mem u).A.T : ℝ) ≤ L.sc.x ^ szTh L * D.R.m * L.sc.L := hT u
    _ = D.R.m * (L.sc.x ^ szTh L * L.sc.L) := by ring
    _ ≤ D.R.m * L.sc.x := mul_le_mul_of_nonneg_left h2 hm0
    _ ≤ 2 * D.R.n * L.sc.x := mul_le_mul_of_nonneg_right hm hx.le
    _ ≤ 2 * L.sc.X'' D.R.n := by linarith
end Formalism.MainNotions.J
