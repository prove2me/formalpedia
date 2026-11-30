-- Prove2me | solution 1 for P2M_Formalism_MainNotions_TwistedPlaces_rb_lA_le_f6e1c8906f35
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:28:41.086938+00:00
-- url     : https://prove2.me/submissions/31c56c8d-04ff-4e7f-bb91-2022e759f63d

import Definitions.hex_48.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_MemPrimesOverOfMem
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Theorems.hex_2a.hex_09.Thm_Formalism_MainNotions_TwistedPlaces_m_ge_one
import Theorems.hex_3a.hex_e1.Thm_Formalism_MainNotions_TwistedPlaces_lA_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TwistedPlaces
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
variable {D : D7} (L : SizeData₂ D)
namespace Formalism.MainNotions.TwistedPlaces
theorem _root_.solution (P : ParameterChoice' D L) :
    (D.R.r : ℝ) * L.sc.b' * lA L * Real.log L.sc.x ≤ D.R.m * L.sc.b := by
  have h : (D.R.r : ℝ) * (L.sc.b' + L.Sc) * Real.log L.sc.x * lA L ≤ L.de2 * D.R.m * L.sc.b := P.rbS
  have := L.Sc_pos; have := L.thickDensity_le_one; have := L.thickDensity_pos
  have hl := Real.log_pos L.sc.one_lt_alt
  have hA := lA_pos L
  have h1 : (D.R.r : ℝ) * L.sc.b' * lA L * Real.log L.sc.x ≤
      (D.R.r : ℝ) * (L.sc.b' + L.Sc) * Real.log L.sc.x * lA L := by
    have : (0 : ℝ) ≤ D.R.r := by positivity
    have : (D.R.r : ℝ) * L.Sc * Real.log L.sc.x * lA L ≥ 0 := by positivity
    nlinarith
  have h2 : L.de2 * D.R.m * L.sc.b ≤ D.R.m * L.sc.b := by
    have := m_ge_one D; have := one_le_b L
    have hmb : 0 ≤ (D.R.m : ℝ) * L.sc.b := by positivity
    have := mul_le_mul_of_nonneg_right L.thickDensity_le_one hmb
    linarith [mul_assoc L.de2 (D.R.m : ℝ) L.sc.b]
  linarith
end Formalism.MainNotions.TwistedPlaces
