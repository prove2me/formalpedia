-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.log_lA_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:29:27.772259+00:00
-- url     : https://prove2.me/submissions/9a35ee7a-c2fd-45e9-a6e1-8b6c93b3ca58

import Definitions.hex_48.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_MemPrimesOverOfMem
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Theorems.hex_3a.hex_e1.Thm_Formalism_MainNotions_TwistedPlaces_lA_pos
import Theorems.hex_73.hex_12.Thm_Formalism_MainNotions_TwistedPlaces_lA_le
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
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TwistedPlaces
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
variable {D : D7} (L : SizeData₂ D)
namespace Formalism.MainNotions.TwistedPlaces
theorem _root_.solution {C : ℝ} (P : ParameterChoice' D L) (hPar : ParametersPolynomiallyBounded L C P) :
    Real.log (lA L) ≤ (C + 2) * Real.log L.sc.x := by
  have h := lA_le L P hPar
  have hx := x_pos L
  have hpos := lA_pos L
  have : L.sc.x ^ C * large₂ L * L.sc.x ^ L.sc.eps = L.sc.x ^ (C + 2 * L.sc.eps) := by
    unfold large₂ Scale.L
    rw [two_mul, ← add_assoc, Real.rpow_add hx, Real.rpow_add hx]
  rw [this] at h
  have h2 := Real.log_le_log hpos h
  rw [Real.log_rpow hx] at h2
  have hl := Real.log_nonneg L.sc.one_lt_alt.le
  have := L.sc.eps_lt
  nlinarith
end Formalism.MainNotions.TwistedPlaces
