-- Prove2me | solution 1 for P2M_Formalism_MainNotions_TwistedPlaces_w___eq_efbe48e14c3d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:15:42.653131+00:00
-- url     : https://prove2.me/submissions/1f3a45aa-c96f-460b-be84-7bfc13e20b8f

import Definitions.hex_48.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_MemPrimesOverOfMem
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Theorems.hex_b5.hex_48.Thm_Formalism_MainNotions_TwistedPlaces_n_ge_one
import Theorems.hex_57.hex_db.Thm_P2M_Formalism_MainNotions_TwistedPlaces_b__eq_f706fd036177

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
variable {C : ℝ} (hC : 0 < C) (P : ParameterChoice' D L) (hPar : ParametersPolynomiallyBounded L C P) (hL : Large L.sc.x L.sc.eps C)
include hC P hPar hL
namespace Formalism.MainNotions.TwistedPlaces
theorem _root_.solution : L.sc.w'' D.R.n = L.sc.b / (L.sc.X' * D.R.n) := by
  have hx := L.sc.one_lt_alt
  have hn : (1 : ℝ) ≤ D.R.n := n_ge_one D
  have hXp : 0 < L.sc.X' := by
    show 0 < Real.exp _
    exact Real.exp_pos _
  have hX0 : L.sc.X' ≠ 0 := hXp.ne'
  have hx0 : L.sc.x ≠ 0 := (by linarith : (0 : ℝ) < L.sc.x).ne'
  have hn0 : (D.R.n : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < D.R.n).ne'
  show L.sc.b' / (L.sc.x * D.R.n) = _
  rw [b'_eq]
  field_simp
  <;> ring
end Formalism.MainNotions.TwistedPlaces
