-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.JDB.m_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:51:28.855251+00:00
-- url     : https://prove2.me/submissions/97453292-3dad-44f4-b518-a75ddf3cc6ad

import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions
open Formalism.MainNotions.GlobalTheoryTheory.JDB
open Formalism.FrobeniusOrbits
namespace Formalism.MainNotions.GlobalTheoryTheory.JDB
theorem _root_.solution {D : D7} (L : SizeData₂ D) (S : SizesAt L) : L.sc.x ^ ((1 : ℝ) / 4) ≤ D.R.m := by
  obtain ⟨-, hM, -⟩ := S
  have h1 : L.sc.x ^ (-szTh L) * Real.sqrt (L.sc.x * L.sc.delta1) ≤ (D.R.m : ℝ) := hM.1
  have hx1 := L.sc.one_lt_alt
  have hx0 : 0 < L.sc.x := by linarith
  have e0 : L.sc.x * L.sc.delta1 = L.sc.x ^ (1 + -(L.sc.eps / 8)) := by
    unfold Scale.delta1
    rw [Real.rpow_add hx0, Real.rpow_one]
  have e : L.sc.x ^ (-szTh L) * Real.sqrt (L.sc.x * L.sc.delta1) =
      L.sc.x ^ (-szTh L + (1 + -(L.sc.eps / 8)) * (1 / 2)) := by
    rw [e0, Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
  rw [e] at h1
  have h2 : L.sc.x ^ ((1 : ℝ) / 4) ≤ L.sc.x ^ (-szTh L + (1 + -(L.sc.eps / 8)) * (1 / 2)) :=
    Real.rpow_le_rpow_of_exponent_le hx1.le (by unfold szTh; linarith [L.sc.eps_lt, L.sc.eps_pos])
  linarith
end Formalism.MainNotions.GlobalTheoryTheory.JDB
