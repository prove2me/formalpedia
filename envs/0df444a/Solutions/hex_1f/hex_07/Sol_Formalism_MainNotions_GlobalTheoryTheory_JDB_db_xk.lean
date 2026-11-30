-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.JDB.db_xk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:44:25.640725+00:00
-- url     : https://prove2.me/submissions/7e287a24-8bec-4fa1-a24b-a08420429d9e

import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL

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
theorem _root_.solution {D : D7} (L : SizeData₂ D) (S : SizesAt L) (hx : 3 ≤ L.sc.x) : 3 * L.sc.x ≤ D.R.k := by
  obtain ⟨-, -, hK, -⟩ := S
  have hx1 : 1 ≤ L.sc.x := by linarith
  have hk1 : L.sc.x ^ (9 / 2 + 10 * L.sc.eps - szTh L) ≤ (D.R.k : ℝ) := hK.1
  have hth : szTh L = L.sc.eps / 100 := rfl
  have h2 : L.sc.x ^ (2 : ℝ) ≤ L.sc.x ^ (9 / 2 + 10 * L.sc.eps - szTh L) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by rw [hth]; linarith [L.sc.eps_pos])
  rw [Real.rpow_two] at h2
  nlinarith
end Formalism.MainNotions.GlobalTheoryTheory.JDB
