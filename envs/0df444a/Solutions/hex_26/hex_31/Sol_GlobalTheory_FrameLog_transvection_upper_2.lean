-- Prove2me | solution 2 for GlobalTheory.FrameLog.transvection_upper
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T00:01:19.152611+00:00
-- url     : https://prove2.me/submissions/99640ea7-7edb-4257-a1d1-6988d3baa907

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_86.hex_f3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustFStatementPfB
import Definitions.hex_bf.hex_12.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SCoordStatementPf
import Definitions.hex_65.hex_f9.Def_ReciprocityTheory_SemistableReduction_ShareDetA
import Definitions.hex_38.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInvariantLogarithm
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_d5.hex_cd.Thm_GlobalTheory_LiftsToDetOne_transvection
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.FD (Data Frame Bor rmul mat hermC sgn)
open ReciprocityTheory.ChartRestriction.G
open scoped ComplexOrder
open GlobalTheory GlobalTheory.FrameLog
variable {N : ℕ}
namespace GlobalTheory.FrameLog
theorem _root_.solution {i j : Fin N} (hij : i < j) (t : ℂ) (a c : Fin N) (h : c < a) :
    transvection i j t a c = 0 := by
  rw [transvection, Matrix.add_apply, one_apply_ne h.ne', single_apply_of_ne, add_zero]
  rintro ⟨rfl, rfl⟩
  exact absurd h (not_lt.2 hij.le)
end GlobalTheory.FrameLog
