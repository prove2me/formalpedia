-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.DegI.family_degree_L2_of_decay
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:40:29.96831+00:00
-- url     : https://prove2.me/submissions/e6f5743e-81dc-46f6-8b76-b6a83a25846a

import Definitions.hex_9e.hex_c6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_MemLpFrobCoef
import Definitions.hex_d2.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_DegIUp
import Theorems.hex_72.hex_0f.Thm_Formalism_MainNotions_S_Pv_DegI_degree_L2_of_decay
import Theorems.hex_d0.hex_e2.Thm_Formalism_MainNotions_BridgeLemma_eps_pos
import Theorems.hex_2f.hex_62.Thm_Formalism_MainNotions_BridgeLemma_ev_m
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.DegI
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma Formalism.MainNotions.BridgeLemma₂ Formalism.MainNotions.PlaceDegreeData MeasureTheory
open scoped InnerProductSpace ENNReal
variable [Fact Formalism.MainNotions.BridgeCPX.HCMultDSG] [Fact Formalism.MainNotions.DiscreteSeriesWeylDimension.LowKMultOneG]
namespace Formalism.MainNotions.S.Pv.DegI
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (hCl : 1 ≤ sCl Fm) (h30 : PlaceDegreeData.FamilyDiscreteSeriesDecay Fm) :
    ∀ Cg cb Cu cT CT C0, deg_L2F Fm Cg cb Cu cT CT C0 := by
  intro Cg cb Cu cT CT C0 Cn
  obtain ⟨x1, _, h1⟩ := ev_m Fm (2 * max Cn 0 + 8)
  refine ⟨x1, fun x hx i => degree_L2_of_decay _ _ _ _ _ _ _ _ _ _ Cn ?_ (h1 x hx i) (h30 x i)⟩
  have hL : 1 ≤ (Fm.L x i).sc.L :=
    Real.one_le_rpow (le_of_lt (Fm.L x i).sc.one_lt_alt) (le_of_lt (Fm.L x i).sc.eps_pos)
  exact one_le_mul_of_one_le_of_one_le hCl hL
end Formalism.MainNotions.S.Pv.DegI
