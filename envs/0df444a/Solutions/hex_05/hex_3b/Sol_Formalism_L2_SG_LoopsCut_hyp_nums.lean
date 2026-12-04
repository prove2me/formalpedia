-- Prove2me | solution 1 for Formalism.L2.SG.LoopsCut.hyp_nums
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T16:00:17.358147+00:00
-- url     : https://prove2.me/submissions/9a2681ed-e0c8-44d2-9c78-eb0b24c54237

import Mathlib
import Definitions.hex_63.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RowsConc
import Definitions.hex_8b.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfEquivalentStatement
import Definitions.hex_5d.hex_70.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_MinkowskiDividesFactorialOfBound
import Definitions.hex_37.hex_d7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_FamilyGenusBoundOfSiegelRatio
import Definitions.hex_52.hex_2c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LoopsCut
import Theorems.hex_ca.hex_0c.Thm_Formalism_L2_SG_LoopsCut_unitM_nonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Cnt Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.RowsConc
  Formalism.FourierDecayAlt
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LoopsCut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.LoopsCut
theorem _root_.solution {D : D7} {large₂ : SizeData₂ D} {C' Cl Cg cb Cu cT CT C0 : ℝ} (h : Cnt.Hyp0 D large₂ C' Cl Cg cb Cu cT CT C0) :
    large₂.CGam * unitM D large₂ ≤ (D.R.k : ℝ) / 8 ∧ Cl * large₂.sc.L ≤ (D.R.f : ℝ) * Real.log D.R.k ∧ 0 < Cl := by
  have hS := h.1
  have h1 : 8 * large₂.CGam ≤ C' := hS.1
  have h2 : C' * (D.R.m : ℝ) ^ 5 * D.R.f * large₂.sc.L ≤ D.R.k := hS.2.1
  have h6 : Cl * large₂.sc.L ≤ (D.R.f : ℝ) * Real.log D.R.k := hS.2.2.2.2.2.1
  have hp := h.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hCl : 0 < Cl := hp.2.2.2.2
  have hU := unitM_nonneg D large₂
  refine ⟨?_, h6, hCl⟩
  have h8 : large₂.CGam * unitM D large₂ * 8 ≤ C' * unitM D large₂ := by
    nlinarith [mul_le_mul_of_nonneg_right h1 hU]
  have e : C' * unitM D large₂ = C' * (D.R.m : ℝ) ^ 5 * D.R.f * large₂.sc.L := by
    unfold unitM
    ring
  linarith
end Formalism.L2.SG.LoopsCut
